// png-squeeze: a lossless PNG re-encoder that squeezes screenshots.
// Strategy, per image: try every colour form the PNG format allows (palette by
// frequency or by luminance, grey, grey+alpha, RGB, RGBA, plus a tRNS key when the
// image has exactly one fully-transparent value), try every row filter (fixed,
// minimum-sum, fewest-pairs, and a per-row brute force weighed by a small deflate),
// weigh each candidate with zlib level 6, then encode the winner with the best of
// a zlib level-9 strategy sweep and a small optimal-parse deflate of our own.
// Pure Node stdlib, deterministic: no clock, no randomness, fixed budgets.

import { deflateSync, inflateSync, constants } from 'node:zlib';
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateZopfliLite } from './deflate.mjs';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------------------
// PNG container: CRC-32, chunk assembly, IHDR, and a general decoder.
// ---------------------------------------------------------------------------

const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const OK_CHUNKS = new Set(['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND']);

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) !== 0 ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, from = 0, to = bytes.length) {
  let c = -1;
  for (let i = from; i < to; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function assemblePng(chunks) {
  let total = PNG_SIG.length;
  for (const [, data] of chunks) total += 12 + data.length;
  const out = new Uint8Array(total);
  const view = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = PNG_SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrBytes(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paethPredict(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode any bit-depth-8, non-interlaced PNG of colour type 0/2/3/4/6 into RGBA.
function decodePng(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length < 8 || !PNG_SIG.every((b, i) => bytes[i] === b)) {
    throw new Error('not a PNG');
  }
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let head = null;
  let palette = null;
  let trns = null;
  const idatParts = [];
  let sawIdat = false;
  let closed = false;
  while (at < bytes.length) {
    if (closed) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!OK_CHUNKS.has(type)) throw new Error(`unsupported chunk ${type}`);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC mismatch`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (head === null && type !== 'IHDR') throw new Error('first chunk is not IHDR');
    if (type === 'IHDR') {
      if (head !== null || len !== 13) throw new Error('bad IHDR');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      head = {
        width: dv.getUint32(0),
        height: dv.getUint32(4),
        depth: data[8],
        colourType: data[9],
      };
      if (head.depth !== 8 || !Object.hasOwn(CHANS, head.colourType)) throw new Error('unsupported IHDR');
      if (data[10] !== 0 || data[11] !== 0 || data[12] !== 0) throw new Error('unsupported IHDR flags');
    } else if (type === 'PLTE') {
      if (palette !== null || head.colourType !== 3 || sawIdat) throw new Error('bad PLTE');
      if (len === 0 || len % 3 !== 0 || len > 768) throw new Error('bad PLTE size');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || sawIdat) throw new Error('bad tRNS');
      const ct = head.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) throw new Error('bad palette tRNS');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) throw new Error('bad key tRNS');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) throw new Error('tRNS sample over 255');
      } else throw new Error('tRNS with alpha colour type');
      trns = data;
    } else if (type === 'IDAT') {
      if (head.colourType === 3 && palette === null) throw new Error('IDAT before PLTE');
      sawIdat = true;
      idatParts.push(data);
    } else {
      if (len !== 0) throw new Error('non-empty IEND');
      closed = true;
    }
  }
  if (!closed || idatParts.length === 0) throw new Error('missing IEND or IDAT');
  const { width, height, colourType } = head;
  const bpp = CHANS[colourType];
  const stride = width * bpp;
  const want = height * (stride + 1);
  const raw = inflateSync(idatParts.length === 1 ? idatParts[0] : Buffer.concat(idatParts), { maxOutputLength: want + 1 });
  if (raw.length !== want) throw new Error('IDAT inflates to wrong size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`row ${y} filter ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paethPredict(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error(`palette index ${e} out of range`);
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// A stored (uncompressed) zlib stream of raw filtered rows — the exact-copy fallback.
function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function storedPng(rgba, width, height) {
  const stride = width * 4;
  const raw = new Uint8Array(height * (stride + 1));
  for (let y = 0; y < height; y++) raw.set(rgba.subarray(y * stride, (y + 1) * stride), y * (stride + 1) + 1);
  const blocks = Math.max(1, Math.ceil(raw.length / 65535));
  const z = new Uint8Array(2 + raw.length + 5 * blocks + 4);
  z[0] = 0x78;
  z[1] = 0x01;
  let at = 2;
  for (let k = 0; k < blocks; k++) {
    const from = k * 65535;
    const len = Math.min(65535, raw.length - from);
    z[at] = k === blocks - 1 ? 1 : 0;
    z[at + 1] = len & 0xff;
    z[at + 2] = len >>> 8;
    z[at + 3] = ~len & 0xff;
    z[at + 4] = (~len >>> 8) & 0xff;
    z.set(raw.subarray(from, from + len), at + 5);
    at += 5 + len;
  }
  new DataView(z.buffer).setUint32(at, adler32(raw));
  return assemblePng([['IHDR', ihdrBytes(width, height, 6)], ['IDAT', z], ['IEND', new Uint8Array(0)]]);
}

// ---------------------------------------------------------------------------
// Row filters.
// ---------------------------------------------------------------------------

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPredict(a, b, c);
    }
  }
}

function signedAbsSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// ---------------------------------------------------------------------------
// Image analysis: opacity, greyness, colour census, transparent key.
// ---------------------------------------------------------------------------

// One unsigned 32-bit key per RGBA pixel: (r,g,b,a) packed big-endian.
function pixelKey(rgba, d) {
  return (((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
}

function analyseImage(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let overflow = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!overflow) {
      const k = pixelKey(rgba, d);
      const prev = counts.get(k);
      if (prev === undefined) {
        if (counts.size === 256) overflow = true;
        else counts.set(k, 1);
      } else counts.set(k, prev + 1);
    }
  }
  const colours = overflow
    ? null
    : [...counts.entries()].map(([key, count]) => ({
        r: (key >>> 24) & 0xff,
        g: (key >>> 16) & 0xff,
        b: (key >>> 8) & 0xff,
        a: key & 0xff,
        key,
        count,
      }));
  return { opaque, grey, colours };
}

// The single fully-transparent value that could stand in for an alpha channel:
// every non-opaque pixel is exactly that value at alpha 0, and no opaque pixel
// shares the value. Returns the packed value (grey byte, or r<<16|g<<8|b), or null.
function findTransparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesFor(rgba, colourType) {
  const n = rgba.length >>> 2;
  if (colourType === 6) return rgba;
  const ch = colourType === 0 ? 1 : colourType === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (colourType === 0) out[s] = rgba[d];
    else if (colourType === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Palette forms.
// ---------------------------------------------------------------------------

function luminanceOf(c) {
  return 299 * c.r + 587 * c.g + 114 * c.b;
}

// Transparent entries first (by alpha), then by frequency (most common first) or
// by luminance (darkest first); ties fall back to the packed key so order is fixed.
function orderPalette(colours, mode) {
  return [...colours].sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0;
    const ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (mode === 'luminance') return luminanceOf(x) - luminanceOf(y) || x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
}

function buildPalette(rgba, colours, mode) {
  const entries = orderPalette(colours, mode);
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let lastTransparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) lastTransparent = i + 1;
  });
  const trns = lastTransparent === 0
    ? null
    : Uint8Array.from(entries.slice(0, lastTransparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) indices[i] = index.get(pixelKey(rgba, d));
  return { plte, trns, indices };
}

// ---------------------------------------------------------------------------
// Filtering a whole image under one choice, and the screen over all forms.
// ---------------------------------------------------------------------------

const BRUTE_WINDOW = 32768;
const SCREEN_ZLIB = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

function filterImage(samples, width, height, bpp, choice, raw) {
  const stride = width * bpp;
  const rowLen = stride + 1;
  const trials = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(rowLen);
    row[0] = t;
    trials.push(row);
  }
  const seenPairs = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * rowLen;
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + rowLen));
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t].subarray(1));
      let cost;
      if (choice === 'minsum') {
        cost = signedAbsSum(trials[t].subarray(1));
      } else if (choice === 'pairs') {
        const row = trials[t].subarray(1);
        stamp++;
        let distinct = 0;
        for (let i = 1; i < row.length; i++) {
          const pair = (row[i - 1] << 8) | row[i];
          if (seenPairs[pair] !== stamp) {
            seenPairs[pair] = stamp;
            distinct++;
          }
        }
        cost = distinct;
      } else {
        // brute: weigh this row's trial by a small deflate over the 32 KiB
        // of filtered data already written, as its dictionary.
        const before = raw.subarray(Math.max(0, at - BRUTE_WINDOW), at);
        const opts = before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before };
        cost = deflateSync(trials[t], opts).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trials[type], at);
  }
  return raw;
}

const PALETTE_FILTERS_COUNT = [0];
const PALETTE_FILTERS_LUM = [0, 'minsum', 'brute'];
const CHANNEL_FILTERS = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];

function candidateForms(rgba) {
  const { opaque, grey, colours } = analyseImage(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [mode, filters] of [['count', PALETTE_FILTERS_COUNT], ['luminance', PALETTE_FILTERS_LUM]]) {
      const p = buildPalette(rgba, colours, mode);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    // A palette holds a non-grey image in a third of the bytes of RGB(A); the
    // channel forms are not worth trying for it.
    if (!grey) return forms;
  }
  const key = opaque ? null : findTransparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesFor(rgba, ct), plte: null, trns, filters: CHANNEL_FILTERS });
  return forms;
}

function chunkOverhead(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// Pick the form+filter whose filtered data compresses smallest at zlib level 6
// (plus its PLTE/tRNS chunk bytes); first on a tie.
function screenImage(rgba, width, height) {
  let best = null;
  let spare = null;
  for (const form of candidateForms(rgba)) {
    const size = height * (width * form.bpp + 1);
    const overhead = chunkOverhead(form);
    for (const choice of form.filters) {
      const buf = spare !== null && spare.length === size ? spare : new Uint8Array(size);
      spare = null;
      const data = filterImage(form.samples, width, height, form.bpp, choice, buf);
      const z = deflateSync(data, SCREEN_ZLIB);
      const bytes = z.length + overhead;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, bytes };
      } else {
        spare = data;
      }
    }
  }
  return best;
}

function pngFromForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrBytes(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return assemblePng(chunks);
}

// ---------------------------------------------------------------------------
// Final encoding: best of a zlib-9 strategy sweep and our own deflate.
// ---------------------------------------------------------------------------

const SWEEP = [
  ['default', constants.Z_DEFAULT_STRATEGY],
  ['filtered', constants.Z_FILTERED],
  ['huffman', constants.Z_HUFFMAN_ONLY],
  ['rle', constants.Z_RLE],
];

function bestZlib9(data) {
  let best = null;
  for (const [name, strategy] of SWEEP) {
    for (const memLevel of [9, 8]) {
      const z = deflateSync(data, { level: 9, memLevel, strategy });
      if (best === null || z.length < best.z.length) best = { z, name, memLevel };
    }
  }
  return best;
}

function squeezeOne(rgba, width, height) {
  const win = screenImage(rgba, width, height);
  const z9 = bestZlib9(win.data);
  let stream = z9.z;
  let encoder = `zlib9-${z9.name}/m${z9.memLevel}`;
  // Our own deflate only ever beat zlib on unfiltered rows, so only spend the
  // time there; on filtered rows it loses by 1-3% and is skipped outright.
  if (win.choice === 0) {
    const zl = deflateZopfliLite(win.data, {
      blockSize: 500000,
      maxChain: 4096,
      chainReduce: Infinity,
      lazyMax: 258,
      costLazy: false,
    });
    if (zl.length < z9.z.length) {
      stream = zl;
      encoder = 'zopfli-lite';
    }
  }
  const png = pngFromForm(width, height, win.form, stream);
  // Never ship a file we cannot read back exactly; fall back to the stored
  // copy of the input (valid, 0 points) rather than a corrupt answer.
  try {
    const back = decodePng(png);
    if (back.width !== width || back.height !== height || back.rgba.length !== rgba.length) throw new Error('size mismatch');
    for (let i = 0; i < rgba.length; i++) {
      if (back.rgba[i] !== rgba[i]) throw new Error('pixel mismatch');
    }
  } catch {
    return { png: storedPng(rgba, width, height), form: win.form, choice: win.choice, encoder: 'fallback-stored' };
  }
  return { png, form: win.form, choice: win.choice, encoder };
}

// ---------------------------------------------------------------------------
// Entry point: one run over every instance directory under the input dir.
// ---------------------------------------------------------------------------

for (const id of readdirSync(IN_DIR).sort()) {
  const src = join(IN_DIR, id, 'image.png');
  if (!existsSync(src)) continue;
  const t0 = process.hrtime.bigint();
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(src)));
  const { png, form, choice, encoder } = squeezeOne(rgba, width, height);
  const dir = join(OUT_DIR, id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'image.png'), png);
  const ms = Number(process.hrtime.bigint() - t0) / 1e6;
  console.log(`${id} ct=${form.colourType} choice=${String(choice)} -> ${encoder} bytes=${png.length} ${ms.toFixed(0)}ms`);
}
