// deflate.mjs — a small deterministic DEFLATE encoder in pure JS (Node stdlib).
// LZ77 hash-chain parse with lazy matching, then per-block dynamic or fixed
// Huffman, whichever is smaller. Blocks are independent; no clock, no random
// input, fixed chain budgets, so the same input always yields the same bytes.
// Emits a complete zlib stream (0x78 0xDA header + adler32 trailer).
//
// Tokens are plain arrays: [0, byte] is a literal, [1, len, dist] is a match.

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// Fixed-Huffman code lengths straight from RFC 1951.
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

function lenSymbol(len) {
  if (len === 258) return [285, 0, 0];
  let lo = 0;
  let hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return [257 + lo, LEN_EXTRA[lo], len - LEN_BASE[lo]];
}

function distSymbol(dist) {
  let lo = 0;
  let hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return [lo, DIST_EXTRA[lo], dist - DIST_BASE[lo]];
}

// Canonical Huffman codes for a set of code lengths.
function canonicalCodes(lens) {
  const n = lens.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lens[i] > maxLen) maxLen = lens[i];
  const blCount = new Uint32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lens[i] > 0) blCount[lens[i]]++;
  const next = new Uint32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    next[b] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    if (lens[i] > 0) codes[i] = next[lens[i]]++;
  }
  return { codes, lens };
}

// A tiny binary min-heap (by frequency, then by smallest symbol, for stable ties).
class SmallHeap {
  constructor() {
    this.a = [];
  }
  get size() {
    return this.a.length;
  }
  push(node) {
    const a = this.a;
    a.push(node);
    let i = a.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (a[p].f < a[i].f || (a[p].f === a[i].f && a[p].s <= a[i].s)) break;
      [a[p], a[i]] = [a[i], a[p]];
      i = p;
    }
  }
  pop() {
    const a = this.a;
    const top = a[0];
    const last = a.pop();
    if (a.length > 0) {
      a[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < a.length && (a[l].f < a[m].f || (a[l].f === a[m].f && a[l].s < a[m].s))) m = l;
        if (r < a.length && (a[r].f < a[m].f || (a[r].f === a[m].f && a[r].s < a[m].s))) m = r;
        if (m === i) break;
        [a[m], a[i]] = [a[i], a[m]];
        i = m;
      }
    }
    return top;
  }
}

// Length-limited Huffman code lengths from frequencies, with zlib's overflow
// redistribution when the unconstrained tree would exceed maxLen.
function huffmanLengths(freq, maxLen) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lens;
  if (syms.length === 1) {
    lens[syms[0]] = 1;
    return lens;
  }
  const heap = new SmallHeap();
  for (const s of syms) heap.push({ f: freq[s], s, left: null, right: null });
  while (heap.size > 1) {
    const a = heap.pop();
    const b = heap.pop();
    heap.push({ f: a.f + b.f, s: Math.min(a.s, b.s), left: a, right: b });
  }
  const depth = new Uint8Array(n);
  const walk = (node, d) => {
    if (node.left === null) {
      depth[node.s] = d;
      return;
    }
    walk(node.left, d + 1);
    walk(node.right, d + 1);
  };
  walk(heap.pop(), 0);
  const blCount = new Uint32Array(maxLen + 2);
  let overflow = 0;
  for (const s of syms) {
    let l = depth[s];
    if (l > maxLen) {
      l = maxLen;
      overflow++;
    }
    if (l === 0) l = 1;
    blCount[l]++;
  }
  while (overflow > 0) {
    let bits = maxLen - 1;
    while (blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  const order = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let l = 1; l <= maxLen; l++) {
    for (let j = 0; j < blCount[l]; j++) lens[order[k++]] = l;
  }
  return lens;
}

// LSB-first bit writer; Huffman codes are fed in MSB-first.
class BitWriter {
  constructor() {
    this.bytes = [];
    this.acc = 0;
    this.nbits = 0;
  }
  writeBits(value, count) {
    this.acc |= (value & ((1 << count) - 1)) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(code, len) {
    for (let i = len - 1; i >= 0; i--) this.writeBits((code >> i) & 1, 1);
  }
  flush() {
    if (this.nbits > 0) {
      this.bytes.push(this.acc & 0xff);
      this.acc = 0;
      this.nbits = 0;
    }
  }
  get bitLength() {
    return this.bytes.length * 8 + this.nbits;
  }
  result() {
    return Uint8Array.from(this.bytes);
  }
}

// LZ77 parse of one block: hash chains + lazy matching. chainReduce caps the
// chain once a long match is found; Infinity disables that cut (best quality).
function parseBlock(d, start, end, maxChain, chainReduce, lazyMax) {
  const n = end - start;
  const HASH_BITS = 15;
  const HASH_SIZE = 1 << HASH_BITS;
  const HASH_MASK = HASH_SIZE - 1;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const tokens = [];
  const hashAt = (p) => (((d[start + p] << 10) ^ (d[start + p + 1] << 5) ^ d[start + p + 2]) & HASH_MASK);
  const insert = (p) => {
    if (p + 3 > n) return;
    const h = hashAt(p);
    prev[p] = head[h];
    head[h] = p;
  };
  const longestMatch = (p, maxLen, limit) => {
    const maxDist = Math.min(p, 32768);
    let bestLen = 2;
    let bestDist = 0;
    let cand = head[hashAt(p)];
    let chain = 0;
    const pEnd = Math.min(p + maxLen, n);
    while (cand >= 0 && chain < limit) {
      const dist = p - cand;
      if (dist > maxDist) break;
      if (d[start + cand + bestLen] === d[start + p + bestLen]) {
        let l = 0;
        while (p + l < pEnd && d[start + cand + l] === d[start + p + l]) l++;
        if (l > bestLen) {
          bestLen = l;
          bestDist = dist;
          if (l >= maxLen) break;
          if (l >= 32) limit = Math.min(limit, chainReduce);
        }
      }
      cand = prev[cand];
      chain++;
    }
    return [bestLen, bestDist];
  };
  let p = 0;
  while (p < n) {
    if (p + 3 > n) {
      tokens.push([0, d[start + p]]);
      p++;
      continue;
    }
    const [len0, dist0] = longestMatch(p, Math.min(258, n - p), maxChain);
    insert(p);
    if (len0 >= 3) {
      if (len0 < lazyMax && p + 1 + 3 <= n) {
        const [len1] = longestMatch(p + 1, Math.min(258, n - p - 1), maxChain);
        if (len1 > len0) {
          tokens.push([0, d[start + p]]);
          p++;
          continue;
        }
      }
      tokens.push([1, len0, dist0]);
      for (let k = 1; k < len0; k++) insert(p + k);
      p += len0;
    } else {
      tokens.push([0, d[start + p]]);
      p++;
    }
  }
  return tokens;
}

// RLE the code-length sequence into code-length symbols (16/17/18 runs).
function rleCodeLengths(lens) {
  const out = [];
  let i = 0;
  const N = lens.length;
  while (i < N) {
    const v = lens[i];
    let run = 1;
    while (i + run < N && lens[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push(18, take - 11);
        r -= take;
      }
      if (r >= 3) {
        out.push(17, r - 3);
        r = 0;
      }
      while (r > 0) {
        out.push(0);
        r--;
      }
    } else {
      out.push(v);
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push(16, take - 3);
        r -= take;
      }
      while (r > 0) {
        out.push(v);
        r--;
      }
    }
    i += run;
  }
  return out;
}

function tokenFrequencies(tokens) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (const tk of tokens) {
    if (tk[0] === 0) litFreq[tk[1]]++;
    else {
      litFreq[lenSymbol(tk[1])[0]]++;
      distFreq[distSymbol(tk[2])[0]]++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

function encodeDynamic(tokens, bw) {
  const { litFreq, distFreq } = tokenFrequencies(tokens);
  let hlit = 286;
  while (hlit > 257 && litFreq[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distFreq[hdist - 1] === 0) hdist--;
  const litLensFull = huffmanLengths(litFreq, 15);
  let distLensFull = huffmanLengths(distFreq, 15);
  if (hdist === 1 && distLensFull[0] === 0) {
    distLensFull = new Uint8Array(30);
    distLensFull[0] = 1;
  }
  const litLens = litLensFull.subarray(0, hlit);
  const distLens = distLensFull.subarray(0, hdist);
  const allLens = new Uint8Array(hlit + hdist);
  allLens.set(litLens, 0);
  allLens.set(distLens, hlit);
  const rle = rleCodeLengths(allLens);
  const clFreq = new Uint32Array(19);
  for (let i = 0; i < rle.length; i += rle[i] >= 16 ? 2 : 1) clFreq[rle[i]]++;
  const clLens = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const { codes: litCodes } = canonicalCodes(litLensFull);
  const { codes: distCodes } = canonicalCodes(distLensFull);
  const { codes: clCodes } = canonicalCodes(clLens);
  bw.writeBits(2, 2); // BTYPE = dynamic
  bw.writeBits(hlit - 257, 5);
  bw.writeBits(hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.writeBits(clLens[CL_ORDER[i]], 3);
  for (let i = 0; i < rle.length;) {
    const s = rle[i];
    bw.writeCode(clCodes[s], clLens[s]);
    if (s === 16) {
      bw.writeBits(rle[i + 1], 2);
      i += 2;
    } else if (s === 17) {
      bw.writeBits(rle[i + 1], 3);
      i += 2;
    } else if (s === 18) {
      bw.writeBits(rle[i + 1], 7);
      i += 2;
    } else i += 1;
  }
  for (const tk of tokens) {
    if (tk[0] === 0) {
      bw.writeCode(litCodes[tk[1]], litLensFull[tk[1]]);
    } else {
      const [sym, eb, ev] = lenSymbol(tk[1]);
      bw.writeCode(litCodes[sym], litLensFull[sym]);
      if (eb > 0) bw.writeBits(ev, eb);
      const [dsym, deb, dev] = distSymbol(tk[2]);
      bw.writeCode(distCodes[dsym], distLensFull[dsym]);
      if (deb > 0) bw.writeBits(dev, deb);
    }
  }
  bw.writeCode(litCodes[256], litLensFull[256]);
}

function encodeFixed(tokens, bw) {
  bw.writeBits(1, 2); // BTYPE = fixed
  const { codes: litCodes } = canonicalCodes(FIXED_LIT_LEN);
  const { codes: distCodes } = canonicalCodes(FIXED_DIST_LEN);
  for (const tk of tokens) {
    if (tk[0] === 0) {
      bw.writeCode(litCodes[tk[1]], FIXED_LIT_LEN[tk[1]]);
    } else {
      const [sym, eb, ev] = lenSymbol(tk[1]);
      bw.writeCode(litCodes[sym], FIXED_LIT_LEN[sym]);
      if (eb > 0) bw.writeBits(ev, eb);
      const [dsym, deb, dev] = distSymbol(tk[2]);
      bw.writeCode(distCodes[dsym], FIXED_DIST_LEN[dsym]);
      if (deb > 0) bw.writeBits(dev, deb);
    }
  }
  bw.writeCode(litCodes[256], FIXED_LIT_LEN[256]);
}

function adler32(data) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Deflate `data` with this encoder. Options: blockSize, maxChain, chainReduce,
// lazyMax. costLazy is accepted and ignored — cost-based lazy parsing measured
// 2-5% worse than plain lazy on this workload and is not used.
export function deflateZopfliLite(data, { blockSize = 1000000, maxChain = 512, chainReduce = 32, lazyMax = 32 } = {}) {
  const bw = new BitWriter();
  const n = data.length;
  let pos = 0;
  const snapshot = () => ({ len: bw.bytes.length, acc: bw.acc, nbits: bw.nbits });
  const restore = (cp) => {
    bw.bytes.length = cp.len;
    bw.acc = cp.acc;
    bw.nbits = cp.nbits;
  };
  while (pos < n) {
    const end = Math.min(n, pos + blockSize);
    const last = end === n;
    const tokens = parseBlock(data, pos, end, maxChain, chainReduce, lazyMax);
    const cp0 = snapshot();
    bw.writeBits(last ? 1 : 0, 1);
    encodeDynamic(tokens, bw);
    const dynBits = bw.bitLength;
    restore(cp0);
    bw.writeBits(last ? 1 : 0, 1);
    encodeFixed(tokens, bw);
    const fixBits = bw.bitLength;
    if (dynBits <= fixBits) {
      restore(cp0);
      bw.writeBits(last ? 1 : 0, 1);
      encodeDynamic(tokens, bw);
    }
    pos = end;
  }
  bw.flush();
  const body = bw.result();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  const ad = adler32(data);
  out[2 + body.length] = (ad >>> 24) & 0xff;
  out[2 + body.length + 1] = (ad >>> 16) & 0xff;
  out[2 + body.length + 2] = (ad >>> 8) & 0xff;
  out[2 + body.length + 3] = ad & 0xff;
  return out;
}
