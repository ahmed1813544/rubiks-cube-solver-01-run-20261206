// rubiks-cube-solver-01-run-20261206
// A two-phase (Kociemba) Rubik's Cube solver, written from scratch for this bounty.
// Reads /input/<id>/cube.txt (54 facelets, Kociemba order U R F D L B) and writes
// /output/<id>/solution.txt, one run for the whole set. Deterministic: every search
// budget is a fixed node count, never the wall clock. Node 22, no dependencies,
// no network; all tables are built at run time from the cube's own geometry.
//
// Method: phase 1 searches (iterative deepening) for the G1 subgroup, pruned by
// combined (orientation, slice) distances; phase 2 finishes inside G1, pruned by
// permutation distances. For each phase-1 depth the shortest phase-2 completion
// is tried, and the best total found inside the node budget wins.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- cube geometry ----------
// Faces U R F D L B (0..5). Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7).
// Edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// A move is face*3 + power: power 0 quarter turn, 1 half turn, 2 counter-quarter.
const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (const p of ['', '2', "'"]) MOVE_NAMES.push(FACES[f] + p);

// Quarter-turn tables. Applying face f: the piece at slot i comes from slot
// table[i], and its orientation gains delta[i]. (The cube's own geometry.)
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// ---------- facelet string ----------
// Facelet index = face*9 + position, faces U R F D L B, each face read row by
// row as seen from outside with U up (F at the bottom of U, F at the top of D).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie form {cp, co, ep, eo}.
function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f0 = s[CORNER_FACELET[i][0]], f1 = s[CORNER_FACELET[i][1]], f2 = s[CORNER_FACELET[i][2]];
    let c = -1;
    for (let k = 0; k < 8; k++) {
      const col = CORNER_COLOR[k];
      if (col.indexOf(f0) >= 0 && col.indexOf(f1) >= 0 && col.indexOf(f2) >= 0) { c = k; break; }
    }
    if (c < 0) throw new Error('cube.txt names no cube (bad corner)');
    cp[i] = c;
    const col = CORNER_COLOR[c];
    co[i] = f0 === col[0] ? 0 : f0 === col[1] ? 2 : 1;
  }
  for (let i = 0; i < 12; i++) {
    const f0 = s[EDGE_FACELET[i][0]], f1 = s[EDGE_FACELET[i][1]];
    let e = -1;
    for (let k = 0; k < 12; k++) {
      const col = EDGE_COLOR[k];
      if ((col[0] === f0 && col[1] === f1) || (col[0] === f1 && col[1] === f0)) { e = k; break; }
    }
    if (e < 0) throw new Error('cube.txt names no cube (bad edge)');
    ep[i] = e;
    eo[i] = f0 === EDGE_COLOR[e][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// ---------- coordinates ----------
// twist: corner orientation, base 3 over the first 7 corners (0..2186).
// flip: edge orientation, base 2 over the first 11 edges (0..2047).
// slice: positions of the 4 UD-slice edges among the 12 slots, 0 when they sit
// in the slice (0..494). corner permutation: Lehmer code of cp (0..40319).
// UD-edge permutation: Lehmer code of the 8 U/D edges in their slots (0..40319).
// slice permutation: Lehmer code of the 4 slice edges in their slots (0..23).
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}

function permEncode(a, n) {
  let c = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    c += smaller * FACT[n - 1 - i];
  }
  return c;
}
const USED = new Uint8Array(12);
function permDecode(c, n, a) {
  USED.fill(0);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (c / f) | 0;
    c -= d * f;
    let count = -1;
    for (let v = 0; v < n; v++) {
      if (!USED[v]) {
        count++;
        if (count === d) { a[i] = v; USED[v] = 1; break; }
      }
    }
  }
}
function twistEncode(co) {
  let c = 0;
  for (let i = 0; i < 7; i++) c = c * 3 + co[i];
  return c;
}
function twistDecode(c, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = c % 3; s += co[i]; c = (c / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipEncode(eo) {
  let c = 0;
  for (let i = 0; i < 11; i++) c = c * 2 + eo[i];
  return c;
}
function flipDecode(c, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = c & 1; s += eo[i]; c >>= 1; }
  eo[11] = s % 2;
}
function sliceEncode(ep) {
  // 0 when the four slice edges sit in the slice, 494 at the far end.
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return 494 - (CNK[p[0]][1] + CNK[p[1]][2] + CNK[p[2]][3] + CNK[p[3]][4]);
}
function sliceDecode(c, ep) {
  c = 494 - c;
  let p3 = 3;
  while (CNK[p3 + 1][4] <= c) p3++;
  c -= CNK[p3][4];
  let p2 = 2;
  while (CNK[p2 + 1][3] <= c) p2++;
  c -= CNK[p2][3];
  let p1 = 1;
  while (CNK[p1 + 1][2] <= c) p1++;
  c -= CNK[p1][2];
  const p0 = c;
  const pos = [p0, p1, p2, p3];
  let u = 0;
  for (let i = 0; i < 12; i++) {
    if (i === pos[0]) ep[i] = 8;
    else if (i === pos[1]) ep[i] = 9;
    else if (i === pos[2]) ep[i] = 10;
    else if (i === pos[3]) ep[i] = 11;
    else ep[i] = u++;
  }
}

// Apply one quarter turn of face f to orientation/permutation arrays.
function applyCo(co, f, out) {
  const p = CP[f], d = CO[f];
  for (let i = 0; i < 8; i++) out[i] = (co[p[i]] + d[i]) % 3;
}
function applyEo(eo, f, out) {
  const p = EP[f], d = EO[f];
  for (let i = 0; i < 12; i++) out[i] = (eo[p[i]] + d[i]) % 2;
}
function applyCp(cp, f, out) {
  const p = CP[f];
  for (let i = 0; i < 8; i++) out[i] = cp[p[i]];
}
function applyEp(ep, f, out) {
  const p = EP[f];
  for (let i = 0; i < 12; i++) out[i] = ep[p[i]];
}

// ---------- move tables and pruning tables ----------
// moveTable[coord * 18 + move]: the coordinate after the move, for all 18 moves.
// Phase-1 distances use combined tables: sliceTwist[twist*495 + slice] and
// sliceFlip[flip*495 + slice] hold the exact distance to G1 in that pair of
// coordinates, so their max is a far tighter bound than either alone.
// Phase-2 distances use combined tables: cpSp[cp*24 + sp] and epSp[ep*24 + sp]
// hold the exact distance to solve that pair of coordinates, so their max is a
// far tighter bound than any of the three coordinates alone.
let twistMove, flipMove, sliceMove, cpMove, epMove, spMove;
let sliceTwist, sliceFlip, cpSpPrune, epSpPrune;

function buildTables() {
  twistMove = new Uint16Array(2187 * 18);
  flipMove = new Uint16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  cpMove = new Int32Array(40320 * 18);
  epMove = new Int32Array(40320 * 18);
  spMove = new Uint16Array(24 * 18);

  const co = new Array(8), coA = new Array(8), coB = new Array(8);
  const eo = new Array(12), eoA = new Array(12), eoB = new Array(12);
  const ep = new Array(12), epA = new Array(12), epB = new Array(12);
  const cp = new Array(8), cpA = new Array(8), cpB = new Array(8);
  const a = new Array(8), aA = new Array(8);

  for (let c = 0; c < 2187; c++) {
    twistDecode(c, co);
    for (let f = 0; f < 6; f++) {
      applyCo(co, f, coA); twistMove[c * 18 + f * 3] = twistEncode(coA);
      applyCo(coA, f, coB); twistMove[c * 18 + f * 3 + 1] = twistEncode(coB);
      applyCo(coB, f, coA); twistMove[c * 18 + f * 3 + 2] = twistEncode(coA);
    }
  }
  for (let c = 0; c < 2048; c++) {
    flipDecode(c, eo);
    for (let f = 0; f < 6; f++) {
      applyEo(eo, f, eoA); flipMove[c * 18 + f * 3] = flipEncode(eoA);
      applyEo(eoA, f, eoB); flipMove[c * 18 + f * 3 + 1] = flipEncode(eoB);
      applyEo(eoB, f, eoA); flipMove[c * 18 + f * 3 + 2] = flipEncode(eoA);
    }
  }
  for (let c = 0; c < 495; c++) {
    sliceDecode(c, ep);
    for (let f = 0; f < 6; f++) {
      applyEp(ep, f, epA); sliceMove[c * 18 + f * 3] = sliceEncode(epA);
      applyEp(epA, f, epB); sliceMove[c * 18 + f * 3 + 1] = sliceEncode(epB);
      applyEp(epB, f, epA); sliceMove[c * 18 + f * 3 + 2] = sliceEncode(epA);
    }
  }
  for (let c = 0; c < 40320; c++) {
    permDecode(c, 8, cp);
    for (let f = 0; f < 6; f++) {
      applyCp(cp, f, cpA); cpMove[c * 18 + f * 3] = permEncode(cpA, 8);
      applyCp(cpA, f, cpB); cpMove[c * 18 + f * 3 + 1] = permEncode(cpB, 8);
      applyCp(cpB, f, cpA); cpMove[c * 18 + f * 3 + 2] = permEncode(cpA, 8);
    }
  }
  for (let c = 0; c < 40320; c++) {
    // UD-edge permutation: the 8 U/D edges in slots 0..7, slice edges home.
    // (Only the phase-2 columns are meaningful: other moves lift a slice edge
    // into a U/D slot, so the table's other columns are never read.)
    permDecode(c, 8, a);
    for (let i = 0; i < 8; i++) ep[i] = a[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let f = 0; f < 6; f++) {
      applyEp(ep, f, epA);
      for (let i = 0; i < 8; i++) aA[i] = epA[i];
      epMove[c * 18 + f * 3] = permEncode(aA, 8);
      applyEp(epA, f, epB);
      for (let i = 0; i < 8; i++) aA[i] = epB[i];
      epMove[c * 18 + f * 3 + 1] = permEncode(aA, 8);
      applyEp(epB, f, epA);
      for (let i = 0; i < 8; i++) aA[i] = epA[i];
      epMove[c * 18 + f * 3 + 2] = permEncode(aA, 8);
    }
  }
  for (let c = 0; c < 24; c++) {
    // Slice permutation: slice edges in slots 8..11, U/D edges home.
    permDecode(c, 4, a);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = a[i] + 8;
    for (let f = 0; f < 6; f++) {
      applyEp(ep, f, epA);
      for (let i = 0; i < 4; i++) aA[i] = epA[8 + i] - 8;
      spMove[c * 18 + f * 3] = permEncode(aA, 4);
      applyEp(epA, f, epB);
      for (let i = 0; i < 4; i++) aA[i] = epB[8 + i] - 8;
      spMove[c * 18 + f * 3 + 1] = permEncode(aA, 4);
      applyEp(epB, f, epA);
      for (let i = 0; i < 4; i++) aA[i] = epA[8 + i] - 8;
      spMove[c * 18 + f * 3 + 2] = permEncode(aA, 4);
    }
  }

  sliceTwist = buildCombinedPrune(twistMove, 2187);
  sliceFlip = buildCombinedPrune(flipMove, 2048);
  cpSpPrune = buildCombinedPrune2(cpMove, 40320);
  epSpPrune = buildCombinedPrune2(epMove, 40320);
}

// Combined (permutation, slice perm) distances inside G1: index coord*24 + sp,
// over the phase-2 moves only.
function buildCombinedPrune2(coordMove, nCoord) {
  const size = nCoord * 24;
  const table = new Int8Array(size).fill(-1);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const idx = queue[head++];
    const d = table[idx] + 1;
    const coord = (idx / 24) | 0;
    const sp = idx % 24;
    for (let k = 0; k < P2MOVES.length; k++) {
      const m = P2MOVES[k];
      const ni = coordMove[coord * 18 + m] * 24 + spMove[sp * 18 + m];
      if (table[ni] < 0) { table[ni] = d; queue[tail++] = ni; }
    }
  }
  return table;
}

// Combined (orientation, slice) distances to G1: index coord*495 + slice.
function buildCombinedPrune(coordMove, nCoord) {
  const size = nCoord * 495;
  const table = new Int8Array(size).fill(-1);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const idx = queue[head++];
    const d = table[idx] + 1;
    const coord = (idx / 495) | 0;
    const slice = idx % 495;
    for (let m = 0; m < 18; m++) {
      const ni = coordMove[coord * 18 + m] * 495 + sliceMove[slice * 18 + m];
      if (table[ni] < 0) { table[ni] = d; queue[tail++] = ni; }
    }
  }
  return table;
}

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
// Phase-2 moves only (they keep the cube inside the G1 subgroup):
// U U2 U' D D2 D' R2 L2 F2 B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const IN_P2 = new Uint8Array(18);
for (const m of P2MOVES) IN_P2[m] = 1;

// Moves allowed after a move of face `last` (last 0..5, 6 = no previous move):
// never the same face twice, and opposite faces only in the canonical order
// U D, R L, F B (the two commute, so the other order reaches the same cube).
function nextMoves(moves) {
  const out = [];
  for (let last = 0; last <= 6; last++) {
    const arr = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last !== 6 && (f === last || f === last - 3)) continue;
      arr.push(m);
    }
    out.push(arr);
  }
  return out;
}
const NEXT1 = nextMoves(ALL18);
const NEXT2 = nextMoves(P2MOVES);

// Composed permutation for each of the 18 moves: applying move m sends the
// piece at slot CPM[m][i] (EPM[m][i]) to slot i. Built by composing the
// quarter turn power+1 times, so a half turn or prime moves pieces correctly.
const CPM = [], EPM = [];
for (let f = 0; f < 6; f++) {
  for (let p = 0; p < 3; p++) {
    const cpm = [0, 1, 2, 3, 4, 5, 6, 7];
    const epm = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    for (let t = 0; t <= p; t++) {
      for (let i = 0; i < 8; i++) cpm[i] = CP[f][cpm[i]];
      for (let i = 0; i < 12; i++) epm[i] = EP[f][epm[i]];
    }
    CPM.push(cpm); EPM.push(epm);
  }
}

// ---------- search ----------
// Phase 1: depth-first search to the G1 subgroup, deepened one move at a time,
// pruned by the combined (orientation, slice) distance. At each G1 node it
// tries phase 2. Phase 2: depth-first search inside G1, deepened from its
// lower bound, pruned by the permutation distances. The best total found
// inside the node budget wins. Node caps are fixed counts, so the run is
// identical every time it executes.
//
// Phase 1 keeps the twist/flip/slice coordinates as scalars and the corner and
// edge permutations as one row per depth in CP_ST / EP_ST, so a G1 node's
// phase-2 coordinates are read straight off its row. Phase 2 keeps its three
// coordinates as scalars (phase-2 moves never leave G1, so the coordinate
// tables stay exact there).
let initTwist, initFlip, initSlice;
let curTwist, curFlip, curSlice;
const CP_ST = new Int8Array(8 * 13);
const EP_ST = new Int8Array(12 * 13);
let curCp, curEp, curSp;
let NODES = 0, NODE_CAP = 0, STOP = false;
const SOL = new Array(24);
let BEST = null, BEST_LEN = 23;

function dist1() {
  const a = sliceTwist[curTwist * 495 + curSlice];
  const b = sliceFlip[curFlip * 495 + curSlice];
  return a > b ? a : b;
}
function dist2() {
  const a = cpSpPrune[curCp * 24 + curSp];
  const b = epSpPrune[curEp * 24 + curSp];
  return a > b ? a : b;
}

function phase2(depth, togo, start, last) {
  NODES++;
  if (NODES > NODE_CAP) { STOP = true; return false; }
  if (togo === 0) return curCp === 0 && curEp === 0 && curSp === 0;
  if (dist2() > togo) return false;
  const next = NEXT2[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    const f = (m / 3) | 0;
    const oc = curCp, oe = curEp, os = curSp;
    curCp = cpMove[curCp * 18 + m];
    curEp = epMove[curEp * 18 + m];
    curSp = spMove[curSp * 18 + m];
    SOL[start + depth] = m;
    if (phase2(depth + 1, togo - 1, start, f)) return true;
    curCp = oc; curEp = oe; curSp = os;
    if (STOP) return false;
  }
  return false;
}

// Try to finish the phase-1 path of length d1 inside G1, shortest first.
function startPhase2(d1) {
  const cpOff = d1 * 8, epOff = d1 * 12;
  const cpA = new Array(8), epA = new Array(8), spA = new Array(4);
  for (let i = 0; i < 8; i++) { cpA[i] = CP_ST[cpOff + i]; epA[i] = EP_ST[epOff + i]; }
  for (let i = 0; i < 4; i++) spA[i] = EP_ST[epOff + 8 + i] - 8;
  curCp = permEncode(cpA, 8);
  curEp = permEncode(epA, 8);
  curSp = permEncode(spA, 4);
  const last = d1 === 0 ? 6 : (SOL[d1 - 1] / 3) | 0;
  for (let d2 = dist2(); d1 + d2 < BEST_LEN; d2++) {
    if (phase2(0, d2, d1, last)) {
      BEST = SOL.slice(0, d1 + d2);
      BEST_LEN = d1 + d2;
      return;
    }
    if (STOP) return;
  }
}

function phase1(depth, togo, last) {
  NODES++;
  if (NODES > NODE_CAP) { STOP = true; return; }
  if (togo === 0) {
    // At a G1 node exactly d1 deep. Skip it when the last phase-1 move is a
    // phase-2 move: dropping that move reaches the same G1 state shorter.
    if (curTwist === 0 && curFlip === 0 && curSlice === 0 &&
        (depth === 0 || !IN_P2[SOL[depth - 1]])) startPhase2(depth);
    return;
  }
  if (dist1() > togo) return;
  const next = NEXT1[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    const f = (m / 3) | 0;
    const a = curTwist, b = curFlip, c = curSlice;
    curTwist = twistMove[curTwist * 18 + m];
    curFlip = flipMove[curFlip * 18 + m];
    curSlice = sliceMove[curSlice * 18 + m];
    const cpOff = depth * 8, epOff = depth * 12;
    const cpm = CPM[m], epm = EPM[m];
    for (let i = 0; i < 8; i++) CP_ST[cpOff + 8 + i] = CP_ST[cpOff + cpm[i]];
    for (let i = 0; i < 12; i++) EP_ST[epOff + 12 + i] = EP_ST[epOff + epm[i]];
    SOL[depth] = m;
    phase1(depth + 1, togo - 1, f);
    curTwist = a; curFlip = b; curSlice = c;
    if (STOP) return;
  }
}

// The shortest solution found inside nodeCap moves (at most 22), or [] when
// none fits: the loop deepens phase 1 while a shorter total is still possible.
function solveCube(cube, nodeCap) {
  initTwist = twistEncode(cube.co);
  initFlip = flipEncode(cube.eo);
  initSlice = sliceEncode(cube.ep);
  for (let i = 0; i < 8; i++) CP_ST[i] = cube.cp[i];
  for (let i = 0; i < 12; i++) EP_ST[i] = cube.ep[i];
  NODES = 0; NODE_CAP = nodeCap; STOP = false;
  BEST = null; BEST_LEN = 23;
  for (let d1 = 0; d1 < BEST_LEN && !STOP; d1++) {
    curTwist = initTwist; curFlip = initFlip; curSlice = initSlice;
    phase1(0, d1, 6);
  }
  return BEST ?? [];
}

// Node budget per cube. The first solution lands fast; the loop then keeps
// hunting shorter ones until the budget is spent.
const NODE_CAP_PER_CUBE = 4000000;

// ---------- driver ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
for (const id of readdirSync(I).sort()) {
  const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const sol = solveCube(cube, NODE_CAP_PER_CUBE);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
