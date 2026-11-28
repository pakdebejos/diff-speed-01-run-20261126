// Variant A — straightforward optimized Myers (the fast one).
// Forward Myers greedy search with V snapshots (one Int32Array per depth), integer-hashed lines,
// prefix/suffix trim, and a backtrack that reconstructs the exact script. Mirrors makefun-diff 1.0.0's
// rule exactly: deletion-preferred tie-break, no edge-diagonal pruning, snakes follow every run of equal
// lines. The inner diagonal loop is unrolled x2 for instruction-level parallelism. Pure JS, no deps.
const KEEP = 0, DELETE = 1, INSERT = 2;

function tokenizeIds(text, map) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const nLines = parts[last] === '' ? last : parts.length;
  const ids = new Int32Array(nLines);
  for (let i = 0; i < nLines; i++) {
    let id = map.get(parts[i]);
    if (id === undefined) { id = map.size; map.set(parts[i], id); }
    ids[i] = id * 2 + (i < last ? 1 : 0);
  }
  return { parts, ids, nLines };
}

// Edit runs of the middle region a[0..N), b[0..M) as [kind,count] (KEEP=0,DELETE=1,INSERT=2).
function myersRuns(a, b) {
  const N = a.length, M = b.length;
  if (N === 0 && M === 0) return [];
  const Vs = [];
  const v0 = new Int32Array(1);
  let x = 0, y = 0;
  while (x < N && y < M && a[x] === b[y]) { x++; y++; }
  v0[0] = x;
  Vs.push(v0);
  if (x === N && y === M) return [];
  let D = -1, kEnd = 0;
  outer:
  for (let d = 1; d <= N + M; d++) {
    const Vp = Vs[d - 1];
    const Vc = new Int32Array(2 * d + 1);
    Vs.push(Vc);
    const maxJ = 2 * d;
    for (let j = 0; j <= maxJ; j += 4) {
      const k = j - d;
      let xDel = -1, xIns = -1;
      if (j - 2 >= 0) {
        const pv = Vp[j - 2];
        if (pv >= 0 && pv < N) xDel = pv + 1;
      }
      if (j <= maxJ - 2) {
        const pv = Vp[j];
        if (pv >= 0 && pv - (k + 1) < M) xIns = pv;
      }
      if (xDel >= 0 || xIns >= 0) {
        let xx = xDel >= xIns ? xDel : xIns;
        let yy = xx - k;
        while (xx < N && yy < M && a[xx] === b[yy]) { xx++; yy++; }
        Vc[j] = xx;
        if (xx === N && yy === M) { D = d; kEnd = k; break outer; }
      } else Vc[j] = -1;
      const j2 = j + 2;
      if (j2 > maxJ) break;
      const k2 = j2 - d;
      let xDel2 = -1, xIns2 = -1;
      {
        const pv = Vp[j2 - 2];
        if (pv >= 0 && pv < N) xDel2 = pv + 1;
      }
      if (j2 <= maxJ - 2) {
        const pv = Vp[j2];
        if (pv >= 0 && pv - (k2 + 1) < M) xIns2 = pv;
      }
      if (xDel2 >= 0 || xIns2 >= 0) {
        let xx = xDel2 >= xIns2 ? xDel2 : xIns2;
        let yy = xx - k2;
        while (xx < N && yy < M && a[xx] === b[yy]) { xx++; yy++; }
        Vc[j2] = xx;
        if (xx === N && yy === M) { D = d; kEnd = k2; break outer; }
      } else Vc[j2] = -1;
    }
  }
  if (D < 0) throw new Error('myers: no path');
  // Backtrack from (N, M) at depth D.
  const ops = [];
  let X = N, Y = M;
  for (let d = D; d >= 1; d--) {
    const k = X - Y;
    const Vp = Vs[d - 1];
    const j = k + d;
    let xDel = -1, xIns = -1;
    if (j - 2 >= 0) {
      const pv = Vp[j - 2];
      if (pv >= 0 && pv < N) xDel = pv + 1;
    }
    if (j <= 2 * d - 2) {
      const pv = Vp[j];
      if (pv >= 0 && pv - (k + 1) < M) xIns = pv;
    }
    if (xDel >= xIns) {
      const prevX = Vp[j - 2], prevY = prevX - (k - 1);
      const keeps = X - (prevX + 1);
      if (keeps > 0) ops.push([KEEP, keeps]);
      ops.push([DELETE, 1]);
      X = prevX; Y = prevY;
    } else {
      const prevX = Vp[j], prevY = prevX - (k + 1);
      const keeps = X - prevX;
      if (keeps > 0) ops.push([KEEP, keeps]);
      ops.push([INSERT, 1]);
      X = prevX; Y = prevY;
    }
  }
  if (X > 0) ops.push([KEEP, X]);
  ops.reverse();
  // Merge adjacent same-kind runs.
  const runs = [];
  for (const [kind, count] of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  }
  return runs;
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const A = tokenizeIds(input.old, map);
  const B = tokenizeIds(input.new, map);
  const a = A.ids, b = B.ids;
  const n = a.length, m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  runs.push(...myersRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push([KEEP, suffix]);

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const CONTEXT = 3;
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const pA = A.parts, pB = B.parts;
  const lastA = pA.length - 1, lastB = pB.length - 1;
  const writtenA = (op, i) => op + pA[i] + (i < lastA ? '\n' : '\n%\n');
  const writtenB = (op, i) => op + pB[i] + (i < lastB ? '\n' : '\n%\n');
  for (const h of hunks) {
    const first = h[0], last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(writtenA('=', at));
      for (let i = 0; i < c.dels; i++) out.push(writtenA('-', c.o + i));
      for (let i = 0; i < c.ins; i++) out.push(writtenB('+', c.p + i));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(writtenA('=', at));
  }
  return out.join('');
}
