/-
The data from which the surface of a pseudo-Anosov map is glued.
-/
import Canon.Lemmas.Surface.FatGraph.CyclicOrder
import Canon.Lemmas.Surface.FatGraph.Subdivide

/-!
# Gluing data of an efficient fat map

Over a vertex, a pair of strands which leave one vertex of the subdivided source is a chord of
the disc at that vertex, which misses the puncture if the vertex is marked.  The end of a chord at
a dart is named by a key: at an unmarked vertex of valence `N` the key `r` in `1, …, N - 1` says
that the other end is `r` steps of the rotation further on; at a marked one the keys `1, …, N`
are the chords with the puncture free arc starting at the dart, with so many steps, and the key
`2 * N + 1 - k` is the chord whose free arc of `k` steps ends at the dart.  Chord ends without
crossings at one dart thus have keys decreasing in the order of the strands, and the key `0`
stands for a degenerate chord.

Every dart `a` has a rectangle of length `w a` and width `v a`, with the coordinate across it
increasing from left to right, as the order of the strands does, so the side along which the
boundary cycle of the dart runs is at height `0`.  The short side at the tail is cut into the
intervals of the chord ends, from the largest key down.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.keyBound`, `Surface.FatGraph.mateDart`, `Surface.FatGraph.mate`: chord
  ends.
* `Surface.FatGraph.FatMap.turnKey`, `Surface.FatGraph.FatMap.imageKey`: chords of a fat map.
* `Surface.FatGraph.FatMap.GluingData`: lengths, widths, chord weights and the folding of the
  boundary cycles, with the equations which make the stretched map well defined.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The keys of chord ends at a dart are below this number and positive. -/
def keyBound (G : FatGraph) (a : G.Dart) : ℕ :=
  if a ∈ G.marked then 2 * G.valence a + 1 else G.valence a

/-- The dart at the other end of a chord. -/
def mateDart (G : FatGraph) (e : G.Dart × ℕ) : G.Dart :=
  (G.σ ^ (if e.1 ∈ G.marked ∧ G.valence e.1 < e.2 then e.2 - 1 else e.2)) e.1

/-- The other end of a chord. -/
def mate (G : FatGraph) (e : G.Dart × ℕ) : G.Dart × ℕ :=
  (G.mateDart e, G.keyBound e.1 - e.2)

/-- A chord with its puncture free arc starting at `b` passes over the dart `σ ^ i b`. -/
def IsCovered (G : FatGraph) (x : G.Dart → ℕ → ℝ) (a : G.Dart) : Prop :=
  ∃ (b : G.Dart) (i r : ℕ), (G.σ ^ i) b = a ∧ 0 < i ∧ i < r ∧ r ≤ G.valence b ∧ 0 < x b r

namespace FatMap

variable (g : FatMap G H)

/-- The key at `x` of the chord joining two strands which leave one unmarked vertex of the
subdivided source. -/
def turnKey (x y : g.Strands) : ℕ :=
  if x.over ∉ H.marked ∧ x.over = y.over then 0
  else if g.IsFree x y then g.arcLen x y
  else if g.arcLen y x = 0 then 0 else H.keyBound x.over - g.arcLen y x

/-- The key of the image of a chord end of the source; its dart is the image of the dart. -/
def imageKey (e : G.Dart × ℕ) : ℕ :=
  let x := g.first e.1
  let y := g.first (G.mateDart e)
  if e.1 ∈ G.marked then
    if e.2 ≤ G.valence e.1 then g.arcLen x y
    else if g.arcLen y x = 0 then 0 else H.keyBound x.over - g.arcLen y x
  else g.turnKey x y

/-- The image of a chord end. -/
def endImage (e : G.Dart × ℕ) : H.Dart × ℕ :=
  ((g.first e.1).over, g.imageKey e)

/-- The strands of a dart, in the order of its image. -/
def strandList (d : G.Dart) : List g.Strands :=
  (List.finRange (g.word d).length).map fun i => ⟨d, i⟩

/-- The strand `t` follows the strand `s` in the order over their dart. -/
def IsLtSucc (s t : g.Strands) : Prop :=
  g.lt s t ∧ ∀ u, g.lt s u → ¬ g.lt u t

end FatMap

/-- The height at which the interval of a chord end starts on the short side of its dart. -/
def sideStart (G : FatGraph) (x : G.Dart → ℕ → ℝ) (e : G.Dart × ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioo e.2 (G.keyBound e.1), x e.1 r

/-- The height of the left edge of a strand in the rectangle under it, when widths shrink by
`c`. -/
def FatMap.strandPos (g : FatMap G G) (v : G.Dart → ℝ) (c : ℝ) (s : g.Strands) : ℝ :=
  (∑ t ∈ Finset.univ.filter (fun t => g.lt t s), v t.1) / c

/-- The part of a boundary cycle after the corner at the head of `c`, of the given length. -/
def boundarySegment (G : FatGraph) (c : G.Dart) (n : ℕ) : List G.Dart :=
  (List.range n).map fun i => G.next^[i + 1] c

/-- Lengths, widths and chord weights of a fat map of a graph to itself, with the cusps of its
boundary cycles, from which a pseudo-Anosov map is glued.  A cusp `c` is the corner at the head
of `c` on its boundary cycle. -/
structure FatMap.GluingData (g : FatMap G G) where
  /-- The lengths of the rectangles. -/
  w : G.Dart → ℝ
  /-- The widths of the rectangles. -/
  v : G.Dart → ℝ
  one_lt_growth : 1 < g.growth
  isLength_w : G.IsLength w
  isLength_v : G.IsLength v
  /-- The images are stretched by the growth. -/
  stretch_w : ∀ d, g.stretch w d = g.growth * w d
  /-- The shrunk strands fill every rectangle. -/
  sum_over : ∀ h, ∑ s ∈ Finset.univ.filter (fun s : g.Strands => s.over = h), v s.1 =
    g.growth * v h
  /-- The weights of the chord ends. -/
  x : G.Dart → ℕ → ℝ
  x_nonneg : ∀ a r, 0 ≤ x a r
  x_eq_zero : ∀ a r, r = 0 ∨ G.keyBound a ≤ r → x a r = 0
  x_mate : ∀ a r, 0 < x a r → x (G.mate (a, r)).1 (G.mate (a, r)).2 = x a r
  /-- The chord ends fill the short side. -/
  sum_x : ∀ a, ∑ r ∈ Finset.range (G.keyBound a), x a r = v a
  /-- The weights are invariant. -/
  x_invariant : ∀ (h : G.Dart) (q : ℕ), 0 < q → g.growth * x h q =
    (∑ s ∈ Finset.univ.filter
      (fun s : g.Strands => (s.2 : ℕ) ≠ 0 ∧ s.over = h ∧ g.turnKey s (g.nextStrand s) = q), v s.1) +
    ∑ a ∈ Finset.univ.filter (fun a => (g.first a).over = h),
      ∑ r ∈ (Finset.range (G.keyBound a)).filter (fun r => g.imageKey (a, r) = q), x a r
  /-- The chords do not cross: one which starts inside the free arc of another one ends in it. -/
  noncrossing : ∀ (a : G.Dart) (r i s : ℕ), 0 < x a r → 0 < x ((G.σ ^ i) a) s → r ≤ G.valence a →
    s ≤ G.valence a → 0 < i → i < r → i + s ≤ r ∨ (a ∉ G.marked ∧ G.valence a ≤ i + s)
  /-- The chord at an inner point of a strand goes to a chord. -/
  turn_mate : ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 → 0 < x s.over (g.turnKey s (g.nextStrand s)) ∧
    G.mate (s.over, g.turnKey s (g.nextStrand s)) =
      ((g.nextStrand s).over, g.turnKey (g.nextStrand s) s)
  /-- A strand lies in the interval of its chord. -/
  strandPos_mem : ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 →
    let e := (s.over, g.turnKey s (g.nextStrand s))
    G.sideStart x e ≤ g.strandPos v g.growth s ∧
      g.strandPos v g.growth s + v s.1 / g.growth ≤ G.sideStart x e + x e.1 e.2
  /-- The two strands at an inner point are glued to each other by the chord. -/
  strandPos_turn : ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 →
    let e := (s.over, g.turnKey s (g.nextStrand s))
    g.strandPos v g.growth s + g.strandPos v g.growth (g.nextStrand s) + v s.1 / g.growth =
      G.sideStart x e + G.sideStart x (G.mate e) + x e.1 e.2
  /-- Chords go to chords. -/
  endImage_mate : ∀ a r, 0 < x a r → 0 < x (g.endImage (a, r)).1 (g.endImage (a, r)).2 ∧
    g.endImage (G.mate (a, r)) = G.mate (g.endImage (a, r))
  /-- The shrunk interval of a chord end lies in the interval of its image. -/
  endPos_mem : ∀ a r, 0 < x a r →
    let e := g.endImage (a, r)
    let p := g.strandPos v g.growth (g.first a) + G.sideStart x (a, r) / g.growth
    G.sideStart x e ≤ p ∧ p + x a r / g.growth ≤ G.sideStart x e + x e.1 e.2
  /-- The shrunk intervals of the two ends of a chord are glued to each other by its image. -/
  endPos_mate : ∀ a r, 0 < x a r →
    let e := g.endImage (a, r)
    let b := G.mate (a, r)
    g.strandPos v g.growth (g.first a) + G.sideStart x (a, r) / g.growth +
        (g.strandPos v g.growth (g.first b.1) + G.sideStart x b / g.growth) + x a r / g.growth =
      G.sideStart x e + G.sideStart x (G.mate e) + x e.1 e.2
  /-- The chords of the region at the corner from a dart to the next one of its vertex. -/
  chain : G.Dart → List (G.Dart × ℕ)
  chain_ne_nil : ∀ a, chain a ≠ []
  /-- The region starts at the end of height `v a` of the side of the dart. -/
  chain_head : ∀ a, ∀ e ∈ (chain a).head?, e.1 = a ∧ 0 < x a e.2 ∧ ∀ r < e.2, x a r = 0
  /-- It goes on from the other end of a chord to the neighbouring end on its left. -/
  chain_step : ∀ a, (chain a).IsChain fun e e' =>
    e'.1 = (G.mate e).1 ∧ (G.mate e).2 < e'.2 ∧ 0 < x e'.1 e'.2 ∧
      (∀ r, (G.mate e).2 < r → r < e'.2 → x e'.1 r = 0)
  /-- It ends at the end of height zero of the side of the next dart. -/
  chain_last : ∀ a, ∀ e ∈ (chain a).getLast?, (G.mate e).1 = G.σ a ∧
    ∀ r, (G.mate e).2 < r → x (G.σ a) r = 0
  /-- At a marked vertex every corner has a chord over it, so the puncture is in a region of its
  own, the one met at the gaps of the uncovered darts. -/
  exists_over_corner : ∀ a ∈ G.marked, ∃ (b : G.Dart) (i r : ℕ),
    (G.σ ^ i) b = a ∧ i < r ∧ r ≤ G.valence b ∧ 0 < x b r
  /-- The puncture goes to the puncture. -/
  not_isCovered_base : ∀ a ∈ G.marked, ¬ G.IsCovered x a → ¬ G.IsCovered x (g.first a).over
  /-- The cusps. -/
  cusps : Set G.Dart
  /-- Every boundary cycle has a cusp. -/
  exists_cusp : ∀ d, ∃ i : ℕ, G.next^[i + 1] d ∈ cusps
  /-- The region at a cusp has at least two chords. -/
  two_le_chain : ∀ c ∈ cusps, 2 ≤ (chain (G.τ c)).length
  /-- The number of darts from a cusp to the next one. -/
  segLen : G.Dart → ℕ
  segLen_spec : ∀ c ∈ cusps, 0 < segLen c ∧ G.next^[segLen c] c ∈ cusps ∧
    ∀ i, 0 < i → i < segLen c → G.next^[i] c ∉ cusps
  /-- The image of a cusp. -/
  cuspMap : G.Dart → G.Dart
  bijOn_cuspMap : Set.BijOn cuspMap cusps cusps
  cuspMap_next : ∀ c ∈ cusps,
    cuspMap (G.next^[segLen c] c) = G.next^[segLen (cuspMap c)] (cuspMap c)
  /-- The strands before a cusp which are folded. -/
  back : G.Dart → List g.Strands
  /-- The strands after a cusp which are folded. -/
  forth : G.Dart → List g.Strands
  /-- The strands after a cusp which stay on the boundary. -/
  rest : G.Dart → List g.Strands
  segment_eq : ∀ c ∈ cusps, (G.boundarySegment c (segLen c)).flatMap g.strandList =
    forth c ++ rest c ++ back (G.next^[segLen c] c)
  /-- Folded strands are neighbours, taken from the cusp outwards. -/
  fold : ∀ c ∈ cusps, List.Forall₂ (fun b f => ∃ u, b.IsRev u ∧ g.IsLtSucc u f)
    (back c).reverse (forth c)
  /-- The other strands are the outermost ones and run along the image segment. -/
  rest_outer : ∀ c ∈ cusps, (∀ s ∈ rest c, ∀ t, ¬ g.lt t s) ∧
    (rest c).map Strand.over = G.boundarySegment (cuspMap c) (segLen (cuspMap c))
  /-- The length along which the boundary is folded at a cusp. -/
  h : G.Dart → ℝ
  h_pos : ∀ c ∈ cusps, 0 < h c
  h_cuspMap : ∀ c ∈ cusps, h (cuspMap c) = g.growth * h c - ((forth c).map (w ·.over)).sum
  h_segment : ∀ c ∈ cusps,
    ((G.boundarySegment c (segLen c)).map w).sum = h c + h (G.next^[segLen c] c)
  /-- A corner which is no cusp and has no chord across it is where the segment ends its fold. -/
  link : ∀ c ∈ cusps, ∀ i, 0 < i → i < segLen c → 2 ≤ (chain (G.τ (G.next^[i] c))).length →
    ((G.boundarySegment c i).map w).sum = h c

end FatGraph

end Surface

end
