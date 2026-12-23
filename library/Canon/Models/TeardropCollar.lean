import Canon.Geometry.Manifold.Bordism.TwoBordism.Core

/-!
# The teardrop collar

Two open pieces of the quadrant `[0, ∞)²` are glued by affine maps: a neighbourhood `A` of the
corner, `x < 2` and `y < 2`, and a strip `B` along an edge, `1 < s < 5` and `t < 1`.  The part
`s < 2` of the strip is glued to the part `1 < x`, `y < 1` of `A` by `(s, t) = (x, y)`, and the
part `4 < s` to the part `x < 1`, `1 < y` of `A` by `(s, t) = (6 - y, x)`.  The edge `t = 0` of
the strip then runs from the `x`-axis of `A` round to its `y`-axis, so the boundary of the surface
is one arc that leaves the corner and comes back to it: a collar of the boundary of a teardrop.

## Main definitions

* `Manifold.TeardropCollar`: the surface, with its topology and its two charts.
* `Manifold.TeardropCollar.corner`: its corner point.

## Main results

* `Manifold.exists_teardropCollar`: a Hausdorff, second countable smooth surface with corners with
  a point of depth `2` whose depth-one stratum is connected and has that point in its closure.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Manifold

namespace TeardropCollar

/-- The first coordinate of a point of the quadrant. -/
def cx (q : EuclideanQuadrant 2) : ℝ := q.1 0

/-- The second coordinate of a point of the quadrant. -/
def cy (q : EuclideanQuadrant 2) : ℝ := q.1 1

/-- The point of the quadrant with coordinates `(x, y)`; negative values are read as `0`. -/
def pt (x y : ℝ) : EuclideanQuadrant 2 :=
  ⟨!₂[max x 0, max y 0], fun i => by fin_cases i <;> simp⟩

/-- The first coordinate of a point of the quadrant is not negative. -/
theorem cx_nonneg (q : EuclideanQuadrant 2) : 0 ≤ cx q := q.2 0

/-- The second coordinate of a point of the quadrant is not negative. -/
theorem cy_nonneg (q : EuclideanQuadrant 2) : 0 ≤ cy q := q.2 1

/-- The first coordinate of `pt x y` is `x`, or `0` if `x` is negative. -/
@[simp] theorem cx_pt (x y : ℝ) : cx (pt x y) = max x 0 := by simp [cx, pt]

/-- The second coordinate of `pt x y` is `y`, or `0` if `y` is negative. -/
@[simp] theorem cy_pt (x y : ℝ) : cy (pt x y) = max y 0 := by simp [cy, pt]

/-- Two points of the quadrant with the same coordinates are equal. -/
theorem ext {q q' : EuclideanQuadrant 2} (hx : cx q = cx q') (hy : cy q = cy q') : q = q' := by
  apply EuclideanQuadrant.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- A point of the quadrant is the point with its own coordinates. -/
theorem pt_cx_cy (q : EuclideanQuadrant 2) : pt (cx q) (cy q) = q :=
  ext (by simp [cx_nonneg]) (by simp [cy_nonneg])

/-- The first coordinate is continuous. -/
theorem continuous_cx : Continuous cx :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The second coordinate is continuous. -/
theorem continuous_cy : Continuous cy :=
  (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val

/-- The point with continuous coordinates depends continuously on the parameter. -/
theorem continuous_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => pt (f a) (g a) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · simpa using hf.max continuous_const
  · simpa using hg.max continuous_const

/-- The quarter turn that carries the part `x < 1`, `1 < y` of the corner piece onto the part
`4 < s` of the strip: `(s, t) = (6 - y, x)`. -/
def rot (q : EuclideanQuadrant 2) : EuclideanQuadrant 2 := pt (6 - cy q) (cx q)

/-- The inverse quarter turn, from the part `4 < s` of the strip: `(x, y) = (t, 6 - s)`. -/
def rot' (q : EuclideanQuadrant 2) : EuclideanQuadrant 2 := pt (cy q) (6 - cx q)

/-- The quarter turn is continuous. -/
theorem continuous_rot : Continuous rot :=
  continuous_pt (continuous_const.sub continuous_cy) continuous_cx

/-- The inverse quarter turn is continuous. -/
theorem continuous_rot' : Continuous rot' :=
  continuous_pt continuous_cy (continuous_const.sub continuous_cx)

end TeardropCollar

open TeardropCollar in
/-- The teardrop collar: the points of the corner piece `x < 2`, `y < 2` of the quadrant, together
with the points of the middle part `2 ≤ s ≤ 4`, `t < 1` of the strip; the rest of the strip is
glued to the corner piece. -/
def TeardropCollar : Type :=
  {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2} ⊕
    {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}

namespace TeardropCollar

/-- The point of the collar given by a point of the corner piece. -/
def ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) : TeardropCollar := Sum.inl a

/-- The point of the collar given by a point of the middle of the strip. -/
def ofB (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) : TeardropCollar :=
  Sum.inr b

/-- Every point of the collar comes from the corner piece or from the middle of the strip. -/
theorem exists_eq (w : TeardropCollar) : (∃ a, w = ofA a) ∨ ∃ b, w = ofB b := by
  rcases w with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- A point of the corner piece is not a point of the middle of the strip. -/
theorem ofA_ne_ofB (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2})
    (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) : ofA a ≠ ofB b :=
  Sum.inl_ne_inr

/-- The corner of the teardrop collar: the origin of the corner piece. -/
def corner : TeardropCollar :=
  ofA ⟨pt 0 0, by simp⟩

/-- The point of the corner piece with the given coordinates; off the piece, the corner. -/
def inA (q : EuclideanQuadrant 2) : TeardropCollar :=
  if h : cx q < 2 ∧ cy q < 2 then ofA ⟨q, h⟩ else corner

/-- The point of the middle of the strip with the given coordinates; off it, the corner. -/
def inB (q : EuclideanQuadrant 2) : TeardropCollar :=
  if h : 2 ≤ cx q ∧ cx q ≤ 4 ∧ cy q < 1 then ofB ⟨q, h⟩ else corner

/-- On the corner piece, `inA` is the point with the given coordinates. -/
theorem inA_of {q : EuclideanQuadrant 2} (h : cx q < 2 ∧ cy q < 2) : inA q = ofA ⟨q, h⟩ :=
  dif_pos h

/-- On the middle of the strip, `inB` is the point with the given coordinates. -/
theorem inB_of {q : EuclideanQuadrant 2} (h : 2 ≤ cx q ∧ cx q ≤ 4 ∧ cy q < 1) :
    inB q = ofB ⟨q, h⟩ :=
  dif_pos h

/-- The coordinates of a point of the collar in its own piece. -/
def toA : TeardropCollar → EuclideanQuadrant 2 :=
  Sum.elim (fun a => a.1) (fun b => b.1)

/-- The coordinates of a point of the collar in the strip; the points of the corner piece are
carried by the two affine maps of the gluing. -/
def toB : TeardropCollar → EuclideanQuadrant 2 :=
  Sum.elim (fun a => if cy a.1 < 1 then a.1 else rot a.1) (fun b => b.1)

/-- The inverse of the coordinates of the strip. -/
def fromB (q : EuclideanQuadrant 2) : TeardropCollar :=
  if cx q < 2 then inA q else if 4 < cx q then inA (rot' q) else inB q

/-- The points of the collar that lie in the strip. -/
def InStrip : TeardropCollar → Prop :=
  Sum.elim (fun a => (1 < cx a.1 ∧ cy a.1 < 1) ∨ (cx a.1 < 1 ∧ 1 < cy a.1)) (fun _ => True)

/-- The coordinates of a point of the corner piece. -/
theorem toA_ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) : toA (ofA a) = a.1 := rfl

/-- The strip coordinates of a point of the corner piece: its own coordinates below the
line `y = 1`, and their quarter turn otherwise. -/
theorem toB_ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) :
    toB (ofA a) = if cy a.1 < 1 then a.1 else rot a.1 := rfl

/-- The strip coordinates of a point of the middle of the strip. -/
theorem toB_ofB (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) :
    toB (ofB b) = b.1 := rfl

/-- A point of the corner piece lies in the strip when it lies in one of the two glued parts:
`1 < x`, `y < 1` or `x < 1`, `1 < y`. -/
theorem inStrip_ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) :
    InStrip (ofA a) ↔ (1 < cx a.1 ∧ cy a.1 < 1) ∨ (cx a.1 < 1 ∧ 1 < cy a.1) := Iff.rfl

/-- The points of the middle of the strip lie in the strip. -/
theorem inStrip_ofB (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) :
    InStrip (ofB b) := trivial

/-- The first coordinate of the quarter turn of `(x, y)` is `6 - y`. -/
theorem cx_rot {q : EuclideanQuadrant 2} (h : cy q ≤ 6) : cx (rot q) = 6 - cy q := by
  rw [rot, cx_pt, max_eq_left (by linarith)]

/-- The second coordinate of the quarter turn of `(x, y)` is `x`. -/
theorem cy_rot (q : EuclideanQuadrant 2) : cy (rot q) = cx q := by
  rw [rot, cy_pt, max_eq_left (cx_nonneg q)]

/-- The first coordinate of the inverse quarter turn of `(s, t)` is `t`. -/
theorem cx_rot' (q : EuclideanQuadrant 2) : cx (rot' q) = cy q := by
  rw [rot', cx_pt, max_eq_left (cy_nonneg q)]

/-- The second coordinate of the inverse quarter turn of `(s, t)` is `6 - s`. -/
theorem cy_rot' {q : EuclideanQuadrant 2} (h : cx q ≤ 6) : cy (rot' q) = 6 - cx q := by
  rw [rot', cy_pt, max_eq_left (by linarith)]

/-- The inverse quarter turn undoes the quarter turn. -/
theorem rot'_rot {q : EuclideanQuadrant 2} (h : cy q ≤ 6) : rot' (rot q) = q := by
  refine TeardropCollar.ext ?_ ?_
  · rw [cx_rot', cy_rot]
  · rw [cy_rot' (by rw [cx_rot h]; linarith [cy_nonneg q]), cx_rot h]
    ring

/-- The quarter turn undoes the inverse quarter turn. -/
theorem rot_rot' {q : EuclideanQuadrant 2} (h : cx q ≤ 6) : rot (rot' q) = q := by
  refine TeardropCollar.ext ?_ ?_
  · rw [cx_rot (by rw [cy_rot' h]; linarith [cx_nonneg q]), cy_rot' h]
    ring
  · rw [cy_rot, cx_rot']

/-- A point of the strip, read in the collar, is in the strip. -/
theorem inStrip_fromB {q : EuclideanQuadrant 2} (h1 : 1 < cx q) (h5 : cx q < 5) (ht : cy q < 1) :
    InStrip (fromB q) := by
  have hy := cy_nonneg q
  unfold fromB
  by_cases h2 : cx q < 2
  · rw [if_pos h2, inA_of ⟨h2, by linarith⟩]
    exact Or.inl ⟨h1, ht⟩
  · rw [if_neg h2]
    by_cases h4 : 4 < cx q
    · have hx' : cx (rot' q) = cy q := cx_rot' q
      have hy' : cy (rot' q) = 6 - cx q := cy_rot' (by linarith)
      rw [if_pos h4, inA_of ⟨by rw [hx']; linarith, by rw [hy']; linarith⟩]
      exact Or.inr ⟨by rw [hx']; exact ht, by rw [hy']; linarith⟩
    · rw [if_neg h4, inB_of ⟨not_lt.1 h2, not_lt.1 h4, ht⟩]
      trivial

/-- The coordinates of the strip take the points of the strip into `1 < s < 5`, `t < 1`. -/
theorem toB_mem {w : TeardropCollar} (hw : InStrip w) :
    1 < cx (toB w) ∧ cx (toB w) < 5 ∧ cy (toB w) < 1 := by
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
  · have h2 := a.2
    rw [toB_ofA]
    rcases hw with h | h
    · rw [if_pos h.2]
      exact ⟨h.1, by linarith [h2.1], h.2⟩
    · rw [if_neg (not_lt.2 h.2.le), cx_rot (by linarith [h2.2]), cy_rot]
      exact ⟨by linarith [h2.2], by linarith [h.2], h.1⟩
  · have h2 := b.2
    rw [toB_ofB]
    exact ⟨by linarith [h2.1], by linarith [h2.2.1], h2.2.2⟩

/-- On the strip, `fromB` undoes the strip coordinates. -/
theorem fromB_toB {w : TeardropCollar} (hw : InStrip w) : fromB (toB w) = w := by
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
  · have h2 := a.2
    rw [toB_ofA]
    unfold fromB
    rcases hw with h | h
    · rw [if_pos h.2, if_pos h2.1]
      exact inA_of h2
    · have hx' : cx (rot a.1) = 6 - cy a.1 := cx_rot (by linarith [h2.2])
      rw [if_neg (not_lt.2 h.2.le), if_neg (by rw [hx']; linarith [h2.2]),
        if_pos (by rw [hx']; linarith [h2.2]), rot'_rot (by linarith [h2.2])]
      exact inA_of h2
  · have h2 := b.2
    rw [toB_ofB]
    unfold fromB
    rw [if_neg (not_lt.2 h2.1), if_neg (not_lt.2 h2.2.1)]
    exact inB_of h2

/-- On `1 < s < 5`, `t < 1`, the strip coordinates undo `fromB`. -/
theorem toB_fromB {q : EuclideanQuadrant 2} (h1 : 1 < cx q) (h5 : cx q < 5) (ht : cy q < 1) :
    toB (fromB q) = q := by
  have hy := cy_nonneg q
  unfold fromB
  by_cases h2 : cx q < 2
  · rw [if_pos h2, inA_of ⟨h2, by linarith⟩, toB_ofA, if_pos ht]
  · rw [if_neg h2]
    by_cases h4 : 4 < cx q
    · have hx' : cx (rot' q) = cy q := cx_rot' q
      have hy' : cy (rot' q) = 6 - cx q := cy_rot' (by linarith)
      rw [if_pos h4, inA_of ⟨by rw [hx']; linarith, by rw [hy']; linarith⟩, toB_ofA,
        if_neg (by rw [hy']; linarith), rot_rot' (by linarith)]
    · rw [if_neg h4, inB_of ⟨not_lt.1 h2, not_lt.1 h4, ht⟩, toB_ofB]

/-- The chart of the corner piece, as a partial equivalence: its coordinates in the quadrant. -/
def chartA : PartialEquiv TeardropCollar (EuclideanQuadrant 2) where
  toFun := toA
  invFun := inA
  source := range ofA
  target := {q | cx q < 2 ∧ cy q < 2}
  map_source' := by
    rintro _ ⟨a, rfl⟩
    exact a.2
  map_target' := fun q hq => ⟨⟨q, hq⟩, (inA_of hq).symm⟩
  left_inv' := by
    rintro _ ⟨a, rfl⟩
    exact inA_of a.2
  right_inv' := fun q hq => by rw [inA_of hq, toA_ofA]

/-- The chart of the strip, as a partial equivalence: the coordinates of the strip, and on the
two glued parts of the corner piece the two affine maps of the gluing. -/
def chartB : PartialEquiv TeardropCollar (EuclideanQuadrant 2) where
  toFun := toB
  invFun := fromB
  source := {w | InStrip w}
  target := {q | 1 < cx q ∧ cx q < 5 ∧ cy q < 1}
  map_source' := fun _ hw => toB_mem hw
  map_target' := fun _ hq => inStrip_fromB hq.1 hq.2.1 hq.2.2
  left_inv' := fun _ hw => fromB_toB hw
  right_inv' := fun _ hq => toB_fromB hq.1 hq.2.1 hq.2.2

/-! ### The four changes of coordinates -/

/-- Left of `s = 2`, a point of the strip is the point of the corner piece with the same
coordinates. -/
theorem fromB_of_lt {q : EuclideanQuadrant 2} (h2 : cx q < 2) (ht : cy q < 1) :
    fromB q = ofA ⟨q, h2, by linarith⟩ := by
  unfold fromB
  rw [if_pos h2, inA_of ⟨h2, by linarith⟩]

/-- Right of `s = 4`, a point of the strip is the point of the corner piece given by the
inverse quarter turn. -/
theorem fromB_of_gt {q : EuclideanQuadrant 2} (h4 : 4 < cx q) (h5 : cx q < 5) (ht : cy q < 1) :
    ∃ h, fromB q = ofA ⟨rot' q, h⟩ := by
  have hx' : cx (rot' q) = cy q := cx_rot' q
  have hy' : cy (rot' q) = 6 - cx q := cy_rot' (by linarith)
  have h : cx (rot' q) < 2 ∧ cy (rot' q) < 2 := ⟨by rw [hx']; linarith, by rw [hy']; linarith⟩
  refine ⟨h, ?_⟩
  unfold fromB
  rw [if_neg (by linarith), if_pos h4, inA_of h]

/-- Between `s = 2` and `s = 4`, a point of the strip is a point of its middle. -/
theorem fromB_of_mid {q : EuclideanQuadrant 2} (h2 : 2 ≤ cx q) (h4 : cx q ≤ 4) (ht : cy q < 1) :
    fromB q = ofB ⟨q, h2, h4, ht⟩ := by
  unfold fromB
  rw [if_neg (not_lt.2 h2), if_neg (not_lt.2 h4), inB_of ⟨h2, h4, ht⟩]

/-- The change of coordinates from the corner chart to itself is defined on the whole corner
piece. -/
theorem source_AA : (chartA.symm.trans chartA).source = {q | cx q < 2 ∧ cy q < 2} := by
  ext q
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, ⟨q, h⟩, (inA_of h).symm⟩

/-- The change of coordinates from the corner chart to itself is the identity. -/
theorem trans_AA {q : EuclideanQuadrant 2} (h : cx q < 2 ∧ cy q < 2) :
    (chartA.symm.trans chartA) q = q := by
  show toA (inA q) = q
  rw [inA_of h, toA_ofA]

/-- The change of coordinates from the corner chart to the strip chart is defined on the two
glued parts of the corner piece. -/
theorem source_AB : (chartA.symm.trans chartB).source =
    {q | 1 < cx q ∧ cx q < 2 ∧ cy q < 1} ∪ {q | cx q < 1 ∧ 1 < cy q ∧ cy q < 2} := by
  ext q
  constructor
  · rintro ⟨hA, hS⟩
    have hA' : cx q < 2 ∧ cy q < 2 := hA
    have hS' : InStrip (inA q) := hS
    rw [inA_of hA'] at hS'
    rcases (inStrip_ofA _).1 hS' with h | h
    · exact Or.inl ⟨h.1, hA'.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2, hA'.2⟩
  · rintro (⟨h1, h2, ht⟩ | ⟨h1, hy1, hy2⟩)
    · have hA : cx q < 2 ∧ cy q < 2 := ⟨h2, by linarith⟩
      refine ⟨hA, ?_⟩
      show InStrip (inA q)
      rw [inA_of hA]
      exact Or.inl ⟨h1, ht⟩
    · have hA : cx q < 2 ∧ cy q < 2 := ⟨by linarith, hy2⟩
      refine ⟨hA, ?_⟩
      show InStrip (inA q)
      rw [inA_of hA]
      exact Or.inr ⟨h1, hy1⟩

/-- On the first glued part, the change of coordinates from the corner chart to the strip
chart is the identity. -/
theorem trans_AB_of_lt {q : EuclideanQuadrant 2} (h2 : cx q < 2) (ht : cy q < 1) :
    (chartA.symm.trans chartB) q = q := by
  show toB (inA q) = q
  rw [inA_of ⟨h2, by linarith⟩, toB_ofA, if_pos ht]

/-- On the second glued part, the change of coordinates from the corner chart to the strip
chart is the quarter turn. -/
theorem trans_AB_of_gt {q : EuclideanQuadrant 2} (h1 : cx q < 1) (hy1 : 1 < cy q)
    (hy2 : cy q < 2) : (chartA.symm.trans chartB) q = rot q := by
  show toB (inA q) = rot q
  rw [inA_of ⟨by linarith, hy2⟩, toB_ofA, if_neg (not_lt.2 hy1.le)]

/-- The change of coordinates from the strip chart to the corner chart is defined on the two
ends of the strip. -/
theorem source_BA : (chartB.symm.trans chartA).source =
    {q | 1 < cx q ∧ cx q < 2 ∧ cy q < 1} ∪ {q | 4 < cx q ∧ cx q < 5 ∧ cy q < 1} := by
  ext q
  constructor
  · rintro ⟨hB, hS⟩
    have hB' : 1 < cx q ∧ cx q < 5 ∧ cy q < 1 := hB
    have hS' : fromB q ∈ range ofA := hS
    by_cases h2 : cx q < 2
    · exact Or.inl ⟨hB'.1, h2, hB'.2.2⟩
    · by_cases h4 : 4 < cx q
      · exact Or.inr ⟨h4, hB'.2.1, hB'.2.2⟩
      · rw [fromB_of_mid (not_lt.1 h2) (not_lt.1 h4) hB'.2.2] at hS'
        obtain ⟨a, ha⟩ := hS'
        exact absurd ha (ofA_ne_ofB _ _)
  · rintro (⟨h1, h2, ht⟩ | ⟨h4, h5, ht⟩)
    · refine ⟨⟨h1, by linarith, ht⟩, ?_⟩
      show fromB q ∈ range ofA
      rw [fromB_of_lt h2 ht]
      exact mem_range_self _
    · refine ⟨⟨by linarith, h5, ht⟩, ?_⟩
      show fromB q ∈ range ofA
      obtain ⟨h, hq⟩ := fromB_of_gt h4 h5 ht
      rw [hq]
      exact mem_range_self _

/-- On the first end of the strip, the change of coordinates from the strip chart to the
corner chart is the identity. -/
theorem trans_BA_of_lt {q : EuclideanQuadrant 2} (h2 : cx q < 2) (ht : cy q < 1) :
    (chartB.symm.trans chartA) q = q := by
  show toA (fromB q) = q
  rw [fromB_of_lt h2 ht, toA_ofA]

/-- On the second end of the strip, the change of coordinates from the strip chart to the
corner chart is the inverse quarter turn. -/
theorem trans_BA_of_gt {q : EuclideanQuadrant 2} (h4 : 4 < cx q) (h5 : cx q < 5)
    (ht : cy q < 1) : (chartB.symm.trans chartA) q = rot' q := by
  show toA (fromB q) = rot' q
  obtain ⟨h, hq⟩ := fromB_of_gt h4 h5 ht
  rw [hq, toA_ofA]

/-- The change of coordinates from the strip chart to itself is defined on the whole strip. -/
theorem source_BB : (chartB.symm.trans chartB).source = {q | 1 < cx q ∧ cx q < 5 ∧ cy q < 1} := by
  ext q
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, inStrip_fromB h.1 h.2.1 h.2.2⟩

/-- The change of coordinates from the strip chart to itself is the identity. -/
theorem trans_BB {q : EuclideanQuadrant 2} (h : 1 < cx q ∧ cx q < 5 ∧ cy q < 1) :
    (chartB.symm.trans chartB) q = q :=
  toB_fromB h.1 h.2.1 h.2.2

/-- A box `a < x < b`, `y < c` of the quadrant is open. -/
theorem isOpen_lt_lt (a b c : ℝ) :
    IsOpen {q : EuclideanQuadrant 2 | a < cx q ∧ cx q < b ∧ cy q < c} :=
  (isOpen_lt continuous_const continuous_cx).inter
    ((isOpen_lt continuous_cx continuous_const).inter (isOpen_lt continuous_cy continuous_const))

/-- A box `x < a`, `b < y < c` of the quadrant is open. -/
theorem isOpen_lt_lt' (a b c : ℝ) :
    IsOpen {q : EuclideanQuadrant 2 | cx q < a ∧ b < cy q ∧ cy q < c} :=
  (isOpen_lt continuous_cx continuous_const).inter
    ((isOpen_lt continuous_const continuous_cy).inter (isOpen_lt continuous_cy continuous_const))

/-- A box `x < a`, `y < b` of the quadrant is open. -/
theorem isOpen_lt (a b : ℝ) : IsOpen {q : EuclideanQuadrant 2 | cx q < a ∧ cy q < b} :=
  (_root_.isOpen_lt continuous_cx continuous_const).inter
    (_root_.isOpen_lt continuous_cy continuous_const)

/-- The chart that is preferred at a point: the corner chart on the corner piece, the strip chart
on the middle of the strip. -/
def chartOf : TeardropCollar → PartialEquiv TeardropCollar (EuclideanQuadrant 2) :=
  Sum.elim (fun _ => chartA) (fun _ => chartB)

/-- The preferred chart at a point of the corner piece is the corner chart. -/
theorem chartOf_ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) :
    chartOf (ofA a) = chartA := rfl

/-- The preferred chart at a point of the middle of the strip is the strip chart. -/
theorem chartOf_ofB (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) :
    chartOf (ofB b) = chartB := rfl

/-- The two charts of the teardrop collar, with their changes of coordinates: the data from which
its topology and its atlas are built. -/
def core : ChartedSpaceCore (EuclideanQuadrant 2) TeardropCollar where
  atlas := {chartA, chartB}
  chartAt := chartOf
  mem_chart_source w := by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
    · rw [chartOf_ofA]
      exact mem_range_self a
    · rw [chartOf_ofB]
      exact inStrip_ofB b
  chart_mem_atlas w := by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
    · rw [chartOf_ofA]
      exact Or.inl rfl
    · rw [chartOf_ofB]
      exact Or.inr rfl
  open_source := by
    rintro e e' (rfl | rfl) (rfl | rfl)
    · rw [source_AA]
      exact isOpen_lt 2 2
    · rw [source_AB]
      exact (isOpen_lt_lt 1 2 1).union (isOpen_lt_lt' 1 1 2)
    · rw [source_BA]
      exact (isOpen_lt_lt 1 2 1).union (isOpen_lt_lt 4 5 1)
    · rw [source_BB]
      exact isOpen_lt_lt 1 5 1
  continuousOn_toFun := by
    rintro e e' (rfl | rfl) (rfl | rfl)
    · rw [source_AA]
      exact continuousOn_id.congr fun q hq => trans_AA hq
    · rw [source_AB]
      refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt_lt 1 2 1) (isOpen_lt_lt' 1 1 2)
      · exact continuousOn_id.congr fun q hq => trans_AB_of_lt hq.2.1 hq.2.2
      · exact continuous_rot.continuousOn.congr fun q hq => trans_AB_of_gt hq.1 hq.2.1 hq.2.2
    · rw [source_BA]
      refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt_lt 1 2 1) (isOpen_lt_lt 4 5 1)
      · exact continuousOn_id.congr fun q hq => trans_BA_of_lt hq.2.1 hq.2.2
      · exact continuous_rot'.continuousOn.congr fun q hq => trans_BA_of_gt hq.1 hq.2.1 hq.2.2
    · rw [source_BB]
      exact continuousOn_id.congr fun q hq => trans_BB hq

/-- The topology of the teardrop collar: the one that its two charts generate. -/
instance : TopologicalSpace TeardropCollar := core.toTopologicalSpace

/-- The teardrop collar is a surface with corners: it is modelled on the quadrant by its two
charts. -/
instance : ChartedSpace (EuclideanQuadrant 2) TeardropCollar := core.toChartedSpace

/-! ### The two charts and the smooth structure -/

/-- The chart of the corner piece, for the topology of the collar. -/
def oA : OpenPartialHomeomorph TeardropCollar (EuclideanQuadrant 2) :=
  core.openPartialHomeomorph chartA (Or.inl rfl)

/-- The chart of the strip, for the topology of the collar. -/
def oB : OpenPartialHomeomorph TeardropCollar (EuclideanQuadrant 2) :=
  core.openPartialHomeomorph chartB (Or.inr rfl)

/-- The atlas of the collar consists of the corner chart and the strip chart. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph TeardropCollar (EuclideanQuadrant 2)} :
    e ∈ atlas (EuclideanQuadrant 2) TeardropCollar ↔ e = oA ∨ e = oB := by
  constructor
  · intro he
    obtain ⟨e₀, he⟩ := mem_iUnion.1 he
    obtain ⟨he₀, he⟩ := mem_iUnion.1 he
    obtain rfl | rfl := he₀
    · exact Or.inl he
    · exact Or.inr he
  · rintro (rfl | rfl)
    · exact mem_iUnion.2 ⟨chartA, mem_iUnion.2 ⟨Or.inl rfl, rfl⟩⟩
    · exact mem_iUnion.2 ⟨chartB, mem_iUnion.2 ⟨Or.inr rfl, rfl⟩⟩

/-- The quarter turn is the restriction of the affine map `(x, y) ↦ (6 - y, x)` of the plane. -/
theorem val_rot {q : EuclideanQuadrant 2} (h : cy q ≤ 6) : (rot q).1 = !₂[6 - q.1 1, q.1 0] := by
  have h1 : max (6 - cy q) 0 = 6 - cy q := max_eq_left (by linarith)
  have h2 : max (cx q) 0 = cx q := max_eq_left (cx_nonneg q)
  simp only [rot, pt, h1, h2]
  rfl

/-- The inverse quarter turn is the restriction of the affine map `(s, t) ↦ (t, 6 - s)` of the
plane. -/
theorem val_rot' {q : EuclideanQuadrant 2} (h : cx q ≤ 6) : (rot' q).1 = !₂[q.1 1, 6 - q.1 0] := by
  have h1 : max (cy q) 0 = cy q := max_eq_left (cy_nonneg q)
  have h2 : max (6 - cx q) 0 = 6 - cx q := max_eq_left (by linarith)
  simp only [rot', pt, h1, h2]
  rfl

/-- The affine map `(x, y) ↦ (6 - y, x)` of the plane is smooth. -/
theorem contDiff_rot : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
    (!₂[6 - v 1, v 0] : EuclideanSpace ℝ (Fin 2)) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.sub (contDiff_piLp_apply 2)
  · exact contDiff_piLp_apply 2

/-- The affine map `(s, t) ↦ (t, 6 - s)` of the plane is smooth. -/
theorem contDiff_rot' : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
    (!₂[v 1, 6 - v 0] : EuclideanSpace ℝ (Fin 2)) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_piLp_apply 2
  · exact contDiff_const.sub (contDiff_piLp_apply 2)

/-- A map of the quadrant that agrees on a part `S ∩ u` of its domain with a smooth map of the
plane is smooth there, when it is read in the model. -/
theorem contDiffOn_of_eqOn {g : EuclideanQuadrant 2 → EuclideanQuadrant 2}
    {S : Set (EuclideanQuadrant 2)} {u : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ q ∈ S, q.1 ∈ u → (g q).1 = φ q.1) :
    ContDiffOn ℝ ∞
      (modelWithCornersEuclideanQuadrant 2 ∘ g ∘ (modelWithCornersEuclideanQuadrant 2).symm)
      (((modelWithCornersEuclideanQuadrant 2).symm ⁻¹' S ∩
        range (modelWithCornersEuclideanQuadrant 2)) ∩ u) := by
  refine hφ.contDiffOn.congr ?_
  rintro _ ⟨⟨hq, q, rfl⟩, hu⟩
  rw [mem_preimage, ModelWithCorners.left_inv] at hq
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  exact h q hq hu

/-- A half plane `v i < c` is open. -/
theorem isOpen_apply_lt (i : Fin 2) (c : ℝ) : IsOpen {v : EuclideanSpace ℝ (Fin 2) | v i < c} :=
  _root_.isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const

/-- A half plane `c < v i` is open. -/
theorem isOpen_lt_apply (i : Fin 2) (c : ℝ) : IsOpen {v : EuclideanSpace ℝ (Fin 2) | c < v i} :=
  _root_.isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- The teardrop collar is smooth: its changes of coordinates are the identity and two affine
maps. -/
instance : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ TeardropCollar := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  apply contDiffOn_of_locally_contDiffOn
  rintro _ ⟨hv, q, rfl⟩
  rw [mem_preimage, ModelWithCorners.left_inv] at hv
  obtain rfl | rfl := mem_atlas_iff.1 he <;> obtain rfl | rfl := mem_atlas_iff.1 he'
  · refine ⟨univ, isOpen_univ, mem_univ _, contDiffOn_of_eqOn contDiff_id fun q' hq' _ => ?_⟩
    change q' ∈ (chartA.symm.trans chartA).source at hq'
    rw [source_AA] at hq'
    exact congrArg Subtype.val (trans_AA hq')
  · change q ∈ (chartA.symm.trans chartB).source at hv
    rw [source_AB] at hv
    rcases hv with hv | hv
    · refine ⟨_, isOpen_apply_lt 1 1, hv.2.2, contDiffOn_of_eqOn contDiff_id fun q' hq' hu => ?_⟩
      change q' ∈ (chartA.symm.trans chartB).source at hq'
      rw [source_AB] at hq'
      have hu' : cy q' < 1 := hu
      rcases hq' with h | h
      · exact congrArg Subtype.val (trans_AB_of_lt h.2.1 h.2.2)
      · linarith [h.2.1]
    · refine ⟨_, isOpen_lt_apply 1 1, hv.2.1, contDiffOn_of_eqOn contDiff_rot fun q' hq' hu => ?_⟩
      change q' ∈ (chartA.symm.trans chartB).source at hq'
      rw [source_AB] at hq'
      have hu' : 1 < cy q' := hu
      rcases hq' with h | h
      · linarith [h.2.2]
      · exact (congrArg Subtype.val (trans_AB_of_gt h.1 h.2.1 h.2.2)).trans
          (val_rot (by linarith [h.2.2]))
  · change q ∈ (chartB.symm.trans chartA).source at hv
    rw [source_BA] at hv
    rcases hv with hv | hv
    · refine ⟨_, isOpen_apply_lt 0 3, ?_, contDiffOn_of_eqOn contDiff_id fun q' hq' hu => ?_⟩
      · have := hv.2.1
        show cx q < 3
        linarith
      change q' ∈ (chartB.symm.trans chartA).source at hq'
      rw [source_BA] at hq'
      have hu' : cx q' < 3 := hu
      rcases hq' with h | h
      · exact congrArg Subtype.val (trans_BA_of_lt h.2.1 h.2.2)
      · linarith [h.1]
    · refine ⟨_, isOpen_lt_apply 0 3, ?_, contDiffOn_of_eqOn contDiff_rot' fun q' hq' hu => ?_⟩
      · have := hv.1
        show 3 < cx q
        linarith
      change q' ∈ (chartB.symm.trans chartA).source at hq'
      rw [source_BA] at hq'
      have hu' : 3 < cx q' := hu
      rcases hq' with h | h
      · linarith [h.2.1]
      · exact (congrArg Subtype.val (trans_BA_of_gt h.1 h.2.1 h.2.2)).trans
          (val_rot' (by linarith [h.2.1]))
  · refine ⟨univ, isOpen_univ, mem_univ _, contDiffOn_of_eqOn contDiff_id fun q' hq' _ => ?_⟩
    change q' ∈ (chartB.symm.trans chartB).source at hq'
    rw [source_BB] at hq'
    exact congrArg Subtype.val (trans_BB hq')

/-! ### Separation and countability -/

/-- Two distinct points in the source of one chart are separated by open sets. -/
theorem exists_isOpen_disjoint_of_mem_source
    (e : OpenPartialHomeomorph TeardropCollar (EuclideanQuadrant 2)) {w w' : TeardropCollar}
    (hw : w ∈ e.source) (hw' : w' ∈ e.source) (h : w ≠ w') :
    ∃ u v : Set TeardropCollar, IsOpen u ∧ IsOpen v ∧ w ∈ u ∧ w' ∈ v ∧ Disjoint u v := by
  have : T2Space (EuclideanQuadrant 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i : Fin 2, 0 ≤ x i})
  obtain ⟨u, v, hu, hv, hwu, hwv, huv⟩ := t2_separation fun h' => h (e.injOn hw hw' h')
  exact ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v, e.isOpen_inter_preimage hu,
    e.isOpen_inter_preimage hv, ⟨hw, hwu⟩, ⟨hw', hwv⟩,
    (huv.preimage e).mono inter_subset_right inter_subset_right⟩

/-- A point of the corner piece and a point of the middle of the strip are separated by open
sets: a small box at the corner and the part of the strip that stays away from it. -/
theorem exists_isOpen_disjoint_ofA_ofB (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2})
    (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) :
    ∃ u v : Set TeardropCollar, IsOpen u ∧ IsOpen v ∧ ofA a ∈ u ∧ ofB b ∈ v ∧ Disjoint u v := by
  obtain ⟨c, hc, hc2⟩ := exists_between (max_lt a.2.1 a.2.2)
  have hb : c < cx (toB (ofB b)) ∧ cx (toB (ofB b)) < 6 - c ∧ cy (toB (ofB b)) < 1 := by
    rw [toB_ofB]
    exact ⟨by linarith [b.2.1], by linarith [b.2.2.1], b.2.2.2⟩
  refine ⟨oA.source ∩ oA ⁻¹' {q | cx q < c ∧ cy q < c},
    oB.source ∩ oB ⁻¹' {q | c < cx q ∧ cx q < 6 - c ∧ cy q < 1},
    oA.isOpen_inter_preimage (isOpen_lt c c), oB.isOpen_inter_preimage (isOpen_lt_lt c (6 - c) 1),
    ⟨mem_range_self a, (max_lt_iff.1 hc).1, (max_lt_iff.1 hc).2⟩, ⟨inStrip_ofB b, hb⟩, ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨a', rfl⟩, hx, hy⟩ ⟨-, hs⟩
  have hx' : cx a'.1 < c := hx
  have hy' : cy a'.1 < c := hy
  have hs' : c < cx (toB (ofA a')) ∧ cx (toB (ofA a')) < 6 - c ∧ cy (toB (ofA a')) < 1 := hs
  rw [toB_ofA] at hs'
  by_cases h1 : cy a'.1 < 1
  · rw [if_pos h1] at hs'
    linarith [hs'.1]
  · rw [if_neg h1, cx_rot (by linarith)] at hs'
    linarith [hs'.2.1]

/-- The teardrop collar is Hausdorff. -/
instance : T2Space TeardropCollar := by
  refine ⟨fun w w' h => ?_⟩
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w <;> obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := exists_eq w'
  · exact exists_isOpen_disjoint_of_mem_source oA (mem_range_self a) (mem_range_self a') h
  · exact exists_isOpen_disjoint_ofA_ofB a b'
  · obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := exists_isOpen_disjoint_ofA_ofB a' b
    exact ⟨v, u, hv, hu, hbv, hau, huv.symm⟩
  · exact exists_isOpen_disjoint_of_mem_source oB (inStrip_ofB b) (inStrip_ofB b') h

/-- The teardrop collar is second countable: two charts cover it. -/
instance : SecondCountableTopology TeardropCollar := by
  have : SecondCountableTopology (EuclideanQuadrant 2) :=
    inferInstanceAs
      (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // ∀ i : Fin 2, 0 ≤ x i})
  have h3 : 2 ≤ cx (pt 3 0) ∧ cx (pt 3 0) ≤ 4 ∧ cy (pt 3 0) < 1 := by
    rw [cx_pt, cy_pt]
    norm_num
  refine ChartedSpace.secondCountable_of_countable_cover (EuclideanQuadrant 2)
    (s := {corner, ofB ⟨pt 3 0, h3⟩}) (eq_univ_of_forall fun w => ?_) (Set.toFinite _).countable
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
  · exact mem_biUnion (Or.inl rfl) (mem_range_self a)
  · exact mem_biUnion (Or.inr rfl) (inStrip_ofB b)

/-! ### The depth of the points and the stratum of depth one -/

/-- The depth of a point of the corner piece is the number of its coordinates that vanish. -/
theorem cornerIndex_ofA (a : {a : EuclideanQuadrant 2 // cx a < 2 ∧ cy a < 2}) :
    ChartedSpace.cornerIndex (m := 2) (ofA a) =
      (if cx a.1 = 0 then 1 else 0) + if cy a.1 = 0 then 1 else 0 := by
  show (Finset.univ.filter fun i : Fin 2 => (toA (ofA a)).1 i = 0).card = _
  rw [Finset.card_filter, Fin.sum_univ_two]
  rfl

/-- A point of the middle of the strip has depth `1` on the edge `t = 0` and depth `0` off
it. -/
theorem cornerIndex_ofB (b : {b : EuclideanQuadrant 2 // 2 ≤ cx b ∧ cx b ≤ 4 ∧ cy b < 1}) :
    ChartedSpace.cornerIndex (m := 2) (ofB b) = if cy b.1 = 0 then 1 else 0 := by
  show (Finset.univ.filter fun i : Fin 2 => (toB (ofB b)).1 i = 0).card = _
  have h : ¬cx b.1 = 0 := fun h => by linarith [b.2.1]
  rw [Finset.card_filter, Fin.sum_univ_two, toB_ofB]
  exact (congrArg (· + _) (if_neg h)).trans (zero_add _)

/-- The corner has depth `2`. -/
theorem cornerIndex_corner : ChartedSpace.cornerIndex (m := 2) corner = 2 := by
  rw [corner, cornerIndex_ofA, cx_pt, cy_pt]
  simp

/-- The points `(x, 0)` of the corner piece with `0 < x` have depth `1`. -/
theorem cornerIndex_inA_left {x : ℝ} (h0 : 0 < x) (h2 : x < 2) :
    ChartedSpace.cornerIndex (m := 2) (inA (pt x 0)) = 1 := by
  have hx : cx (pt x 0) = x := by rw [cx_pt, max_eq_left h0.le]
  have hy : cy (pt x 0) = 0 := by rw [cy_pt, max_self]
  rw [inA_of ⟨by rw [hx]; exact h2, by rw [hy]; norm_num⟩, cornerIndex_ofA]
  simp [hx, hy, h0.ne']

/-- The points `(0, y)` of the corner piece with `0 < y` have depth `1`. -/
theorem cornerIndex_inA_right {y : ℝ} (h0 : 0 < y) (h2 : y < 2) :
    ChartedSpace.cornerIndex (m := 2) (inA (pt 0 y)) = 1 := by
  have hx : cx (pt 0 y) = 0 := by rw [cx_pt, max_self]
  have hy : cy (pt 0 y) = y := by rw [cy_pt, max_eq_left h0.le]
  rw [inA_of ⟨by rw [hx]; norm_num, by rw [hy]; exact h2⟩, cornerIndex_ofA]
  simp [hx, hy, h0.ne']

/-- Left of `s = 2`, the edge of the strip is the first axis of the corner piece. -/
theorem fromB_edge_of_lt {s : ℝ} (h0 : 0 ≤ s) (h2 : s < 2) : fromB (pt s 0) = inA (pt s 0) := by
  unfold fromB
  rw [if_pos (by rw [cx_pt, max_eq_left h0]; exact h2)]

/-- Right of `s = 4`, the edge of the strip is the second axis of the corner piece. -/
theorem fromB_edge_of_gt {s : ℝ} (h4 : 4 < s) : fromB (pt s 0) = inA (pt 0 (6 - s)) := by
  have hx : cx (pt s 0) = s := by rw [cx_pt, max_eq_left (by linarith)]
  unfold fromB
  rw [if_neg (by rw [hx]; linarith), if_pos (by rw [hx]; exact h4), rot', hx, cy_pt, max_self]

/-- The points `(s, 0)` of the strip have depth `1`. -/
theorem cornerIndex_fromB {s : ℝ} (h1 : 1 < s) (h5 : s < 5) :
    ChartedSpace.cornerIndex (m := 2) (fromB (pt s 0)) = 1 := by
  have hx : cx (pt s 0) = s := by rw [cx_pt, max_eq_left (by linarith)]
  have hy : cy (pt s 0) = 0 := by rw [cy_pt, max_self]
  by_cases h2 : s < 2
  · rw [fromB_edge_of_lt (by linarith) h2]
    exact cornerIndex_inA_left (by linarith) h2
  · by_cases h4 : 4 < s
    · rw [fromB_edge_of_gt h4]
      exact cornerIndex_inA_right (by linarith) (by linarith)
    · rw [fromB_of_mid (by rw [hx]; exact not_lt.1 h2) (by rw [hx]; exact not_lt.1 h4)
        (by rw [hy]; norm_num), cornerIndex_ofB]
      simp [hy]

/-- The stratum of depth one is the union of three arcs: the two axes of the corner piece and
the edge of the strip. -/
theorem setOf_cornerIndex_eq_one :
    {w : TeardropCollar | ChartedSpace.cornerIndex (m := 2) w = 1} =
      (fun x : ℝ => inA (pt x 0)) '' Ioo 0 2 ∪ (fun s : ℝ => fromB (pt s 0)) '' Ioo 1 5 ∪
        (fun y : ℝ => inA (pt 0 y)) '' Ioo 0 2 := by
  ext w
  constructor
  · intro hw
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := exists_eq w
    · rw [mem_ofPred_eq, cornerIndex_ofA] at hw
      have hx := cx_nonneg a.1
      have hy := cy_nonneg a.1
      by_cases hx0 : cx a.1 = 0
      · by_cases hy0 : cy a.1 = 0
        · simp [hx0, hy0] at hw
        · refine Or.inr ⟨cy a.1, ⟨lt_of_le_of_ne hy (Ne.symm hy0), a.2.2⟩, ?_⟩
          show inA (pt 0 (cy a.1)) = ofA a
          rw [← hx0, pt_cx_cy]
          exact inA_of a.2
      · by_cases hy0 : cy a.1 = 0
        · refine Or.inl (Or.inl ⟨cx a.1, ⟨lt_of_le_of_ne hx (Ne.symm hx0), a.2.1⟩, ?_⟩)
          show inA (pt (cx a.1) 0) = ofA a
          rw [← hy0, pt_cx_cy]
          exact inA_of a.2
        · simp [hx0, hy0] at hw
    · rw [mem_ofPred_eq, cornerIndex_ofB] at hw
      have hy0 : cy b.1 = 0 := by
        by_contra h
        simp [h] at hw
      refine Or.inl (Or.inr ⟨cx b.1, ⟨by linarith [b.2.1], by linarith [b.2.2.1]⟩, ?_⟩)
      show fromB (pt (cx b.1) 0) = ofB b
      rw [← hy0, pt_cx_cy]
      exact fromB_of_mid b.2.1 b.2.2.1 b.2.2.2
  · rintro ((⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact cornerIndex_inA_left hx.1 hx.2
    · exact cornerIndex_fromB hs.1 hs.2
    · exact cornerIndex_inA_right hy.1 hy.2

/-- The first axis of the corner piece is a continuous path in the collar. -/
theorem continuousOn_inA_left : ContinuousOn (fun x : ℝ => inA (pt x 0)) (Iio 2) := by
  refine oA.continuousOn_symm.comp (continuous_pt continuous_id continuous_const).continuousOn ?_
  intro x hx
  show cx (pt x 0) < 2 ∧ cy (pt x 0) < 2
  rw [cx_pt, cy_pt]
  exact ⟨max_lt hx (by norm_num), by norm_num⟩

/-- The second axis of the corner piece is a continuous path in the collar. -/
theorem continuousOn_inA_right : ContinuousOn (fun y : ℝ => inA (pt 0 y)) (Iio 2) := by
  refine oA.continuousOn_symm.comp (continuous_pt continuous_const continuous_id).continuousOn ?_
  intro y hy
  show cx (pt 0 y) < 2 ∧ cy (pt 0 y) < 2
  rw [cx_pt, cy_pt]
  exact ⟨by norm_num, max_lt hy (by norm_num)⟩

/-- The edge of the strip is a continuous path in the collar. -/
theorem continuousOn_fromB_edge : ContinuousOn (fun s : ℝ => fromB (pt s 0)) (Ioo 1 5) := by
  refine oB.continuousOn_symm.comp (continuous_pt continuous_id continuous_const).continuousOn ?_
  intro s hs
  show 1 < cx (pt s 0) ∧ cx (pt s 0) < 5 ∧ cy (pt s 0) < 1
  rw [cx_pt, cy_pt, max_eq_left (by linarith [hs.1])]
  exact ⟨hs.1, hs.2, by norm_num⟩

/-- The stratum of depth one is connected: the edge of the strip joins the two axes of the corner
piece. -/
theorem isPreconnected_cornerIndex_eq_one :
    IsPreconnected {w : TeardropCollar | ChartedSpace.cornerIndex (m := 2) w = 1} := by
  rw [setOf_cornerIndex_eq_one]
  have h1 := (isPreconnected_Ioo (a := (0 : ℝ)) (b := 2)).image _
    (continuousOn_inA_left.mono Ioo_subset_Iio_self)
  have h2 := (isPreconnected_Ioo (a := (1 : ℝ)) (b := 5)).image _ continuousOn_fromB_edge
  have h3 := (isPreconnected_Ioo (a := (0 : ℝ)) (b := 2)).image _
    (continuousOn_inA_right.mono Ioo_subset_Iio_self)
  refine IsPreconnected.union (inA (pt 0 (3 / 2))) (Or.inr ⟨9 / 2, by norm_num, ?_⟩)
    ⟨3 / 2, by norm_num, rfl⟩
    (IsPreconnected.union (inA (pt (3 / 2) 0)) ⟨3 / 2, by norm_num, rfl⟩
      ⟨3 / 2, by norm_num, fromB_edge_of_lt (by norm_num) (by norm_num)⟩ h1 h2) h3
  show fromB (pt (9 / 2) 0) = inA (pt 0 (3 / 2))
  rw [fromB_edge_of_gt (by norm_num)]
  norm_num

/-- The corner lies in the closure of the stratum of depth one. -/
theorem corner_mem_closure :
    corner ∈ closure {w : TeardropCollar | ChartedSpace.cornerIndex (m := 2) w = 1} := by
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 2) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨le_rfl, by norm_num⟩
  have hc : ContinuousWithinAt (fun x : ℝ => inA (pt x 0)) (Ioo 0 2) 0 :=
    (continuousOn_inA_left.continuousAt (Iio_mem_nhds (by norm_num))).continuousWithinAt
  have hcorner : inA (pt 0 0) = corner := inA_of _
  have h := hc.mem_closure_image h0
  rw [hcorner] at h
  refine closure_mono ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact cornerIndex_inA_left hx.1 hx.2

end TeardropCollar

/-- The teardrop collar: there is a Hausdorff, second countable smooth surface with corners with a
point `p` of depth `2` whose depth-one stratum is connected and has `p` in its closure. The
surface therefore has only one connected face, the closure of that stratum, and this face passes
through the corner `p`; in a manifold with faces a point of depth `2` lies on two of them. -/
theorem exists_teardropCollar :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanQuadrant 2) X) (p : X),
      T2Space X ∧ SecondCountableTopology X ∧
      IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ X ∧
      ChartedSpace.cornerIndex (m := 2) p = 2 ∧
      IsPreconnected {y : X | ChartedSpace.cornerIndex (m := 2) y = 1} ∧
      p ∈ closure {y : X | ChartedSpace.cornerIndex (m := 2) y = 1} :=
  ⟨TeardropCollar, inferInstance, inferInstance, TeardropCollar.corner, inferInstance,
    inferInstance, inferInstance, TeardropCollar.cornerIndex_corner,
    TeardropCollar.isPreconnected_cornerIndex_eq_one, TeardropCollar.corner_mem_closure⟩

end Manifold
