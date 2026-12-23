/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Tangle.Basic
import Canon.Lemmas.Geometry.RoundCircle

/-!
# The end points and the oriented image of a tangle

An arc of a tangle `T : Tangle X` ends at a top or at a bottom end point, as the skeleton `X`
prescribes. This file reads the skeleton back from the tangle: an end of an arc lies at a given
bottom or top end point of the tangle exactly when the skeleton sends it there. It also
describes the oriented image of a tangle near its end points and for vertical strands.

## Main definitions

* `Tangle.widen`: a tangle in a wider box.

## Main statements

* `Tangle.arc_end_eq_bottom_iff`, `Tangle.arc_end_eq_top_iff`: the end of an arc lies at a given
  end point exactly when the skeleton says so.
* `Tangle.arc_apply_of_deriv_eq_zero`: an arc whose velocity has no component in the directions
  of `x` and `y` on an interval is a vertical segment there.
* `Tangle.orientedImage_eq_empty`, `Tangle.eq_zero_of_orientedImage_eq_empty`: the oriented
  image of a tangle is empty exactly when the tangle has no circles and no arcs.
* `Tangle.image_unitTangent_strand_up`, `Tangle.image_unitTangent_strand_down`: the oriented
  image of a vertical strand.
* `Tangle.exists_topX_of_mem_orientedImage`: the points of the oriented image at the height of
  the box are the top end points.
-/

open Set
open scoped ContDiff

namespace Tangle

variable {X : TangleSkeleton}

/-- The end `b` of the arc `j` lies at the bottom end point `k` exactly when the skeleton sends
this end to `k`. -/
theorem arc_end_eq_bottom_iff (T : Tangle X) (j : Fin X.arcs) (b : Bool) (k : Fin X.bottom) :
    T.arc j (if b then 1 else 0) = !₂[T.bottomX k, 0, 0] ↔ X.ends (j, b) = .inr k := by
  rw [T.arc_end j b]
  cases h : X.ends (j, b) with
  | inl k' =>
    simp only [Sum.elim_inl, reduceCtorEq, iff_false]
    intro e
    exact T.height_pos.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e)
  | inr k' =>
    simp only [Sum.elim_inr, Sum.inr.injEq]
    constructor
    · intro e
      exact T.bottomX_strictMono.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
    · rintro rfl
      rfl

/-- The end `b` of the arc `j` lies at the top end point `k` exactly when the skeleton sends
this end to `k`. -/
theorem arc_end_eq_top_iff (T : Tangle X) (j : Fin X.arcs) (b : Bool) (k : Fin X.top) :
    T.arc j (if b then 1 else 0) = !₂[T.topX k, 0, T.height] ↔ X.ends (j, b) = .inl k := by
  rw [T.arc_end j b]
  cases h : X.ends (j, b) with
  | inl k' =>
    simp only [Sum.elim_inl, Sum.inl.injEq]
    constructor
    · intro e
      exact T.topX_strictMono.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e)
    · rintro rfl
      rfl
  | inr k' =>
    simp only [Sum.elim_inr, reduceCtorEq, iff_false]
    intro e
    exact T.height_pos.ne (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e)

/-- A point of space is the point with its three coordinates. -/
theorem vec_apply_eq (v : EuclideanSpace ℝ (Fin 3)) : !₂[v 0, v 1, v 2] = v := by
  ext i
  fin_cases i <;> rfl

/-- The end points of the arcs lie in the plane `y = 0`. -/
theorem arc_end_apply_one (T : Tangle X) (j : Fin X.arcs) (b : Bool) :
    T.arc j (if b then 1 else 0) 1 = 0 := by
  rw [T.arc_end j b]
  cases X.ends (j, b) <;> rfl

/-- The coordinates of an arc are differentiable, with the coordinates of the velocity as
derivatives. -/
theorem hasDerivAt_arc_apply (T : Tangle X) (j : Fin X.arcs) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun s => T.arc j s i) (deriv (T.arc j) s i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
    ((T.arc_contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt

/-- An arc whose velocity has no component in the direction `i` along the interval `[a, b]` has
a constant coordinate `i` there: for `i = 0` and `i = 1` together, the arc is a vertical segment
on this interval. -/
theorem arc_apply_of_deriv_eq_zero (T : Tangle X) (j : Fin X.arcs) (i : Fin 3) {a b : ℝ}
    (h : ∀ s ∈ Icc a b, deriv (T.arc j) s i = 0) {s : ℝ} (hs : s ∈ Icc a b) :
    T.arc j s i = T.arc j a i := by
  refine constant_of_has_deriv_right_zero (f := fun s => T.arc j s i)
    (fun x _ => (T.hasDerivAt_arc_apply j i x).continuousAt.continuousWithinAt)
    (fun x hx => ?_) s hs
  have hd := T.hasDerivAt_arc_apply j i x
  rw [h x ⟨hx.1, hx.2.le⟩] at hd
  exact hd.hasDerivWithinAt

/-- An arc with a constant coordinate `i` along the interval `[a, b]` has a velocity without
component in the direction `i` there, at the end points of the interval too. -/
theorem deriv_arc_apply_eq_zero (T : Tangle X) (j : Fin X.arcs) (i : Fin 3) {a b : ℝ}
    (hab : a < b) (h : ∀ s ∈ Icc a b, T.arc j s i = T.arc j a i) {s : ℝ} (hs : s ∈ Icc a b) :
    deriv (T.arc j) s i = 0 := by
  have hd := (T.hasDerivAt_arc_apply j i s).hasDerivWithinAt (s := Icc a b)
  have hc : HasDerivWithinAt (fun s => T.arc j s i) 0 (Icc a b) s :=
    (hasDerivWithinAt_const s (Icc a b) (T.arc j a i)).congr (fun x hx => h x hx) (h s hs)
  exact (uniqueDiffOn_Icc hab s hs).eq_deriv _ hd hc

/-- A tangle without circles and without arcs has an empty oriented image. -/
theorem orientedImage_eq_empty (T : Tangle X) (hc : X.circles = 0) (ha : X.arcs = 0) :
    T.orientedImage = ∅ := by
  refine subset_empty_iff.1 fun q hq => ?_
  rcases hq with hq | hq
  · obtain ⟨i, -⟩ := mem_iUnion.1 hq
    exact absurd i.isLt (by omega)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hq
    exact absurd j.isLt (by omega)

/-- A tangle with an empty oriented image has no circles and no arcs. -/
theorem eq_zero_of_orientedImage_eq_empty (T : Tangle X) (h : T.orientedImage = ∅) :
    X.circles = 0 ∧ X.arcs = 0 := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    have hm : unitTangent (fun t => T.circ ⟨0, Nat.pos_of_ne_zero hc⟩ (Circle.exp t)) 0 ∈
        T.orientedImage := Or.inl (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hc⟩, ⟨0, rfl⟩⟩)
    rw [h] at hm
    exact hm
  · by_contra ha
    have hm : unitTangent (T.arc ⟨0, Nat.pos_of_ne_zero ha⟩) 0 ∈ T.orientedImage :=
      Or.inr (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero ha⟩,
        mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩)
    rw [h] at hm
    exact hm

/-- The unit tangent vector of a curve whose velocity is the vertical vector `(0, 0, v)`: it
points upwards for `v > 0` and downwards for `v < 0`. -/
theorem unitTangent_of_hasDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 3)} {v t : ℝ}
    (h : HasDerivAt f !₂[0, 0, v] t) : unitTangent f t = (f t, !₂[0, 0, v / |v|]) := by
  have hn : ‖(!₂[0, 0, v] : EuclideanSpace ℝ (Fin 3))‖ = |v| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  rw [unitTangent, h.deriv, hn]
  congr 1
  ext i
  fin_cases i <;> simp [inv_mul_eq_div]

/-- The oriented image of a vertical strand of height `h` above the point `(x, 0, a)` that is
run through upwards: the points of the segment, each with the unit vector that points
upwards. -/
theorem image_unitTangent_strand_up (x a : ℝ) {h : ℝ} (hh : 0 < h) :
    unitTangent (fun t => (!₂[x, 0, a + h * t] : EuclideanSpace ℝ (Fin 3))) '' Icc 0 1 =
      (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))) '' Icc a (a + h) := by
  have key : ∀ t, unitTangent (fun t => (!₂[x, 0, a + h * t] : EuclideanSpace ℝ (Fin 3))) t =
      (!₂[x, 0, a + h * t], !₂[0, 0, 1]) := by
    intro t
    have hz : HasDerivAt (fun t : ℝ => a + h * t) h t := by
      simpa using ((hasDerivAt_id' t).const_mul h).const_add a
    rw [unitTangent_of_hasDerivAt (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const t x)
      (hasDerivAt_const t (0 : ℝ)) hz), abs_of_pos hh, div_self hh.ne']
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [key]
    exact ⟨a + h * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z - a) / h, ⟨div_nonneg (by linarith [hz.1]) hh.le,
      (div_le_one hh).2 (by linarith [hz.2])⟩, ?_⟩
    rw [key, mul_div_cancel₀ _ hh.ne', add_sub_cancel]

/-- The oriented image of a vertical strand of height `h` above the point `(x, 0, a)` that is
run through downwards: the points of the segment, each with the unit vector that points
downwards. -/
theorem image_unitTangent_strand_down (x a : ℝ) {h : ℝ} (hh : 0 < h) :
    unitTangent (fun t => (!₂[x, 0, a + h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) '' Icc 0 1 =
      (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)),
        (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)))) '' Icc a (a + h) := by
  have key : ∀ t,
      unitTangent (fun t => (!₂[x, 0, a + h * (1 - t)] : EuclideanSpace ℝ (Fin 3))) t =
        (!₂[x, 0, a + h * (1 - t)], !₂[0, 0, -1]) := by
    intro t
    have hz : HasDerivAt (fun t : ℝ => a + h * (1 - t)) (-h) t := by
      simpa using (((hasDerivAt_id' t).const_sub 1).const_mul h).const_add a
    rw [unitTangent_of_hasDerivAt (EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const t x)
      (hasDerivAt_const t (0 : ℝ)) hz), abs_neg, abs_of_pos hh, neg_div, div_self hh.ne']
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [key]
    exact ⟨a + h * (1 - t), ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨1 - (z - a) / h, ⟨sub_nonneg.2 ((div_le_one hh).2 (by linarith [hz.2])),
      sub_le_self _ (div_nonneg (by linarith [hz.1]) hh.le)⟩, ?_⟩
    rw [key, sub_sub_cancel, mul_div_cancel₀ _ hh.ne', add_sub_cancel]

/-- Raising an oriented vertical segment by `c`. -/
theorem image_add_image_segment (x : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ) :
    (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (q.1 + !₂[0, 0, c], q.2)) ''
        ((fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)), w)) '' Icc a b) =
      (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)), w)) '' Icc (a + c) (b + c) := by
  have hv : ∀ z : ℝ, (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 0, c] = !₂[x, 0, z + c] := by
    intro z
    ext i
    fin_cases i <;> simp
  rw [← image_add_const_Icc, image_image, image_image]
  exact image_congr fun z _ => by rw [hv]

/-- Two oriented vertical segments, one on top of the other, make one segment. -/
theorem image_segment_union (x : ℝ) (w : EuclideanSpace ℝ (Fin 3)) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)), w)) '' Icc a b ∪
        (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)), w)) '' Icc b c =
      (fun z => ((!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)), w)) '' Icc a c := by
  rw [← image_union, Icc_union_Icc_eq_Icc hab hbc]

/-- Raising a curve does not change its unit tangent vectors. -/
theorem unitTangent_add_const (f : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    unitTangent (fun t => f t + v) t = ((unitTangent f t).1 + v, (unitTangent f t).2) := by
  rw [unitTangent, unitTangent, deriv_add_const]

/-- The first components of the points of the oriented image of a tangle: the points of its
circles, which lie inside the box, and the points of its arcs. -/
theorem exists_of_mem_orientedImage (T : Tangle X) {q : EuclideanSpace ℝ (Fin 3) ×
    EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.orientedImage) :
    q.1 ∈ tangleBoxInterior T.width T.height ∨ ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, q.1 = T.arc j s := by
  rcases hq with hq | hq
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    exact Or.inl (T.circ_mem i _)
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hq
    exact Or.inr ⟨j, s, hs, rfl⟩

/-- A point of an arc lies inside the box or is a top or a bottom end point of the tangle. -/
theorem arc_mem_or (T : Tangle X) (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arc j s ∈ tangleBoxInterior T.width T.height ∨
      (∃ k, T.arc j s = !₂[T.topX k, 0, T.height]) ∨ ∃ k, T.arc j s = !₂[T.bottomX k, 0, 0] := by
  have key : ∀ b : Bool, (∃ k, T.arc j (if b then 1 else 0) = !₂[T.topX k, 0, T.height]) ∨
      ∃ k, T.arc j (if b then 1 else 0) = !₂[T.bottomX k, 0, 0] := by
    intro b
    rw [T.arc_end j b]
    rcases X.ends (j, b) with k | k
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · subst h0
    exact Or.inr (key false)
  · rcases eq_or_lt_of_le hs.2 with h1 | h1
    · subst h1
      exact Or.inr (key true)
    · exact Or.inl (T.arc_mem j s ⟨h0, h1⟩)

/-- The points of the oriented image of a tangle lie at most at the height of its box. -/
theorem apply_two_le_height_of_mem_orientedImage (T : Tangle X)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.orientedImage) :
    q.1 2 ≤ T.height := by
  rcases T.exists_of_mem_orientedImage hq with h | ⟨j, s, hs, e⟩
  · exact h.2.2.2.le
  · rcases T.arc_mem_or j hs with h | ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [e]
      exact h.2.2.2.le
    · rw [e, hk]
      exact le_rfl
    · rw [e, hk]
      exact T.height_pos.le

/-- A point of the oriented image of a tangle at the height of its box is a top end point. -/
theorem exists_topX_of_mem_orientedImage (T : Tangle X)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ T.orientedImage)
    (hz : q.1 2 = T.height) : ∃ k, q.1 0 = T.topX k := by
  rcases T.exists_of_mem_orientedImage hq with h | ⟨j, s, hs, e⟩
  · exact absurd hz h.2.2.2.ne
  · rcases T.arc_mem_or j hs with h | ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [e] at hz
      exact absurd hz h.2.2.2.ne
    · exact ⟨k, by rw [e, hk]; rfl⟩
    · rw [e, hk] at hz
      exact absurd hz T.height_pos.ne

/-- Every top end point of a tangle is a point of its oriented image. -/
theorem exists_mem_orientedImage_top (T : Tangle X) (k : Fin X.top) :
    ∃ q ∈ T.orientedImage, q.1 = !₂[T.topX k, 0, T.height] := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ p, X.ends p = .inl k := ⟨X.ends.symm (.inl k), by simp⟩
  refine ⟨unitTangent (T.arc j) (if b then 1 else 0), Or.inr (mem_iUnion.2 ⟨j, ?_⟩),
    (T.arc_end_eq_top_iff j b k).2 hjb⟩
  refine mem_image_of_mem _ ?_
  cases b
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The tangle `T` in a wider box. -/
def widen (T : Tangle X) (w : ℝ) (hw : T.width ≤ w) : Tangle X :=
  { T with
    width := w
    width_pos := T.width_pos.trans_le hw
    topX_mem := fun k => ⟨(T.topX_mem k).1, (T.topX_mem k).2.trans_le hw⟩
    bottomX_mem := fun k => ⟨(T.bottomX_mem k).1, (T.bottomX_mem k).2.trans_le hw⟩
    circ_mem := fun i z =>
      ⟨⟨(T.circ_mem i z).1.1, (T.circ_mem i z).1.2.trans_le hw⟩, (T.circ_mem i z).2⟩
    arc_mem := fun j s hs =>
      ⟨⟨(T.arc_mem j s hs).1.1, (T.arc_mem j s hs).1.2.trans_le hw⟩, (T.arc_mem j s hs).2⟩ }

/-- The width of the wider box. -/
theorem widen_width (T : Tangle X) (w : ℝ) (hw : T.width ≤ w) : (T.widen w hw).width = w :=
  rfl

/-- Widening the box does not change its height. -/
theorem widen_height (T : Tangle X) (w : ℝ) (hw : T.width ≤ w) :
    (T.widen w hw).height = T.height :=
  rfl

/-- Widening the box does not change the oriented image of the tangle. -/
theorem orientedImage_widen (T : Tangle X) (w : ℝ) (hw : T.width ≤ w) :
    (T.widen w hw).orientedImage = T.orientedImage :=
  rfl

end Tangle
