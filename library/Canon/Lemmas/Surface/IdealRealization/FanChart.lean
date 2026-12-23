/-
The strip chart of the fan of corners around a cusp of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.Truncated
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.LocallyFinite

/-!
# The fan of corners around a cusp, as a strip

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles.  Around a missing
vertex of the glued space `Surface.IdealRealization side` the corners of the triangles follow
each other: the corner of the triangle `a i` at its vertex `k i` is entered through the side
`k i + 2` and left through the side `k i`, which is glued to the side `k (i + 1) + 2` of the
next triangle `a (i + 1)`.  Such a sequence of corners, indexed by a set `I` of integers, is a
*fan* (`Surface.IdealRealization.IsFan`).

The part of the corner at the vertex `k` where the barycentric coordinate at `k` is at least
`2 / 3` is parametrised by the rectangle `[0, 1] × (0, 1]`: the point
`Surface.IdealRealization.cornerPoint k θ r` has the coordinate `1 - r / 3` at the vertex `k`,
and divides the segment parallel to the opposite side in the ratio `θ`.  Laying the rectangles
of the corners of a fan side by side gives the map `Surface.IdealRealization.fanMap` from a
strip to the glued space.  This file proves that it is continuous, injective, and closed, and
identifies its image with the points of height at least `2 / 3` at the cusp, when the fan
consists of all the corners at that cusp.

## Main definitions

* `Surface.IdealRealization.cornerPoint k θ r`: the point of the corner at the vertex `k` with
  the coordinates `θ` across the corner and `r` towards the vertex.
* `Surface.IdealRealization.IsFan side a k I`: the corners `(a i, k i)`, `i ∈ I`, follow each
  other around a vertex, through different triangles, and nothing else is glued to their sides
  at the vertex.
* `Surface.IdealRealization.fanDomain I`: the union of the intervals `[i, i + 1]`, `i ∈ I`.
* `Surface.IdealRealization.fanMap side a k idx`: the map of the strip.

## Main statements

* `Surface.IdealRealization.IsFan.fanMap_eq`: the value of the map on the `i`-th rectangle.
* `Surface.IdealRealization.IsFan.mk_eq_fanMap_iff`: the points of the triangles over a point
  of the image.
* `Surface.IdealRealization.IsFan.continuousOn_fanMap`, `injOn_fanMap`, `isClosed_image_fanMap`:
  the map is continuous and injective on the strip over `fanDomain I`, and sends closed subsets
  of that strip to closed sets.
* `Surface.IdealRealization.cuspHeight_fanMap`,
  `Surface.IdealRealization.IsFan.exists_fanMap_eq`: the height at the cusp of the point with
  the coordinates `(t, r)` is `1 - r / 3`, and every point of height at least `2 / 3` is in the
  image.

This file contains lemmas only; its definitions are auxiliary notions for them.
-/

open Set Topology

namespace Surface

namespace IdealRealization

/-! ### Arithmetic in `Fin 3` -/

/-- In `Fin 3`, `k` and `k + 1` are different. -/
theorem fin3_ne_add_one (k : Fin 3) : k ≠ k + 1 := by fin_cases k <;> decide

/-- In `Fin 3`, `k` and `k + 2` are different. -/
theorem fin3_ne_add_two (k : Fin 3) : k ≠ k + 2 := by fin_cases k <;> decide

/-- In `Fin 3`, `k + 1` and `k + 2` are different. -/
theorem fin3_add_one_ne_add_two (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide

/-! ### The points of a corner -/

/-- The barycentric coordinates of the point of the corner at the vertex `k` with the
coordinates `θ` across the corner and `r` towards the vertex. -/
noncomputable def cornerFun (k : Fin 3) (θ r : ℝ) : Fin 3 → ℝ := fun j =>
  if j = k then 1 - r / 3 else if j = k + 1 then r / 3 * max 0 (min 1 θ)
    else r / 3 * (1 - max 0 (min 1 θ))

/-- The coordinate of a point of the corner at the vertex of the corner. -/
theorem cornerFun_self (k : Fin 3) (θ r : ℝ) : cornerFun k θ r k = 1 - r / 3 := if_pos rfl

/-- The coordinate of a point of the corner at the vertex after the vertex of the corner. -/
theorem cornerFun_add_one (k : Fin 3) (θ r : ℝ) :
    cornerFun k θ r (k + 1) = r / 3 * max 0 (min 1 θ) := by
  rw [cornerFun, if_neg (fin3_ne_add_one k).symm, if_pos rfl]

/-- The coordinate of a point of the corner at the vertex before the vertex of the corner. -/
theorem cornerFun_add_two (k : Fin 3) (θ r : ℝ) :
    cornerFun k θ r (k + 2) = r / 3 * (1 - max 0 (min 1 θ)) := by
  rw [cornerFun, if_neg (fin3_ne_add_two k).symm, if_neg (fin3_add_one_ne_add_two k).symm]

/-- A real number brought into `[0, 1]` lies in `[0, 1]`. -/
theorem clamp_mem (θ : ℝ) : 0 ≤ max 0 (min 1 θ) ∧ max 0 (min 1 θ) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A real number of `[0, 1]` is not changed when it is brought into `[0, 1]`. -/
theorem clamp_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : max 0 (min 1 θ) = θ := by
  rw [min_eq_right h1, max_eq_right h0]

/-- The coordinates of a point of a corner are the coordinates of a point of the ideal
triangle. -/
theorem cornerFun_mem (k : Fin 3) (θ : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    cornerFun k θ r ∈ idealTriangle := by
  obtain ⟨c0, c1⟩ := clamp_mem θ
  have e0 := cornerFun_self k θ r
  have e1 := cornerFun_add_one k θ r
  have e2 := cornerFun_add_two k θ r
  have hr : 0 < r / 3 := by positivity
  have hbound : ∀ j, 0 ≤ cornerFun k θ r j ∧ cornerFun k θ r j < 1 := by
    intro j
    rcases fin3_eq_or k j with rfl | rfl | rfl
    · rw [e0]
      constructor <;> linarith
    · rw [e1]
      constructor
      · positivity
      · nlinarith
    · rw [e2]
      constructor
      · exact mul_nonneg hr.le (by linarith)
      · nlinarith
  refine ⟨⟨fun j => (hbound j).1, ?_⟩, fun j => (hbound j).2.ne⟩
  rw [sum_cyclic _ k, e0, e1, e2]
  ring

/-- The point of the corner of the ideal triangle at the vertex `k` with the coordinates `θ`
across the corner and `r` towards the vertex: its barycentric coordinate at `k` is
`1 - r / 3`, at `k + 1` it is `θ r / 3`, and at `k + 2` it is `(1 - θ) r / 3`, where `θ` is
first brought into `[0, 1]`.  For `θ = 0` the point is on the side `k + 2`, for `θ = 1` on the
side `k`. -/
noncomputable def cornerPoint (k : Fin 3) (θ : ℝ) (r : Ioc (0 : ℝ) 1) : idealTriangle :=
  ⟨cornerFun k θ r, cornerFun_mem k θ r.2.1 r.2.2⟩

/-- The coordinate of a point of the corner at the vertex of the corner is `1 - r / 3`. -/
@[simp] theorem cornerPoint_self (k : Fin 3) (θ : ℝ) (r : Ioc (0 : ℝ) 1) :
    (cornerPoint k θ r : Fin 3 → ℝ) k = 1 - r / 3 :=
  cornerFun_self k θ r

/-- The coordinate of a point of the corner at the vertex after the vertex of the corner is
`θ r / 3`. -/
theorem cornerPoint_add_one (k : Fin 3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : Ioc (0 : ℝ) 1) :
    (cornerPoint k θ r : Fin 3 → ℝ) (k + 1) = r / 3 * θ := by
  change cornerFun k θ r (k + 1) = _
  rw [cornerFun_add_one, clamp_eq h0 h1]

/-- The coordinate of a point of the corner at the vertex before the vertex of the corner is
`(1 - θ) r / 3`. -/
theorem cornerPoint_add_two (k : Fin 3) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : Ioc (0 : ℝ) 1) :
    (cornerPoint k θ r : Fin 3 → ℝ) (k + 2) = r / 3 * (1 - θ) := by
  change cornerFun k θ r (k + 2) = _
  rw [cornerFun_add_two, clamp_eq h0 h1]

/-- The point of a corner depends continuously on its two coordinates. -/
theorem continuous_cornerPoint (k : Fin 3) :
    Continuous fun q : ℝ × Ioc (0 : ℝ) 1 => cornerPoint k q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have hr : Continuous fun q : ℝ × Ioc (0 : ℝ) 1 => ((q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hθ : Continuous fun q : ℝ × Ioc (0 : ℝ) 1 => max 0 (min 1 q.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  unfold cornerFun
  split_ifs
  · exact continuous_const.sub (hr.div_const 3)
  · exact (hr.div_const 3).mul hθ
  · exact (hr.div_const 3).mul (continuous_const.sub hθ)

/-- A point of the ideal triangle whose coordinate at the vertex `k` is at least `2 / 3` is a
point of the corner at `k`, with explicit coordinates. -/
theorem exists_cornerPoint_eq (k : Fin 3) {x : idealTriangle}
    (hx : 2 / 3 ≤ (x : Fin 3 → ℝ) k) :
    ∃ (θ : ℝ) (r : Ioc (0 : ℝ) 1), 0 ≤ θ ∧ θ ≤ 1 ∧ cornerPoint k θ r = x ∧
      θ = (x : Fin 3 → ℝ) (k + 1) / (1 - (x : Fin 3 → ℝ) k) ∧
      (r : ℝ) = 3 * (1 - (x : Fin 3 → ℝ) k) := by
  have hsum := idealTriangle_sum x.2 k
  have h1 := idealTriangle_lt_one x.2 k
  have hn1 := idealTriangle_nonneg x.2 (k + 1)
  have hn2 := idealTriangle_nonneg x.2 (k + 2)
  have hpos : 0 < 1 - (x : Fin 3 → ℝ) k := by linarith
  have hθ0 : 0 ≤ (x : Fin 3 → ℝ) (k + 1) / (1 - (x : Fin 3 → ℝ) k) := div_nonneg hn1 hpos.le
  have hθ1 : (x : Fin 3 → ℝ) (k + 1) / (1 - (x : Fin 3 → ℝ) k) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  refine ⟨_, ⟨3 * (1 - (x : Fin 3 → ℝ) k), by linarith, by linarith⟩, hθ0, hθ1, ?_, rfl, rfl⟩
  apply Subtype.ext
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [cornerPoint_self]
    ring
  · rw [cornerPoint_add_one k hθ0 hθ1]
    field_simp
  · rw [cornerPoint_add_two k hθ0 hθ1]
    field_simp
    linarith

/-- Two points of a corner with coordinates across the corner in `[0, 1]` are equal only when
their coordinates are equal. -/
theorem cornerPoint_injective (k : Fin 3) {θ θ' : ℝ} {r r' : Ioc (0 : ℝ) 1} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (h0' : 0 ≤ θ') (h1' : θ' ≤ 1) (h : cornerPoint k θ r = cornerPoint k θ' r') :
    θ = θ' ∧ r = r' := by
  have e0 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) k) h
  have e1 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) (k + 1)) h
  simp only [cornerPoint_self] at e0
  simp only [cornerPoint_add_one k h0 h1, cornerPoint_add_one k h0' h1'] at e1
  have hr : (r : ℝ) = r' := by linarith
  have hr0 : (0 : ℝ) < r := r.2.1
  refine ⟨?_, Subtype.ext hr⟩
  rw [hr] at e1
  have hr' : (r' : ℝ) / 3 ≠ 0 := by
    rw [← hr]
    positivity
  exact mul_left_cancel₀ hr' e1

/-! ### Fans of corners -/

variable {F E : Type*} {side : F → Fin 3 → E}

/-- When the side `k` of the triangle `f` is glued to the side `l + 2` of the triangle `g`, the
last point of a level of the corner of `f` at `k` is the first point of the same level of the
corner of `g` at `l`. -/
theorem mk_cornerPoint_one {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l + 2))
    (hs : side f k = side g (l + 2)) (r : Ioc (0 : ℝ) 1) :
    mk side f (cornerPoint k 1 r) = mk side g (cornerPoint l 0 r) := by
  refine mk_eq_mk_of_glued ⟨k, l + 2, hne, hs, ?_, ?_, ?_, ?_⟩
  · change (cornerPoint k 1 r : Fin 3 → ℝ) (k + 2) = 0
    rw [cornerPoint_add_two k zero_le_one le_rfl]
    ring
  · change (cornerPoint l 0 r : Fin 3 → ℝ) (l + 2 + 2) = 0
    rw [fin3_add_two_add_two, cornerPoint_add_one l le_rfl zero_le_one]
    ring
  · change (cornerPoint l 0 r : Fin 3 → ℝ) (l + 2) = (cornerPoint k 1 r : Fin 3 → ℝ) (k + 1)
    rw [cornerPoint_add_two l le_rfl zero_le_one, cornerPoint_add_one k zero_le_one le_rfl]
    ring
  · change (cornerPoint l 0 r : Fin 3 → ℝ) (l + 2 + 1) = (cornerPoint k 1 r : Fin 3 → ℝ) k
    rw [fin3_add_two_add_one, cornerPoint_self, cornerPoint_self]

/-- The corners of the triangles `a i` at their vertices `k i`, for `i` in the set `I` of
integers, form a *fan*: the side `k i` of `a i` has the label of the side `k (i + 1) + 2` of
`a (i + 1)` when `i` and `i + 1` are in `I`; the triangles `a i`, `i ∈ I`, are pairwise
different; and no other side has the label of the side `k i` of the last triangle, or of the
side `k i + 2` of the first triangle. -/
structure IsFan (side : F → Fin 3 → E) (a : ℤ → F) (k : ℤ → Fin 3) (I : Set ℤ) : Prop where
  /-- Consecutive corners are glued along the sides at the vertex. -/
  side_eq : ∀ i, i ∈ I → i + 1 ∈ I → side (a i) (k i) = side (a (i + 1)) (k (i + 1) + 2)
  /-- The triangles of the fan are pairwise different. -/
  injective : ∀ i j, i ∈ I → j ∈ I → a i = a j → i = j
  /-- The far side of the last corner is not glued. -/
  last : ∀ i, i ∈ I → i + 1 ∉ I → ∀ g l, side g l = side (a i) (k i) → (g, l) = (a i, k i)
  /-- The near side of the first corner is not glued. -/
  first : ∀ i, i ∈ I → i - 1 ∉ I → ∀ g l, side g l = side (a i) (k i + 2) →
    (g, l) = (a i, k i + 2)

/-- The union of the intervals `[i, i + 1]` for `i` in a set `I` of integers. -/
def fanDomain (I : Set ℤ) : Set ℝ := ⋃ i ∈ I, Icc (i : ℝ) (i + 1)

/-- A real number is in `fanDomain I` when it lies between `i` and `i + 1` for some `i ∈ I`. -/
theorem mem_fanDomain {I : Set ℤ} {t : ℝ} :
    t ∈ fanDomain I ↔ ∃ i ∈ I, (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
  simp only [fanDomain, mem_iUnion, mem_Icc, exists_prop]

/-- The map of the strip given by a sequence of corners and a choice `idx t` of the corner over
the abscissa `t`: the point `(t, r)` goes to the point of the corner `(a i, k i)`, `i = idx t`,
with the coordinates `t - i` across the corner and `r` towards the vertex. -/
noncomputable def fanMap (side : F → Fin 3 → E) (a : ℤ → F) (k : ℤ → Fin 3) (idx : ℝ → ℤ)
    (q : ℝ × Ioc (0 : ℝ) 1) : IdealRealization side :=
  mk side (a (idx q.1)) (cornerPoint (k (idx q.1)) (q.1 - idx q.1) q.2)

namespace IsFan

variable {a : ℤ → F} {k : ℤ → Fin 3} {I : Set ℤ} {idx : ℝ → ℤ}

/-- **What is glued to a point of a corner of a fan.**  A point of another triangle glued to a
point of the corner `(a i, k i)` is the first point of the same level of the next corner, or the
last point of the same level of the previous corner. -/
theorem of_sideGlued (hs : SideLeTwo side) (h : IsFan side a k I) {i : ℤ} (hi : i ∈ I) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (r : Ioc (0 : ℝ) 1) {g : F} {y : idealTriangle}
    (hg : SideGlued side ⟨a i, cornerPoint (k i) θ r⟩ ⟨g, y⟩) :
    (i + 1 ∈ I ∧ g = a (i + 1) ∧ θ = 1 ∧ y = cornerPoint (k (i + 1)) 0 r) ∨
      (i - 1 ∈ I ∧ g = a (i - 1) ∧ θ = 0 ∧ y = cornerPoint (k (i - 1)) 1 r) := by
  obtain ⟨k', l', hne, hs', hx0, hy0, e1, e2⟩ := hg
  simp only at hne hs' hx0 hy0 e1 e2
  have hr0 : (0 : ℝ) < r := r.2.1
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  rcases fin3_eq_or (k i) k' with rfl | rfl | rfl
  · -- the far side of the corner
    rw [cornerPoint_add_two _ h0 h1] at hx0
    have hθ : θ = 1 := by
      rcases mul_eq_zero.1 hx0 with h' | h'
      · linarith
      · linarith
    subst hθ
    by_cases hi1 : i + 1 ∈ I
    · have hglue := h.side_eq i hi hi1
      rcases hs (g, l') (a i, k i) (a (i + 1), k (i + 1) + 2) hs'.symm hglue with e | e | e
      · exact absurd e.symm hne
      · have := h.injective i (i + 1) hi hi1 (congrArg Prod.fst e)
        omega
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine Or.inl ⟨hi1, rfl, rfl, ?_⟩
        apply Subtype.ext
        refine fin3_ext_cyclic (k (i + 1)) ?_ ?_ ?_
        · rw [fin3_add_two_add_one] at e2
          rw [e2, cornerPoint_self, cornerPoint_self]
        · rw [fin3_add_two_add_two] at hy0
          rw [hy0, cornerPoint_add_one _ le_rfl zero_le_one]
          ring
        · rw [e1, cornerPoint_add_one _ zero_le_one le_rfl,
            cornerPoint_add_two _ le_rfl zero_le_one]
          ring
    · exact absurd (h.last i hi hi1 g l' hs'.symm).symm hne
  · -- the side opposite to the vertex
    rw [fin3_add_one_add_two, cornerPoint_self] at hx0
    linarith
  · -- the near side of the corner
    rw [fin3_add_two_add_two, cornerPoint_add_one _ h0 h1] at hx0
    have hθ : θ = 0 := by
      rcases mul_eq_zero.1 hx0 with h' | h'
      · linarith
      · exact h'
    subst hθ
    by_cases hi1 : i - 1 ∈ I
    · have hglue := h.side_eq (i - 1) hi1 (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at hglue
      rcases hs (g, l') (a i, k i + 2) (a (i - 1), k (i - 1)) hs'.symm hglue.symm with e | e | e
      · exact absurd e.symm hne
      · have := h.injective i (i - 1) hi hi1 (congrArg Prod.fst e)
        omega
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine Or.inr ⟨hi1, rfl, rfl, ?_⟩
        apply Subtype.ext
        refine fin3_ext_cyclic (k (i - 1)) ?_ ?_ ?_
        · rw [fin3_add_two_add_one] at e1
          rw [e1, cornerPoint_self, cornerPoint_self]
        · rw [e2, cornerPoint_add_two _ le_rfl zero_le_one,
            cornerPoint_add_one _ zero_le_one le_rfl]
          ring
        · rw [hy0, cornerPoint_add_two _ zero_le_one le_rfl]
          ring
    · exact absurd (h.first i hi hi1 g l' hs'.symm).symm hne

/-- Consecutive corners of a fan are glued: the last point of a level of a corner is the first
point of the same level of the next corner. -/
theorem mk_cornerPoint_one (h : IsFan side a k I) {i : ℤ} (hi : i ∈ I) (hi1 : i + 1 ∈ I)
    (r : Ioc (0 : ℝ) 1) :
    IdealRealization.mk side (a i) (cornerPoint (k i) 1 r) =
      IdealRealization.mk side (a (i + 1)) (cornerPoint (k (i + 1)) 0 r) :=
  IdealRealization.mk_cornerPoint_one
    (fun e => by
      have := h.injective i (i + 1) hi hi1 (congrArg Prod.fst e)
      omega)
    (h.side_eq i hi hi1) r

/-- **The map of the strip on the rectangle of a corner.**  Over an abscissa `t` of the interval
`[i, i + 1]`, with `i ∈ I`, the map of the strip is the parametrisation of the corner
`(a i, k i)`, whatever the choice `idx t` of a corner over `t`. -/
theorem fanMap_eq (h : IsFan side a k I)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1) {t : ℝ} {i : ℤ}
    (hi : i ∈ I) (h1 : (i : ℝ) ≤ t) (h2 : t ≤ i + 1) (r : Ioc (0 : ℝ) 1) :
    fanMap side a k idx (t, r) = IdealRealization.mk side (a i) (cornerPoint (k i) (t - i) r) := by
  obtain ⟨hj, hj1, hj2⟩ := hidx t (mem_fanDomain.2 ⟨i, hi, h1, h2⟩)
  unfold fanMap
  simp only
  rcases lt_trichotomy i (idx t) with hlt | heq | hgt
  · -- `idx t = i + 1` and `t = i + 1`
    have e : idx t = i + 1 := by
      have h3 : (idx t : ℝ) ≤ ((i + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have := Int.cast_le.1 h3
      omega
    have e1 : t - idx t = 0 := by
      rw [e] at hj1 ⊢
      push_cast at hj1 ⊢
      linarith
    have e2 : t - i = 1 := by
      rw [e] at hj1
      push_cast at hj1
      linarith
    rw [e1, e2, e]
    rw [e] at hj
    exact (h.mk_cornerPoint_one hi hj r).symm
  · rw [heq]
  · -- `idx t = i - 1` and `t = i`
    have e : i = idx t + 1 := by
      have h3 : (i : ℝ) ≤ ((idx t + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have := Int.cast_le.1 h3
      omega
    subst e
    have e1 : t - idx t = 1 := by
      push_cast at h1
      linarith
    have e2 : t - ((idx t + 1 : ℤ) : ℝ) = 0 := by
      push_cast at h1 ⊢
      linarith
    rw [e1, e2]
    exact h.mk_cornerPoint_one hj hi r

/-- **The points of the triangles over a point of the image of the strip.**  A point of the
triangle `f` gives the point of the glued space with the coordinates `(t, r)` exactly when `f`
is a triangle `a i` of the fan with `t` in `[i, i + 1]`, and the point is the point of the
corner with the coordinates `t - i` and `r`. -/
theorem mk_eq_fanMap_iff (hs : SideLeTwo side) (h : IsFan side a k I)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1) {t : ℝ}
    (ht : t ∈ fanDomain I) (r : Ioc (0 : ℝ) 1) (f : F) (x : idealTriangle) :
    IdealRealization.mk side f x = fanMap side a k idx (t, r) ↔
      ∃ i ∈ I, f = a i ∧ (i : ℝ) ≤ t ∧ t ≤ i + 1 ∧ x = cornerPoint (k i) (t - i) r := by
  constructor
  · intro e
    obtain ⟨hj, hj1, hj2⟩ := hidx t ht
    have e' : IdealRealization.mk side (a (idx t)) (cornerPoint (k (idx t)) (t - idx t) r) =
        IdealRealization.mk side f x := e.symm
    rcases (mk_eq_mk_iff hs).1 e' with ⟨rfl, rfl⟩ | hg
    · exact ⟨idx t, hj, rfl, hj1, hj2, rfl⟩
    · rcases h.of_sideGlued hs hj (by linarith) (by linarith) r hg with
        ⟨hi1, rfl, hθ, rfl⟩ | ⟨hi1, rfl, hθ, rfl⟩
      · refine ⟨idx t + 1, hi1, rfl, ?_, ?_, ?_⟩
        · push_cast
          linarith
        · push_cast
          linarith
        · push_cast
          rw [show t - (idx t + 1) = 0 by linarith]
      · refine ⟨idx t - 1, hi1, rfl, ?_, ?_, ?_⟩
        · push_cast
          linarith
        · push_cast
          linarith
        · push_cast
          rw [show t - (idx t - 1) = 1 by linarith]
  · rintro ⟨i, hi, rfl, h1, h2, rfl⟩
    exact (h.fanMap_eq hidx hi h1 h2 r).symm

/-- The map of the strip is continuous over `fanDomain I`. -/
theorem continuousOn_fanMap (h : IsFan side a k I)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1) :
    ContinuousOn (fanMap side a k idx) (fanDomain I ×ˢ univ) := by
  have hcover : fanDomain I ×ˢ (univ : Set (Ioc (0 : ℝ) 1)) =
      ⋃ i : I, Icc ((i : ℤ) : ℝ) ((i : ℤ) + 1) ×ˢ (univ : Set (Ioc (0 : ℝ) 1)) := by
    ext q
    simp only [mem_prod, mem_fanDomain, mem_univ, and_true, mem_iUnion, mem_Icc, Subtype.exists,
      exists_prop]
  rw [hcover]
  have hlf : LocallyFinite fun i : ℤ => Icc (i : ℝ) ((i : ℝ) + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
  have hlf' : LocallyFinite fun i : I =>
      Icc ((i : ℤ) : ℝ) ((i : ℤ) + 1) ×ˢ (univ : Set (Ioc (0 : ℝ) 1)) :=
    (hlf.comp_injective Subtype.val_injective).prod_right _
  refine hlf'.continuousOn_iUnion (fun i => isClosed_Icc.prod isClosed_univ) fun i => ?_
  have hc : Continuous fun q : ℝ × Ioc (0 : ℝ) 1 =>
      IdealRealization.mk side (a i) (cornerPoint (k i) (q.1 - (i : ℤ)) q.2) :=
    (IdealRealization.continuous_mk side (a i)).comp ((continuous_cornerPoint (k i)).comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  refine hc.continuousOn.congr fun q hq => ?_
  exact h.fanMap_eq hidx i.2 hq.1.1 hq.1.2 q.2

/-- The map of the strip is injective over `fanDomain I`. -/
theorem injOn_fanMap (hs : SideLeTwo side) (h : IsFan side a k I)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1) :
    InjOn (fanMap side a k idx) (fanDomain I ×ˢ univ) := by
  rintro ⟨t, r⟩ ⟨ht, -⟩ ⟨t', r'⟩ ⟨ht', -⟩ e
  obtain ⟨hj, hj1, hj2⟩ := hidx t ht
  have e' : IdealRealization.mk side (a (idx t)) (cornerPoint (k (idx t)) (t - idx t) r) =
      fanMap side a k idx (t', r') := e
  obtain ⟨i, hi, hai, h1, h2, hx⟩ := (h.mk_eq_fanMap_iff hs hidx ht' r' _ _).1 e'
  obtain rfl := h.injective _ _ hj hi hai
  obtain ⟨e1, e2⟩ := cornerPoint_injective _ (by linarith) (by linarith) (by linarith)
    (by linarith) hx
  have : t = t' := by linarith
  rw [this, e2]

/-- **The map of the strip is closed.**  The image of a closed subset of the strip over
`fanDomain I` is a closed subset of the glued space. -/
theorem isClosed_image_fanMap (hs : SideLeTwo side) (h : IsFan side a k I)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1)
    {A : Set (ℝ × Ioc (0 : ℝ) 1)} (hA : IsClosed A) (hAD : A ⊆ fanDomain I ×ˢ univ) :
    IsClosed (fanMap side a k idx '' A) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro f
  have hcompl : {x : idealTriangle | IdealRealization.mk side f x ∈ (fanMap side a k idx '' A)ᶜ} =
      {x : idealTriangle | IdealRealization.mk side f x ∈ fanMap side a k idx '' A}ᶜ := rfl
  rw [hcompl, isOpen_compl_iff]
  by_cases hf : ∃ i ∈ I, a i = f
  · obtain ⟨i, hi, rfl⟩ := hf
    -- the coordinates of a point of the triangle `a i`, read in the strip
    set ρ : idealTriangle → ℝ × Ioc (0 : ℝ) 1 := fun x =>
      (i + (x : Fin 3 → ℝ) (k i + 1) / (1 - (x : Fin 3 → ℝ) (k i)),
        ⟨min 1 (3 * (1 - (x : Fin 3 → ℝ) (k i))),
          lt_min one_pos (by have := idealTriangle_lt_one x.2 (k i); linarith),
          min_le_left _ _⟩) with hρ
    have hρc : Continuous ρ := by
      have hk : ∀ j : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) j := fun j =>
        (continuous_apply j).comp continuous_subtype_val
      have hden : Continuous fun x : idealTriangle => 1 - (x : Fin 3 → ℝ) (k i) :=
        continuous_const.sub (hk _)
      refine (continuous_const.add ((hk _).div hden fun x => ?_)).prodMk
        (Continuous.subtype_mk (continuous_const.min (continuous_const.mul hden)) _)
      have := idealTriangle_lt_one x.2 (k i)
      exact ne_of_gt (by linarith)
    have hset : {x : idealTriangle | IdealRealization.mk side (a i) x ∈ fanMap side a k idx '' A} =
        {x : idealTriangle | 2 / 3 ≤ (x : Fin 3 → ℝ) (k i)} ∩ ρ ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨⟨t, r⟩, hq, e⟩
        obtain ⟨j, hj, hai, h1, h2, rfl⟩ :=
          (h.mk_eq_fanMap_iff hs hidx (hAD hq).1 r _ _).1 e.symm
        obtain rfl := h.injective _ _ hi hj hai
        have hr0 : (0 : ℝ) < r := r.2.1
        have hr1 : (r : ℝ) ≤ 1 := r.2.2
        refine ⟨?_, ?_⟩
        · change 2 / 3 ≤ (cornerPoint (k i) (t - i) r : Fin 3 → ℝ) (k i)
          rw [cornerPoint_self]
          linarith
        · have e1 : ρ (cornerPoint (k i) (t - i) r) = (t, r) := by
            rw [hρ]
            simp only
            refine Prod.ext ?_ (Subtype.ext ?_)
            · change (i : ℝ) + (cornerPoint (k i) (t - i) r : Fin 3 → ℝ) (k i + 1) /
                (1 - (cornerPoint (k i) (t - i) r : Fin 3 → ℝ) (k i)) = t
              have hr' : (r : ℝ) ≠ 0 := hr0.ne'
              rw [cornerPoint_self, cornerPoint_add_one _ (by linarith) (by linarith),
                show 1 - (1 - (r : ℝ) / 3) = r / 3 by ring]
              field_simp
              ring
            · change min 1 (3 * (1 - (cornerPoint (k i) (t - i) r : Fin 3 → ℝ) (k i))) = r
              rw [cornerPoint_self, show 3 * (1 - (1 - (r : ℝ) / 3)) = r by ring,
                min_eq_right hr1]
          change ρ (cornerPoint (k i) (t - i) r) ∈ A
          rw [e1]
          exact hq
      · rintro ⟨hx, hxA⟩
        obtain ⟨θ, r, hθ0, hθ1, hpt, hθ, hr⟩ := exists_cornerPoint_eq (k i) hx
        have e1 : ρ x = (i + θ, r) := by
          rw [hρ]
          simp only
          refine Prod.ext ?_ (Subtype.ext ?_)
          · change (i : ℝ) + _ = i + θ
            rw [hθ]
          · change min 1 (3 * (1 - (x : Fin 3 → ℝ) (k i))) = r
            rw [← hr]
            exact min_eq_right r.2.2
        refine ⟨(i + θ, r), by rw [← e1]; exact hxA, ?_⟩
        rw [h.fanMap_eq hidx hi (by linarith) (by linarith), add_sub_cancel_left, hpt]
    rw [hset]
    exact (isClosed_le continuous_const ((continuous_apply _).comp continuous_subtype_val)).inter
      (hA.preimage hρc)
  · have hempty :
        {x : idealTriangle | IdealRealization.mk side f x ∈ fanMap side a k idx '' A} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨t, r⟩, hq, e⟩
      obtain ⟨j, hj, hai, -⟩ := (h.mk_eq_fanMap_iff hs hidx (hAD hq).1 r _ _).1 e.symm
      exact hf ⟨j, hj, hai.symm⟩
    rw [hempty]
    exact isClosed_empty

end IsFan

/-! ### The fan of all corners at a cusp -/

variable {C : Type*} {vert : F → Fin 3 → C}

/-- The height at the cusp of the point of the strip with the coordinates `(t, r)` is
`1 - r / 3`, when the vertices of the corners of the fan are named by that cusp. -/
theorem cuspHeight_fanMap {a : ℤ → F} {k : ℤ → Fin 3} {I : Set ℤ} {idx : ℝ → ℤ}
    (hV : IsVertexLabelling side vert) {v : C}
    (hv : ∀ i ∈ I, vert (a i) (k i) = v)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1) {t : ℝ}
    (ht : t ∈ fanDomain I) (r : Ioc (0 : ℝ) 1) :
    hV.cuspHeight v (fanMap side a k idx (t, r)) = 1 - r / 3 := by
  obtain ⟨hj, -, -⟩ := hidx t ht
  unfold fanMap
  rw [hV.cuspHeight_mk_of_eq (hv _ hj), cornerPoint_self]

namespace IsFan

variable {a : ℤ → F} {k : ℤ → Fin 3} {I : Set ℤ} {idx : ℝ → ℤ}

/-- **Every point high at the cusp is in the image of the strip**, when the fan consists of all
the corners at the cusp: a point of height at least `2 / 3` at the cusp `v` has coordinates
`(t, r)` with `t` in `fanDomain I`. -/
theorem exists_fanMap_eq (h : IsFan side a k I) (hV : IsVertexLabelling side vert) {v : C}
    (hall : ∀ f j, vert f j = v → ∃ i ∈ I, f = a i ∧ j = k i)
    (hidx : ∀ t ∈ fanDomain I, idx t ∈ I ∧ (idx t : ℝ) ≤ t ∧ t ≤ idx t + 1)
    {z : IdealRealization side} (hz : 2 / 3 ≤ hV.cuspHeight v z) :
    ∃ (t : ℝ) (r : Ioc (0 : ℝ) 1), t ∈ fanDomain I ∧ fanMap side a k idx (t, r) = z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  by_cases hf : ∃ j, vert f j = v
  · obtain ⟨j, hj⟩ := hf
    rw [hV.cuspHeight_mk_of_eq hj] at hz
    obtain ⟨i, hi, rfl, rfl⟩ := hall f j hj
    obtain ⟨θ, r, hθ0, hθ1, hpt, -, -⟩ := exists_cornerPoint_eq (k i) hz
    refine ⟨i + θ, r, mem_fanDomain.2 ⟨i, hi, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [h.fanMap_eq hidx hi (by linarith) (by linarith), add_sub_cancel_left, hpt]
  · push Not at hf
    rw [hV.cuspHeight_mk_of_ne hf] at hz
    norm_num at hz

end IsFan

end IdealRealization

end Surface
