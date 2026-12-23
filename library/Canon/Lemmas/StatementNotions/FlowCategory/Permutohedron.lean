/-
Products of permutohedra in the boundary of a permutohedron.
-/
import Canon.Burnside.Cube
import Canon.StatementNotions.Permutohedron
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Products of permutohedra in the boundary of a permutohedron

Let `S` and `T` be disjoint sets of coordinates. A point of the permutohedron on `S`, raised by
`|T|` in the coordinates in `S`, and a point of the permutohedron on `T` make up a point of the
permutohedron on `S ∪ T`. This file proves it, with the properties that such pairs have as the
morphisms of a category.

## Main definitions

* `StatementNotions.glue S T x y`: the point made up of `x` and `y`.
* `StatementNotions.dropped v w`: the coordinates in which the vertex `v` of the cube is `1` and
  the vertex `w` is `0`.

## Main results

* `StatementNotions.glue_mem_permutohedron`: the point made up of two points of permutohedra is a
  point of a permutohedron.
* `StatementNotions.glue_glue`: the two ways to make up a point of three points agree.
-/

open Finset

namespace StatementNotions

section Glue

variable {ι : Type*} [DecidableEq ι] {R S T : Finset ι} {x y z : ι → ℝ}

/-- The point made up of a point `x` on the coordinates in `S` and a point `y` on the coordinates
in `T`: the coordinates in `S` are those of `x`, raised by the number of elements of `T`, and all
others are those of `y`. -/
def glue (S T : Finset ι) (x y : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then x i + T.card else y i

/-- The point made up of a point of the permutohedron on `S` and a point of the permutohedron on
a set `T` disjoint from `S` lies in the permutohedron on their union. -/
theorem glue_mem_permutohedron (h : Disjoint S T) (hx : x ∈ permutohedron S)
    (hy : y ∈ permutohedron T) : glue S T x y ∈ permutohedron (S ∪ T) := by
  have hT : ∀ i ∈ T, i ∉ S := fun i hi hi' => Finset.disjoint_left.mp h hi' hi
  refine ⟨fun i hi => ?_, ?_, fun U hU => ?_⟩
  · rw [mem_union, not_or] at hi
    exact (if_neg hi.1).trans (hy.1 i hi.2)
  · unfold glue
    rw [sum_union h, sum_congr rfl fun i hi => if_pos hi,
      sum_congr rfl fun i hi => if_neg (hT i hi), sum_add_distrib, hx.2.1, hy.2.1,
      card_union_of_disjoint h, sum_const, nsmul_eq_mul]
    push_cast
    ring
  · have hU' : U = U ∩ S ∪ U ∩ T := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hU]
    have hd : Disjoint (U ∩ S) (U ∩ T) := h.mono inter_subset_right inter_subset_right
    have h₁ := hx.2.2 (U ∩ S) inter_subset_right
    have h₂ := hy.2.2 (U ∩ T) inter_subset_right
    have h₃ : ((U ∩ T).card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    have h₄ : (0 : ℝ) ≤ (U ∩ S).card := Nat.cast_nonneg _
    unfold glue
    rw [hU', sum_union hd, sum_congr rfl fun i hi => if_pos (mem_inter.mp hi).2,
      sum_congr rfl fun i hi => if_neg (hT i (mem_inter.mp hi).2), sum_add_distrib,
      card_union_of_disjoint hd, sum_const, nsmul_eq_mul]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h₃ h₄]

/-- The two ways to make up a point of three points agree. -/
theorem glue_glue (h : Disjoint S T) :
    glue (R ∪ S) T (glue R S x y) z = glue R (S ∪ T) x (glue S T y z) := by
  funext i
  unfold glue
  by_cases hR : i ∈ R
  · rw [if_pos (mem_union_left _ hR), if_pos hR, if_pos hR, card_union_of_disjoint h]
    push_cast
    ring
  · by_cases hS : i ∈ S
    · rw [if_pos (mem_union_right _ hS), if_neg hR, if_neg hR, if_pos hS]
    · rw [if_neg (by rw [mem_union]; exact not_or.mpr ⟨hR, hS⟩), if_neg hR, if_neg hS]

/-- The point made up of two points depends continuously on them. -/
theorem continuous_glue : Continuous fun p : (ι → ℝ) × (ι → ℝ) => glue S T p.1 p.2 := by
  refine continuous_pi fun i => ?_
  unfold glue
  split_ifs
  · exact ((continuous_apply i).comp continuous_fst).add continuous_const
  · exact (continuous_apply i).comp continuous_snd

/-- A point made up with the point of the permutohedron on the empty set, the origin, is the
point itself. -/
theorem glue_empty_right (hx : x ∈ permutohedron S) : glue S ∅ x 0 = x := by
  funext i
  unfold glue
  by_cases hi : i ∈ S
  · rw [if_pos hi, card_empty, Nat.cast_zero, add_zero]
  · rw [if_neg hi, hx.1 i hi, Pi.zero_apply]

/-- A point made up of any point on no coordinates and a point `y` is `y`. -/
theorem glue_empty_left : glue ∅ T x y = y :=
  funext fun i => if_neg (notMem_empty i)

end Glue

/-- The origin is a point of the permutohedron on the empty set. -/
theorem zero_mem_permutohedron_empty {ι : Type*} :
    (0 : ι → ℝ) ∈ permutohedron (∅ : Finset ι) := by
  refine ⟨fun _ _ => rfl, ?_, fun T hT => ?_⟩
  · simp
  · rw [subset_empty.mp hT]
    simp

section Dropped

variable {n : ℕ} {u v w : Burnside.Cube n}

/-- The coordinates in which the vertex `v` of the cube is `1` and the vertex `w` is `0`. -/
def dropped (v w : Burnside.Cube n) : Finset (Fin n) :=
  {i | w.vertex i < v.vertex i}

/-- No coordinate drops from `v` to itself. -/
theorem dropped_self (v : Burnside.Cube n) : dropped v v = ∅ :=
  filter_eq_empty_iff.mpr fun _ _ => lt_irrefl _

/-- No coordinate drops twice. -/
theorem disjoint_dropped (u v w : Burnside.Cube n) : Disjoint (dropped u v) (dropped v w) := by
  refine Finset.disjoint_left.mpr fun i => ?_
  simp only [dropped, mem_filter, mem_univ, true_and]
  generalize u.vertex i = a
  generalize v.vertex i = b
  generalize w.vertex i = c
  revert a b c
  decide

open CategoryTheory in
/-- The coordinates that drop from `u` to `w` drop either from `u` to `v` or from `v` to `w`. -/
theorem dropped_union_dropped (f : u ⟶ v) (g : v ⟶ w) :
    dropped u v ∪ dropped v w = dropped u w := by
  ext i
  have h₁ := f.down.down i
  have h₂ := g.down.down i
  simp only [dropped, mem_filter, mem_univ, true_and, mem_union]
  generalize u.vertex i = a at h₁
  generalize v.vertex i = b at h₁ h₂
  generalize w.vertex i = c at h₂
  revert a b c
  decide

end Dropped

end StatementNotions
