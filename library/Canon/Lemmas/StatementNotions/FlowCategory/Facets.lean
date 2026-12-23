/-
The facets of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Permutohedron

/-!
# The facets of a permutohedron

A facet of the permutohedron on `S` belongs to a subset `T` of `S`: on it the coordinates in `T`
have the least sum that they can have. It is the product of the permutohedra on `S \ T` and on
`T`. Facets of subsets with the same number of elements are disjoint.

## Main results

* `StatementNotions.mem_permutohedron_union_iff`: the points of the facet of `T` are those that are
  made up of a point on the other coordinates and a point on `T`.
* `StatementNotions.glue_inj`: these two points are unique.
* `StatementNotions.card_sdiff_mul_card_sdiff_le`: two subsets of which none contains the other have
  no common point of their facets, with an estimate.
* `StatementNotions.eq_of_mem_facets`: facets of different sets with the same number of elements are
  disjoint.
-/

open Finset

namespace StatementNotions

variable {ι : Type*} [DecidableEq ι] {S T U V : Finset ι} {x y x' y' : ι → ℝ}

/-- The coordinates in `T` of a point made up of a point on `S` and a point of the permutohedron on
`T` have the least possible sum. -/
theorem sum_glue (h : Disjoint S T) (hy : y ∈ permutohedron T) :
    ∑ i ∈ T, glue S T x y i = T.card * (T.card + 1) / 2 := by
  rw [← hy.2.1]
  exact sum_congr rfl fun i hi => if_neg fun hi' => Finset.disjoint_left.mp h hi' hi

/-- A point of the permutohedron on `S ∪ T` whose coordinates in `T` have the least possible sum is
made up of a point of the permutohedron on `S` and a point of the permutohedron on `T`. -/
theorem exists_glue_eq (h : Disjoint S T) (hx : x ∈ permutohedron (S ∪ T))
    (hT : ∑ i ∈ T, x i = T.card * (T.card + 1) / 2) :
    ∃ p ∈ permutohedron S, ∃ q ∈ permutohedron T, glue S T p q = x := by
  have hS : ∀ i ∈ T, i ∉ S := fun i hi hi' => Finset.disjoint_left.mp h hi' hi
  refine ⟨fun i => if i ∈ S then x i - T.card else 0, ⟨fun i hi => if_neg hi, ?_, fun U hU => ?_⟩,
    fun i => if i ∈ T then x i else 0, ⟨fun i hi => if_neg hi, ?_, fun U hU => ?_⟩, ?_⟩
  · have h₁ := hx.2.1
    rw [sum_union h, hT, card_union_of_disjoint h] at h₁
    rw [sum_congr rfl fun i hi => if_pos hi, sum_sub_distrib, sum_const, nsmul_eq_mul]
    push_cast at h₁
    linarith
  · have hd : Disjoint U T := h.mono_left hU
    have h₁ := hx.2.2 (U ∪ T) (union_subset_union_left hU)
    rw [sum_union hd, hT, card_union_of_disjoint hd] at h₁
    rw [sum_congr rfl fun i hi => if_pos (hU hi), sum_sub_distrib, sum_const, nsmul_eq_mul]
    push_cast at h₁
    linarith
  · rw [sum_congr rfl fun i hi => if_pos hi, hT]
  · rw [sum_congr rfl fun i hi => if_pos (hU hi)]
    exact hx.2.2 U (hU.trans subset_union_right)
  · funext i
    unfold glue
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      exact (congrArg (· + (T.card : ℝ)) (if_pos hi)).trans (sub_add_cancel _ _)
    · rw [if_neg hi]
      by_cases hi' : i ∈ T
      · exact if_pos hi'
      · exact (if_neg hi').trans (hx.1 i (by rw [mem_union]; exact not_or.mpr ⟨hi, hi'⟩)).symm

/-- **The facets of a permutohedron.**  The points of the permutohedron on `S ∪ T` whose coordinates
in `T` have the least possible sum are the points made up of a point of the permutohedron on `S` and
a point of the permutohedron on `T`. -/
theorem mem_permutohedron_union_iff (h : Disjoint S T) :
    (x ∈ permutohedron (S ∪ T) ∧ ∑ i ∈ T, x i = T.card * (T.card + 1) / 2) ↔
      ∃ p ∈ permutohedron S, ∃ q ∈ permutohedron T, glue S T p q = x := by
  refine ⟨fun hx => exists_glue_eq h hx.1 hx.2, ?_⟩
  rintro ⟨p, hp, q, hq, rfl⟩
  exact ⟨glue_mem_permutohedron h hp hq, sum_glue h hq⟩

/-- A point of a facet is made up of two points in one way only. -/
theorem glue_inj (h : Disjoint S T) (hx : x ∈ permutohedron S) (hy : y ∈ permutohedron T)
    (hx' : x' ∈ permutohedron S) (hy' : y' ∈ permutohedron T) :
    glue S T x y = glue S T x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun e => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun e => by rw [e.1, e.2]⟩
  · by_cases hi : i ∈ S
    · have := congrFun e i
      unfold glue at this
      rwa [if_pos hi, if_pos hi, add_left_inj] at this
    · rw [hx.1 i hi, hx'.1 i hi]
  · by_cases hi : i ∈ T
    · have := congrFun e i
      unfold glue at this
      have hi' : i ∉ S := fun hi' => Finset.disjoint_left.mp h hi' hi
      rwa [if_neg hi', if_neg hi'] at this
    · rw [hy.1 i hi, hy'.1 i hi]

/-- **Facets of incomparable sets are far apart.**  For two subsets `U` and `V` of `S` the sums of
the coordinates in `U` and in `V` of a point of the permutohedron on `S` exceed their least possible
values by at least `|U \ V| |V \ U|` together. -/
theorem card_sdiff_mul_card_sdiff_le (hx : x ∈ permutohedron S) (hU : U ⊆ S) (hV : V ⊆ S) :
    ((U \ V).card * (V \ U).card : ℝ) ≤
      (∑ i ∈ U, x i - U.card * (U.card + 1) / 2) +
        (∑ i ∈ V, x i - V.card * (V.card + 1) / 2) := by
  have h₁ := hx.2.2 (U ∪ V) (union_subset hU hV)
  have h₂ := hx.2.2 (U ∩ V) (inter_subset_left.trans hU)
  have h₃ := sum_union_inter (s₁ := U) (s₂ := V) (f := x)
  have h₄ : ((U \ V).card : ℝ) + (U ∩ V).card = U.card := by
    exact_mod_cast card_sdiff_add_card_inter U V
  have h₅ : ((V \ U).card : ℝ) + (U ∩ V).card = V.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter V U
  have h₆ : ((U ∪ V).card : ℝ) + (U ∩ V).card = U.card + V.card := by
    exact_mod_cast card_union_add_card_inter U V
  have h₇ : ((U ∪ V).card : ℝ) = (U \ V).card + (V \ U).card + (U ∩ V).card := by linarith
  rw [h₇] at h₁
  rw [← h₄, ← h₅]
  nlinarith

/-- Facets of two different sets of coordinates with the same number of elements are disjoint. -/
theorem eq_of_mem_facets (hx : x ∈ permutohedron S) (hU : U ⊆ S) (hV : V ⊆ S)
    (h : U.card = V.card) (h₁ : ∑ i ∈ U, x i = U.card * (U.card + 1) / 2)
    (h₂ : ∑ i ∈ V, x i = V.card * (V.card + 1) / 2) : U = V := by
  have h₃ := card_sdiff_mul_card_sdiff_le hx hU hV
  rw [h₁, h₂, sub_self, sub_self, add_zero] at h₃
  have h₄ : (U \ V).card * (V \ U).card = 0 := Nat.le_zero.mp (by exact_mod_cast h₃)
  rcases Nat.mul_eq_zero.mp h₄ with h₅ | h₅
  · exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₅)) h.ge
  · exact (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₅)) h.le).symm

end StatementNotions
