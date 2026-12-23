/-
Permutohedra are compact and convex.
-/
import Canon.StatementNotions.Permutohedron
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Permutohedra are compact and convex

## Main results

* `StatementNotions.convex_permutohedron`: a permutohedron is convex.
* `StatementNotions.isCompact_permutohedron`: a permutohedron is compact.
-/

open Finset

namespace StatementNotions

variable {ι : Type*} (S : Finset ι)

/-- A permutohedron is convex. -/
theorem convex_permutohedron : Convex ℝ (permutohedron S) := by
  intro x hx y hy a b ha hb hab
  have hs (T : Finset ι) : ∑ i ∈ T, (a • x + b • y) i = a * ∑ i ∈ T, x i + b * ∑ i ∈ T, y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    rfl
  refine ⟨fun i hi => ?_, ?_, fun T hT => ?_⟩
  · change a * x i + b * y i = 0
    rw [hx.1 i hi, hy.1 i hi, mul_zero, mul_zero, add_zero]
  · rw [hs, hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
  · rw [hs]
    have h₁ := mul_le_mul_of_nonneg_left (hx.2.2 T hT) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy.2.2 T hT) hb
    refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
    rw [← add_mul, hab, one_mul]

/-- The coordinates of a point of a permutohedron are not negative. -/
theorem nonneg_of_mem_permutohedron {x : ι → ℝ} (hx : x ∈ permutohedron S) (i : ι) : 0 ≤ x i := by
  by_cases hi : i ∈ S
  · have h := hx.2.2 {i} (singleton_subset_iff.mpr hi)
    rw [sum_singleton, card_singleton] at h
    norm_num at h
    linarith
  · exact (hx.1 i hi).ge

/-- A permutohedron is compact. -/
theorem isCompact_permutohedron : IsCompact (permutohedron S) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ))
    (b := S.card * (S.card + 1) / 2)).of_isClosed_subset ?_ fun x hx i _ =>
      ⟨nonneg_of_mem_permutohedron S hx i, ?_⟩
  · have hs (T : Finset ι) : Continuous fun x : ι → ℝ => ∑ i ∈ T, x i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have h : permutohedron S = {x : ι → ℝ | ∀ i ∉ S, x i = 0} ∩
        {x | ∑ i ∈ S, x i = S.card * (S.card + 1) / 2} ∩
          {x | ∀ T ⊆ S, (T.card * (T.card + 1) / 2 : ℝ) ≤ ∑ i ∈ T, x i} := by
      ext x
      exact and_assoc.symm
    rw [h]
    refine (IsClosed.inter ?_ (isClosed_eq (hs S) continuous_const)).inter ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_le continuous_const (hs T)
  · by_cases hi : i ∈ S
    · rw [← hx.2.1]
      exact single_le_sum (fun j _ => nonneg_of_mem_permutohedron S hx j) hi
    · rw [hx.1 i hi]
      positivity

end StatementNotions
