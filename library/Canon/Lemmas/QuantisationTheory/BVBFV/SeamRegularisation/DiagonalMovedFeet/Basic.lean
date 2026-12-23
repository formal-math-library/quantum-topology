/-
First lemmas: moved feet at the diagonal.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Moved feet at the diagonal: first lemmas

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_taylor_bound`
-/

open Set Filter Function Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map smooth to second order differs from its differential to second order near a point. -/
theorem exists_taylor_bound {f : E → F} {a : E} (hf : ContDiffAt ℝ 2 f a) :
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ ball a ρ, ‖fderiv ℝ f x‖ ≤ M ∧ ∀ y ∈ ball a ρ,
      ‖f x - f y‖ ≤ M * ‖x - y‖ ∧ ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ ∧
        ‖f x - f y - fderiv ℝ f x (x - y)‖ ≤ M * ‖x - y‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (inter_mem
    (hf.eventually (by simp))
    (h1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ f a‖)))))
  set M := max (‖fderiv ℝ f a‖ + 1) (max (K : ℝ) 1)
  have hd : ∀ x ∈ ball a ρ, DifferentiableAt ℝ f x := fun x hx =>
    (show ContDiffAt ℝ 2 f x from (hb hx).2.1).differentiableAt (by simp)
  have hM : ∀ x ∈ ball a ρ, ‖fderiv ℝ f x‖ ≤ M := fun x hx =>
    (le_of_lt (hb hx).2.2).trans (le_max_left _ _)
  have hl : ∀ x ∈ ball a ρ, ∀ y ∈ ball a ρ,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ M * ‖x - y‖ := fun x hx y hy =>
    (hK.norm_sub_le (hb hx).1 (hb hy).1).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  refine ⟨ρ, hρ, M, (le_max_right _ _).trans (le_max_right _ _), fun x hx => ⟨hM x hx,
    fun y hy => ⟨(convex_ball a ρ).norm_image_sub_le_of_norm_fderiv_le hd hM hy hx,
      hl x hx y hy, ?_⟩⟩⟩
  have hseg : segment ℝ x y ⊆ ball a ρ := (convex_ball a ρ).segment_subset hx hy
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (f := f)
    (φ := fderiv ℝ f x) (C := M * ‖x - y‖) (fun z hz => hd z (hseg hz))
    (fun z hz => (hl z (hseg hz) x hx).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le_of_mem_segment hz).trans_eq (norm_sub_rev _ _))
      (zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _)))))
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  exact h.trans_eq (by rw [mul_assoc, ← sq])

end QuantisationTheory.BVBFV.SeamRegularisation

end
