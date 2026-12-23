import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smoothness of continuous logarithms

A continuous logarithm of a differentiable function is differentiable to the same order.
-/

namespace Canon

open Complex

/-- A continuous lift through the exponential of a map smooth on a set is smooth there. -/
lemma contDiffOn_of_exp_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {L f : X → ℂ} {s : Set X} (hL : ContinuousOn L s) (hf : ContDiffOn ℝ n f s)
    (h : ∀ u ∈ s, exp (L u) = f u) : ContDiffOn ℝ n L s := by
  intro u₀ hu₀
  have hev : L =ᶠ[nhdsWithin u₀ s] fun u => log (f u * (f u₀)⁻¹) + L u₀ := by
    have hc : ContinuousWithinAt (fun u => (L u - L u₀).im) s u₀ :=
      continuous_im.continuousAt.comp_continuousWithinAt
        ((hL u₀ hu₀).sub continuousWithinAt_const)
    have := hc.preimage_mem_nhdsWithin (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
    filter_upwards [this, self_mem_nhdsWithin] with u hu hus
    rw [← h u hus, ← h u₀ hu₀, ← exp_neg, ← exp_add, ← sub_eq_add_neg,
      log_exp (x := L u - L u₀) hu.1 (le_of_lt hu.2), sub_add_cancel]
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.eq_of_nhdsWithin hu₀)
  have hne : f u₀ ≠ 0 := h u₀ hu₀ ▸ exp_ne_zero _
  refine ContDiffWithinAt.add ?_ contDiffWithinAt_const
  refine ((Complex.contDiffAt_log (n := n) ?_).restrict_scalars ℝ).comp_contDiffWithinAt u₀
    ((hf u₀ hu₀).mul contDiffWithinAt_const)
  simp [mul_inv_cancel₀ hne, one_mem_slitPlane]

/-- A continuous lift through the exponential of a smooth map is smooth. -/
lemma contDiff_of_exp_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {L f : X → ℂ} (hL : Continuous L) (hf : ContDiff ℝ n f) (h : ∀ u, exp (L u) = f u) :
    ContDiff ℝ n L :=
  contDiffOn_univ.1 (contDiffOn_of_exp_eq hL.continuousOn hf.contDiffOn fun u _ => h u)

end Canon
