import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Second derivatives at extrema

A critical point where the Hessian is positive in some direction is not a local maximum, and one
where it is negative in some direction is not a local minimum.

## Main statements

* `Manifold.not_isLocalMax_of_hessian_pos`, `Manifold.not_isLocalMin_of_hessian_neg`.
-/

open Filter
open scoped Topology

noncomputable section

namespace Canon.Manifold

/-- A `C²` function is not locally greatest at a critical point where its Hessian is positive in
some direction. -/
theorem not_isLocalMax_of_hessian_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z v : E} (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (hv : 0 < fderiv ℝ (fderiv ℝ g) z v v) : ¬ IsLocalMax g z := by
  intro hmax
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hl0 : Tendsto (fun s : ℝ ↦ z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (hl 0).continuousAt.tendsto
  have h1 : deriv (fun s : ℝ ↦ g (z + s • v)) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ g (z + s • v) v := by
    filter_upwards [hl0.eventually (hg.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)).deriv
  have hd0 : deriv (fun s : ℝ ↦ g (z + s • v)) 0 = 0 := by
    rw [h1.eq_of_nhds]
    simp [h0]
  have hdd : deriv (deriv fun s : ℝ ↦ g (z + s • v)) 0 = fderiv ℝ (fderiv ℝ g) z v v := by
    rw [h1.deriv_eq]
    have hA : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) (z + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
    have hc0 := hA.comp_hasDerivAt (0 : ℝ) (hl 0)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hc0).deriv
  have hc : ContinuousAt (fun s : ℝ ↦ g (z + s • v)) 0 := by
    refine ContinuousAt.comp ?_ (hl 0).continuousAt
    simpa using hg.continuousAt
  have hmin := isLocalMin_of_deriv_deriv_pos (hdd.symm ▸ hv : (0 : ℝ) < _) hd0 hc
  have hmax' : IsLocalMax (fun s : ℝ ↦ g (z + s • v)) 0 :=
    (hl0.eventually hmax).mono fun s hs ↦ by simpa using hs
  have hconst : (fun s : ℝ ↦ g (z + s • v)) =ᶠ[𝓝 0] fun _ ↦ g z := by
    filter_upwards [hmin, hmax'] with s h h'
    simp only [zero_smul, add_zero] at h h'
    exact le_antisymm h' h
  rw [(hconst.deriv.trans (by simp) : _ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ)).deriv_eq] at hdd
  simp at hdd
  linarith

/-- A `C²` function is not locally least at a critical point where its Hessian is negative in
some direction. -/
theorem not_isLocalMin_of_hessian_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z v : E} (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (hv : fderiv ℝ (fderiv ℝ g) z v v < 0) : ¬ IsLocalMin g z := fun h ↦ by
  refine not_isLocalMax_of_hessian_pos (v := v) hg.neg ?_ ?_ h.neg
  · rw [fderiv_fun_neg, h0, neg_zero]
  · rw [show fderiv ℝ (fun x ↦ -g x) = fun x ↦ -fderiv ℝ g x from funext fun x ↦ fderiv_fun_neg,
      fderiv_fun_neg]
    simpa using hv

end Canon.Manifold
