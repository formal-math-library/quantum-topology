import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Partial derivatives of a function of time and parameter

For `f : ℝ × ℝ → E`, read as a curve `t ↦ f (τ, t)` that moves with the time `τ`.
-/

noncomputable section

open scoped ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ × ℝ → E}

/-- The derivative in the time. -/
def partialTime (f : ℝ × ℝ → E) (q : ℝ × ℝ) : E := fderiv ℝ f q (1, 0)

/-- The derivative in the parameter. -/
def partialParam (f : ℝ × ℝ → E) (q : ℝ × ℝ) : E := fderiv ℝ f q (0, 1)

lemma contDiff_partialTime (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialTime f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma contDiff_partialParam (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialParam f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma hasDerivAt_param {τ t : ℝ} (hf : DifferentiableAt ℝ f (τ, t)) :
    HasDerivAt (fun s => f (τ, s)) (partialParam f (τ, t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t τ).prodMk (hasDerivAt_id t))

lemma hasDerivAt_along {c : ℝ → ℝ} {c' τ : ℝ} (hc : HasDerivAt c c' τ)
    (hf : DifferentiableAt ℝ f (τ, c τ)) :
    HasDerivAt (fun u => f (u, c u)) (partialTime f (τ, c τ) + c' • partialParam f (τ, c τ)) τ := by
  refine (hf.hasFDerivAt.comp_hasDerivAt (f := fun u => (u, c u)) τ
    ((hasDerivAt_id τ).prodMk hc)).congr_deriv ?_
  rw [show ((1 : ℝ), c') = (1, 0) + c' • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul]
  rfl

lemma fderiv_apply_eq (q v : ℝ × ℝ) :
    fderiv ℝ f q v = v.1 • partialTime f q + v.2 • partialParam f q := by
  rw [partialTime, partialParam, ← map_smul, ← map_smul, ← map_add]
  simp

lemma partialParam_clm (L : E →L[ℝ] F) {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    partialParam (fun p => L (f p)) q = L (partialParam f q) := by
  simp [partialParam, fderiv_fun_comp q L.differentiableAt hf]

end Canon
