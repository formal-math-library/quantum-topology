/-
The connection and the translations of a radial vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Profile
import Canon.Lemmas.SeibergWitten.VortexSurface.Field

/-!
# Radial vortices in terms of their slope

The connection of a radial vortex and its variation under translations are functions of the radius.

## Main results

* `SeibergWitten.VortexLine.IsProfile.realConnection_eq`: the connection.
* `SeibergWitten.VortexLine.IsProfile.translationMode_eq`: the variation under translations.
-/

open Complex SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g)
include hg

/-- The derivative of the logarithm of a radial vortex. -/
theorem IsProfile.fderiv_eq (z v : ℂ) :
    fderiv ℝ g z v = VortexSurface.slope g ‖z‖ * ⟪z, v⟫ := by
  have hd := hg.contDiff.differentiable (by simp)
  rcases eq_or_ne z 0 with rfl | hz
  · have h1 : HasFDerivAt g (-fderiv ℝ g 0) 0 := by
      have h2 : HasFDerivAt g (fderiv ℝ g 0) (-(0 : ℂ)) := by simpa using (hd 0).hasFDerivAt
      have h3 := h2.comp (0 : ℂ) (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).neg
      refine (h3.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_fderiv (by ext; simp)
      exact hg.eq_of_norm_eq _ _ (by simp)
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1.fderiv
    simp at h2 ⊢
    linarith
  · have h1 : HasDerivAt (fun s : ℝ => g s) (deriv (fun s : ℝ => g s) ‖z‖) ‖z‖ :=
      ((hd _).comp ‖z‖ ofRealCLM.differentiableAt).hasDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
      have h3 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by simpa using hz)
      simp only [Real.sqrt_sq (norm_nonneg _)] at h3
      refine h3.congr_fderiv ?_
      ext
      all_goals simp; field_simp
    have h3 := h1.comp_hasFDerivAt z h2
    have h4 : g = (fun s : ℝ => g s) ∘ fun w : ℂ => ‖w‖ :=
      funext fun w => hg.eq_of_norm_eq _ _ (by simp)
    rw [← h4] at h3
    rw [h3.fderiv, VortexSurface.slope]
    simp
    ring

/-- The connection of a radial vortex. -/
theorem IsProfile.realConnection_eq (z : ℂ) :
    realConnection g z = -(I * (VortexSurface.slope g ‖z‖ * z)) := by
  have hd := hg.contDiff.differentiable (by simp) z
  have h1 := (ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have h2 : 2 * wirtingerBar (fun w => (g w : ℂ)) z = VortexSurface.slope g ‖z‖ * z := by
    rw [wirtingerBar, show (fun w => (g w : ℂ)) = ofRealCLM ∘ g from rfl, h1]
    simp [hg.fderiv_eq]
    linear_combination (VortexSurface.slope g ‖z‖ : ℂ) * re_add_im z
  rw [realConnection, mul_right_comm, h2]
  ring


/-- The variation of a radial vortex under translations. -/
theorem IsProfile.translationMode_eq (z : ℂ) :
    translationMode κ (realConnection g) (profileSection g) z =
      !₂[I * (√(κ / 2) * (1 - (‖z‖ * Real.exp (g (‖z‖ : ℝ))) ^ 2) : ℝ),
        (Real.exp (g (‖z‖ : ℝ)) * (1 + ‖z‖ ^ 2 * VortexSurface.slope g ‖z‖) : ℝ)] := by
  have hd := hg.contDiff.differentiable (by simp) z
  have hd' : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hd
  have he : g z = g (‖z‖ : ℝ) := hg.eq_of_norm_eq _ _ (by simp)
  have h1 := (ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have h2 : 2 * wirtinger (fun w => (g w : ℂ)) z = VortexSurface.slope g ‖z‖ * conj z := by
    rw [wirtinger, show (fun w => (g w : ℂ)) = ofRealCLM ∘ g from rfl, h1]
    simp [hg.fderiv_eq]
    rw [← re_add_im (conj z), conj_re, conj_im]
    push_cast
    ring
  have h3 : 2 * wirtinger (profileSection g) z =
      2 * exp (g z) + z * (exp (g z) * (VortexSurface.slope g ‖z‖ * conj z)) := by
    have h4 : profileSection g = fun w => w * exp (g w) := funext fun w => by
      rw [profileSection, ofReal_exp]
    have h7 : wirtinger (fun w => w) z = 1 := by simp [wirtinger, fderiv_fun_id]
    rw [h4, (wirtinger_mul (f := fun w => w) differentiableAt_id hd'.cexp).1, (wirtinger_exp hd').1,
      ← h2, h7]
    ring
  have h5 : (‖profileSection g z‖ : ℝ) = ‖z‖ * Real.exp (g (‖z‖ : ℝ)) := by
    rw [profileSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, he]
  ext i
  fin_cases i
  · simp [translationMode, h5, mul_assoc]
  · have h6 : z * conj z = (‖z‖ ^ 2 : ℝ) := by rw [mul_conj, normSq_eq_norm_sq]
    simp [translationMode, del, h3, hg.realConnection_eq, ← he, profileSection]
    push_cast at h6
    linear_combination cexp (g z) * VortexSurface.slope g ‖z‖ * h6 -
      cexp (g z) * VortexSurface.slope g ‖z‖ * (z * conj z) / 2 * I_mul_I

end SeibergWitten.VortexLine
