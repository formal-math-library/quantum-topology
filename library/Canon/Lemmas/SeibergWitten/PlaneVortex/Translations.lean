/-
Translations of vortices on the plane.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Laplacian

/-!
# Translations of vortices

The operators `D₁ + i D₂` and `D₁ - i D₂` of a connection commute up to its curvature. So the
variation of a vortex under translations solves the linearised vortex equation.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.linearised_translationMode`: **translations** solve the
  linearised equation.
-/

open Complex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ}

private theorem wirtinger_const_add_mul {f : ℂ → ℂ} {z : ℂ} (a c : ℂ)
    (hf : DifferentiableAt ℝ f z) : wirtinger (fun w => a + c * f w) z = c * wirtinger f z := by
  rw [(wirtinger_add (differentiableAt_const a) (hf.const_mul c)).1, (wirtinger_const_mul c hf).1,
    wirtinger]
  simp

/-- **Translations** solve the linearised vortex equation. -/
theorem IsVortex.linearised_translationMode (h : IsVortex κ q α) (hκ : 0 ≤ κ) (z : ℂ) :
    linearised κ q α (translationMode κ q α) z = 0 := by
  have hq := h.contDiff_connection.differentiable (by simp) z
  have hα := h.contDiff_section.differentiable (by simp) z
  have hc : DifferentiableAt ℝ (fun w => conj (α w)) z :=
    conjCLE.differentiable.differentiableAt.comp z hα
  have e0 (w : ℂ) : translationMode κ q α w 0 = I * √(κ / 2) * (1 - ‖α w‖ ^ 2) := rfl
  have e1 (w : ℂ) : translationMode κ q α w 1 = 2⁻¹ * del q α w := div_eq_inv_mul _ _
  have hs : √(2 * κ) = 2 * √(κ / 2) := by
    rw [show 2 * κ = 2 ^ 2 * (κ / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have hs' := congrArg ofReal (Real.mul_self_sqrt (div_nonneg hκ zero_le_two))
  have h0 := sub_eq_zero.1 (h.dbar_eq_zero z)
  have h0' := congrArg conj h0
  simp only [map_mul, conj_I, conj_ofNat] at h0'
  have h1 := congrArg ofReal (h.curvature_eq z)
  push_cast at h1 hs'
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change 2 * wirtinger (fun w => translationMode κ q α w 0) z +
      I * √(2 * κ) * conj (α z) * translationMode κ q α z 1 = 0
    have h2 (w : ℂ) : translationMode κ q α w 0 =
        I * √(κ / 2) + -(I * √(κ / 2)) * (α w * conj (α w)) := by
      rw [e0, mul_conj']
      ring
    have h3 : wirtinger (fun w => α w * conj (α w)) z = _ := (wirtinger_mul hα hc).1
    rw [funext h2, wirtinger_const_add_mul (f := fun w => α w * conj (α w)) _ _ (hα.mul hc), h3,
      (wirtinger_conj hα).1, hs, e1, del]
    push_cast
    linear_combination -(I * √(κ / 2) * α z) * h0'
  · change dbar q (fun w => translationMode κ q α w 1) z -
      I * √(2 * κ) * α z * translationMode κ q α z 0 = 0
    have h2 := PlaneVortex.dbar_del h.contDiff_connection h.contDiff_section (z := z)
    have h3 : del q (dbar q α) z = 0 := by
      rw [funext h.dbar_eq_zero]
      simp [del, wirtinger]
    have h4 : DifferentiableAt ℝ (del q α) z :=
      (((contDiff_wirtinger h.contDiff_section).1.differentiable (by simp) z).const_mul 2).sub
        (((conjCLE.differentiable.differentiableAt.comp z hq).const_mul I).mul hα)
    rw [h3, zero_sub, dbar] at h2
    rw [funext e1, dbar, (wirtinger_const_mul _ h4).2, hs, e0]
    push_cast
    linear_combination 2⁻¹ * h2 - α z * h1 - 2 * I ^ 2 * α z * (1 - ‖α z‖ ^ 2) * hs' -
      κ * α z * (1 - ‖α z‖ ^ 2) * I_sq

end SeibergWitten.PlaneVortex
