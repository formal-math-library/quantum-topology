/-
The energy of slices of solutions in a tube whose flow has a shear.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Slice

/-!
# The energy of slices

The energy identity of `Shear.Identity`, integrated over a disc: near the orbit the electric field
and the derivative of the section along the line are bounded by the derivative of the integral of a
density.

## Main definitions

* `SeibergWitten.VortexLine.shearDensity`, `SeibergWitten.VortexLine.shearDensityDeriv`: the density
  and its derivative along the line.

## Main result

* `SeibergWitten.VortexLine.exists_integral_electricField_le`: **the energy of a slice.**
-/

open Complex Set Metric MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The density whose integrals change by the energy of a slice. -/
def shearDensity (c : ℝ) (q α b : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((-(I * conj (b z)) + c * z / 2 * conj (α z)) * dbar q α z).re +
    c / 4 * (z ^ 2).re * (2 * (wirtinger q z).im)

/-- The derivative of the density along the line. -/
def shearDensityDeriv (c : ℝ) (q α b q' α' b' : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((-(I * conj (b' z)) + c * z / 2 * conj (α' z)) * dbar q α z +
    (-(I * conj (b z)) + c * z / 2 * conj (α z)) * (dbar q α' z - I * q' z * α z)).re +
    c / 4 * (z ^ 2).re * (2 * (wirtinger q' z).im)

variable {κ c ρ B R θ : ℝ} {S : ℂ → ℝ} {q α b q' α' b' : ℂ → ℂ} {z : ℂ}

/-- The energy identity of a slice at a point. -/
private theorem IsShearSlice.norm_sq_add_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b')
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B) (hθ : θ ≤ 1) (hz : ‖z‖ < 2 * R) :
    ‖electricField S q' z‖ ^ 2 + 2 * κ * ‖timeDerivative S α α' z‖ ^ 2 ≤
      2 * κ * (shearDensityDeriv c q α b q' α' b' z +
        (wirtingerBar (fun w => (2 * I * conj (b w) - c * w * conj (α w)) *
          timeDerivative S α α' w) z).re -
        c / 2 * (wirtinger (fun w => ((w ^ 2).re : ℂ) * electricField S q' w) z).im +
        (4 * c * B + 2 * c * ((1 + 4 * c) * B) + 2 * c * (κ + c) * B ^ 2) * (R ^ 2 * θ)) := by
  have h1 := congrArg re (energy_identity (h.contDiff_line.differentiable (by simp) z)
    (h.contDiff_first.differentiable (by simp) z) (h.contDiff_second.differentiable (by simp) z)
    (h.contDiff_first'.differentiable (by simp) z) (h.electricField_eq z hz)
    (h.timeDerivative_first z hz) (h.curvature_eq z hz) (h.timeDerivative_second z hz))
  rw [ofReal_re, show (2 * κ : ℂ) = ((2 * κ : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, add_re,
    add_re, add_re, re_mul_electricField h.contDiff_line
      (h.contDiff_connection'.differentiable (by simp) z)] at h1
  have h2 := mul_le_mul_of_nonneg_left ((re_le_norm _).trans (h.norm_error_le hκ hc hR hB hθ hz))
    (by positivity : 0 ≤ 2 * κ)
  have h3 : 0 ≤ 2 * κ * ρ ^ 2 * ‖dbar q α z‖ ^ 2 := by positivity
  rw [shearDensityDeriv]
  linarith

/-- **The energy of a slice.** -/
theorem exists_integral_electricField_le (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hB : 1 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ R θ : ℝ) (S : ℂ → ℝ) (q α b q' α' b' : ℂ → ℂ), 1 ≤ R → θ ≤ 1 →
      IsShearSlice κ c ρ R B θ S q α b q' α' b' →
      ∫ z, discCutoff R z * ‖electricField S q' z‖ ^ 2 ≤
          2 * κ * (∫ z, discCutoff R z * shearDensityDeriv c q α b q' α' b' z) +
            C * (R ^ 4 * θ) ∧
        ∫ z, discCutoff R z * (2 * κ * ‖timeDerivative S α α' z‖ ^ 2) ≤
          2 * κ * (∫ z, discCutoff R z * shearDensityDeriv c q α b q' α' b' z) +
            C * (R ^ 4 * θ) := by
  obtain ⟨C, hC⟩ := exists_norm_wirtinger_discCutoff_le
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_pos 0).1
  set Ce := 4 * c * B + 2 * c * ((1 + 4 * c) * B) + 2 * c * (κ + c) * B ^ 2
  refine ⟨2 * κ * (4 * Real.pi * Ce +
    4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 8 * c * B) +
    c / 2 * (32 * Real.pi * C * (κ + c) * B)), by positivity,
    fun ρ R θ S q α b q' α' b' hR hθ h => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hθ0 := h.nonneg hR
  have hW := h.norm_integral_timeDerivative_le hc hR hB hθ hC
  have hV := h.norm_integral_electricField_le hκ hc hR hB fun R hR z => (hC R hR z).1
  have hpt {z : ℂ} (hz : ‖z‖ < 2 * R) := h.norm_sq_add_le hκ hc hR hB hθ hz
  set W : ℂ → ℂ := fun w => (2 * I * conj (b w) - c * w * conj (α w)) * timeDerivative S α α' w
  set V : ℂ → ℂ := fun w => ((w ^ 2).re : ℂ) * electricField S q' w
  -- continuity
  have hdbar {β : ℂ → ℂ} (hβ : ContDiff ℝ ∞ β) : Continuous (dbar q β) :=
    (continuous_const.mul (contDiff_wirtinger hβ).2.continuous).sub
      ((continuous_const.mul h.contDiff_connection.continuous).mul hβ.continuous)
  have hSc : ContDiff ℝ ∞ fun w => (S w : ℂ) := ofRealCLM.contDiff.comp h.contDiff_line
  have hEs : ContDiff ℝ ∞ (electricField S q') :=
    h.contDiff_connection'.sub (contDiff_const.mul (contDiff_wirtinger hSc).2)
  have hTs : ContDiff ℝ ∞ (timeDerivative S α α') :=
    h.contDiff_first'.sub ((contDiff_const.mul hSc).mul h.contDiff_first)
  have hG : Continuous (shearDensityDeriv c q α b q' α' b') := by
    have h1 := hdbar h.contDiff_first
    have h2 := hdbar h.contDiff_first'
    have h3 := h.contDiff_first.continuous
    have h4 := h.contDiff_second.continuous
    have h5 := h.contDiff_first'.continuous
    have h6 := h.contDiff_second'.continuous
    have h7 := h.contDiff_connection'.continuous
    have h8 := (contDiff_wirtinger h.contDiff_connection').1.continuous
    unfold shearDensityDeriv
    generalize dbar q α = D at h1 ⊢
    generalize dbar q α' = D' at h2 ⊢
    generalize wirtinger q' = D'' at h8 ⊢
    fun_prop
  have hconj {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun w => conj (f w) :=
    conjCLE.contDiff.comp hf
  have hWs : ContDiff ℝ ∞ W := ((contDiff_const.mul (hconj h.contDiff_second)).sub
    ((contDiff_const.mul contDiff_id).mul (hconj h.contDiff_first))).mul hTs
  have hVs : ContDiff ℝ ∞ V := ((ofRealCLM.comp reCLM).contDiff.comp (contDiff_id.pow 2)).mul hEs
  -- integration
  have hint {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => discCutoff R z * f z :=
    integrable_discCutoff_mul hR0 hf.continuousOn
  have hχ : Continuous fun z => (discCutoff R z : ℂ) :=
    continuous_ofReal.comp (contDiff_discCutoff R).continuous
  have hχc := hasCompactSupport_discCutoff hR0
  have i1 := hint hG
  have i2 : Integrable fun z => wirtingerBar W z * discCutoff R z :=
    ((contDiff_wirtinger hWs).2.continuous.mul hχ).integrable_of_hasCompactSupport hχc.mul_left
  have i3 : Integrable fun z => wirtinger V z * discCutoff R z :=
    ((contDiff_wirtinger hVs).1.continuous.mul hχ).integrable_of_hasCompactSupport hχc.mul_left
  have i4 := hint (continuous_const (y := Ce * (R ^ 2 * θ)))
  have i2' : Integrable fun z => (wirtingerBar W z * discCutoff R z).re := i2.re
  have i3' : Integrable fun z => c / 2 * (wirtinger V z * discCutoff R z).im := i3.im.const_mul _
  have i5 : Integrable fun z => discCutoff R z * shearDensityDeriv c q α b q' α' b' z +
      (wirtingerBar W z * discCutoff R z).re := i1.add i2'
  have i6 : Integrable fun z => discCutoff R z * shearDensityDeriv c q α b q' α' b' z +
      (wirtingerBar W z * discCutoff R z).re - c / 2 * (wirtinger V z * discCutoff R z).im :=
    i5.sub i3'
  have i7 : Integrable fun z => discCutoff R z * shearDensityDeriv c q α b q' α' b' z +
      (wirtingerBar W z * discCutoff R z).re - c / 2 * (wirtinger V z * discCutoff R z).im +
      discCutoff R z * (Ce * (R ^ 2 * θ)) := i6.add i4
  have c1 : Continuous fun z => ‖electricField S q' z‖ ^ 2 := hEs.continuous.norm.pow 2
  have c2 : Continuous fun z => 2 * κ * ‖timeDerivative S α α' z‖ ^ 2 :=
    continuous_const.mul (hTs.continuous.norm.pow 2)
  have h1 := integral_mono (hint (c1.fun_add c2)) (i7.const_mul (2 * κ)) fun z => by
    by_cases hz : ‖z‖ < 2 * R
    · have h2 := mul_le_mul_of_nonneg_left (hpt hz) (discCutoff_mem R z).1
      beta_reduce
      rw [re_mul_ofReal, im_mul_ofReal]
      linarith
    · simp [discCutoff_eq_zero hR0 (by linarith : 7 / 4 * R ≤ ‖z‖)]
  have h2 : ∫ z, (wirtingerBar W z * discCutoff R z).re =
      (∫ z, wirtingerBar W z * discCutoff R z).re := integral_re i2
  have h3 : ∫ z, (wirtinger V z * discCutoff R z).im =
      (∫ z, wirtinger V z * discCutoff R z).im := integral_im i3
  have h4 : ∫ z, discCutoff R z * (Ce * (R ^ 2 * θ)) ≤
      Ce * (R ^ 2 * θ) * (Real.pi * (2 * R) ^ 2) := by
    have h5 := (le_abs_self _).trans (abs_integral_discCutoff_sub_le hR0 (δ := Ce * (R ^ 2 * θ))
      (f := fun _ => Ce * (R ^ 2 * θ)) (f' := fun _ => 0) continuousOn_const continuousOn_const
      fun z _ => by rw [sub_zero, abs_of_nonneg (by positivity)])
    simpa using h5
  have h5 := (re_le_norm _).trans hW
  have h6 := (abs_le.1 ((abs_im_le_norm _).trans hV)).1
  suffices h7 : ∫ z, discCutoff R z * (‖electricField S q' z‖ ^ 2 +
      2 * κ * ‖timeDerivative S α α' z‖ ^ 2) ≤ _ from
    ⟨(integral_mono (hint c1) (hint (c1.fun_add c2)) fun z => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) (discCutoff_mem R z).1).trans h7,
      (integral_mono (hint c2) (hint (c1.fun_add c2)) fun z => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) (discCutoff_mem R z).1).trans h7⟩
  refine h1.trans ?_
  rw [integral_const_mul, integral_add i6 i4, integral_sub i5 i3',
    integral_add i1 i2', integral_const_mul, h2, h3]
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c / 2)
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (∫ z, discCutoff R z *
    shearDensityDeriv c q α b q' α' b' z) + (4 * Real.pi * Ce +
      4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 8 * c * B) +
      c / 2 * (32 * Real.pi * C * (κ + c) * B)) * (R ^ 4 * θ))
        (by positivity : 0 ≤ 2 * κ)).trans_eq ?_
  · linarith
  · ring

end SeibergWitten.VortexLine
