/-
The total area of the plane for the Fubini-Study density.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fubini-Study area of the plane

In the affine chart `ℂ` of the projective line the Fubini-Study area form has the density
`2 / (1 + |z|²)²` with respect to Lebesgue measure. Its total mass is `2 π`, the area of the
round sphere of radius `1 / √2`, and the function `1 - log (1 + |z|²)` has mean zero for it.

## Main results

* `Complex.lintegral_ofReal_comp_norm`: polar coordinates for a radial integrand,
  `∫_ℂ g(|z|) = 2 π ∫_0^∞ r g(r) dr`.
* `lintegral_Ioi_two_mul_div_one_add_sq_sq`: the radial integral `∫_0^∞ 2 r / (1 + r²)² dr = 1`.
* `Complex.lintegral_two_div_one_add_normSq_sq`: `∫_ℂ 2 / (1 + |z|²)² = 2 π`.
* `lintegral_Ioi_two_mul_log_div_one_add_sq_sq`: the radial integral
  `∫_0^∞ 2 r log (1 + r²) / (1 + r²)² dr = 1`.
* `Complex.integrable_two_div_one_add_normSq_sq_mul_one_sub_log`,
  `Complex.integral_two_div_one_add_normSq_sq_mul_one_sub_log`: the function
  `2 / (1 + |z|²)² (1 - log (1 + |z|²))` is integrable on the plane, with integral `0`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

/-- Polar coordinates for a radial integrand: `∫_ℂ g(|z|) = 2 π ∫_0^∞ r g(r) dr`, with values
in `[0, ∞]`. -/
theorem Complex.lintegral_ofReal_comp_norm {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ z : ℂ, ENNReal.ofReal (g ‖z‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * g r) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [Complex.norm_polarCoord_symm]
  rw [Measure.volume_eq_prod, setLIntegral_prod]
  · have h2 : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-π) π,
        ENNReal.ofReal r • ENNReal.ofReal (g |r|) =
        ENNReal.ofReal (2 * π) * ENNReal.ofReal (r * g r) := by
      intro r hr
      rw [setLIntegral_const, Real.volume_Ioo, abs_of_pos hr, smul_eq_mul,
        ← ENNReal.ofReal_mul (le_of_lt hr), mul_comm]
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine Measurable.aemeasurable ?_
    fun_prop

/-- The radial integral `∫_0^∞ 2 r / (1 + r²)² dr = 1`, with values in `[0, ∞]`. -/
theorem lintegral_Ioi_two_mul_div_one_add_sq_sq :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r / (1 + r ^ 2) ^ 2) = 1 := by
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -(1 + r ^ 2)⁻¹) (2 * x / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    have h2 : HasDerivAt (fun r : ℝ => -(1 + r ^ 2)⁻¹) (-(-(2 * x) / (1 + x ^ 2) ^ 2)) x :=
      (h1.inv (hpos x).ne').neg
    rwa [neg_div, neg_neg] at h2
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 2 * x / (1 + x ^ 2) ^ 2 := fun x hx => by
    have : (0 : ℝ) < x := hx
    positivity
  have hlim : Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using h.inv_tendsto_atTop.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), hval]
  simp

/-- The Fubini-Study area of the plane: `∫_ℂ 2 / (1 + |z|²)² = 2 π`, with values in
`[0, ∞]`. -/
theorem Complex.lintegral_two_div_one_add_normSq_sq :
    ∫⁻ z : ℂ, ENNReal.ofReal (2 / (1 + ‖z‖ ^ 2) ^ 2) = ENNReal.ofReal (2 * π) := by
  rw [Complex.lintegral_ofReal_comp_norm (g := fun r => 2 / (1 + r ^ 2) ^ 2) (by fun_prop)]
  simp_rw [← mul_div_assoc, mul_comm _ (2 : ℝ)]
  rw [lintegral_Ioi_two_mul_div_one_add_sq_sq, mul_one]

/-- The radial integral `∫_0^∞ 2 r log (1 + r²) / (1 + r²)² dr = 1`, with values in
`[0, ∞]`. -/
theorem lintegral_Ioi_two_mul_log_div_one_add_sq_sq :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r * Real.log (1 + r ^ 2) / (1 + r ^ 2) ^ 2) = 1 := by
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -((Real.log (1 + r ^ 2) + 1) / (1 + r ^ 2)))
        (2 * x * Real.log (1 + x ^ 2) / (1 + x ^ 2) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add 1)
    have h2 := (((h1.log (hpos x).ne').add_const 1).div h1 (hpos x).ne').neg
    refine h2.congr_deriv ?_
    have := (hpos x).ne'
    field_simp
    ring
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 2 * x * Real.log (1 + x ^ 2) / (1 + x ^ 2) ^ 2 :=
    fun x hx => by
      have h0 : (0 : ℝ) < x := hx
      have hl : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg x])
      positivity
  have hlim : Tendsto (fun r : ℝ => -((Real.log (1 + r ^ 2) + 1) / (1 + r ^ 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h1 : Tendsto (fun s : ℝ => Real.log s / s + s⁻¹) atTop (𝓝 (0 + 0)) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add tendsto_inv_atTop_zero
    have h2 := (h1.comp h).neg
    rw [add_zero, neg_zero] at h2
    refine h2.congr fun r => ?_
    simp only [Function.comp_apply]
    rw [add_div, one_div]
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), hval]
  simp

/-- A nonnegative measurable function whose integral in `[0, ∞]` is the finite number `c ≥ 0`
is integrable with integral `c`. -/
theorem MeasureTheory.integrable_and_integral_eq_of_lintegral_ofReal {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {c : ℝ} (hf : Measurable f)
    (hnn : ∀ a, 0 ≤ f a) (hc : 0 ≤ c) (h : ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ a, f a ∂μ = c := by
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hf.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal hc]

/-- The function `2 / (1 + |z|²)² (1 - log (1 + |z|²))` is integrable on the plane, and its
integral is zero. -/
theorem Complex.integrable_and_integral_two_div_one_add_normSq_sq_mul_one_sub_log :
    Integrable (fun z : ℂ => 2 / (1 + ‖z‖ ^ 2) ^ 2 * (1 - Real.log (1 + ‖z‖ ^ 2))) ∧
      ∫ z : ℂ, 2 / (1 + ‖z‖ ^ 2) ^ 2 * (1 - Real.log (1 + ‖z‖ ^ 2)) = 0 := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨hi1, hv1⟩ := integrable_and_integral_eq_of_lintegral_ofReal
    (f := fun z : ℂ => 2 / (1 + ‖z‖ ^ 2) ^ 2) (by fun_prop) (fun z => by positivity) hπ
    Complex.lintegral_two_div_one_add_normSq_sq
  have hl : ∫⁻ z : ℂ, ENNReal.ofReal (2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2) =
      ENNReal.ofReal (2 * π) := by
    rw [Complex.lintegral_ofReal_comp_norm
      (g := fun r => 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2) ^ 2) (by fun_prop)]
    simp_rw [← mul_div_assoc, ← mul_assoc, mul_comm _ (2 : ℝ)]
    rw [lintegral_Ioi_two_mul_log_div_one_add_sq_sq, mul_one]
  obtain ⟨hi2, hv2⟩ := integrable_and_integral_eq_of_lintegral_ofReal
    (f := fun z : ℂ => 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2) (by fun_prop)
    (fun z => by
      have hl : 0 ≤ Real.log (1 + ‖z‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
      positivity) hπ hl
  have he : (fun z : ℂ => 2 / (1 + ‖z‖ ^ 2) ^ 2 * (1 - Real.log (1 + ‖z‖ ^ 2))) =
      fun z : ℂ => 2 / (1 + ‖z‖ ^ 2) ^ 2 - 2 * Real.log (1 + ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 2 := by
    funext z
    have : (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [he]
  refine ⟨hi1.sub hi2, ?_⟩
  rw [integral_sub hi1 hi2, hv1, hv2, sub_self]

/-- The function `2 / (1 + |z|²)² (1 - log (1 + |z|²))` is integrable on the plane. -/
theorem Complex.integrable_two_div_one_add_normSq_sq_mul_one_sub_log :
    Integrable fun z : ℂ => 2 / (1 + ‖z‖ ^ 2) ^ 2 * (1 - Real.log (1 + ‖z‖ ^ 2)) :=
  Complex.integrable_and_integral_two_div_one_add_normSq_sq_mul_one_sub_log.1

/-- For the Fubini-Study area `2 / (1 + |z|²)²` of the plane, the function `1 - log (1 + |z|²)`
has mean zero: `∫_ℂ 2 / (1 + |z|²)² (1 - log (1 + |z|²)) = 0`. -/
theorem Complex.integral_two_div_one_add_normSq_sq_mul_one_sub_log :
    ∫ z : ℂ, 2 / (1 + ‖z‖ ^ 2) ^ 2 * (1 - Real.log (1 + ‖z‖ ^ 2)) = 0 :=
  Complex.integrable_and_integral_two_div_one_add_normSq_sq_mul_one_sub_log.2
