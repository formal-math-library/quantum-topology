/-
Homogeneous densities against normalisations of the rays.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.Coefficient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The window as a normalisation of the rays

A density that follows the dilations of a space like a form of top degree, times a function of
integral one on almost every ray for `dr / r`, has the integral of the density over any set that
meets almost every ray in a piece of measure one.  The window of screens is such a set.

## Main results

* `Manifold3.KKT.integral_mul_eq_setIntegral_of_homogeneous`
* `Manifold3.KKT.ae_injective_screenOf`
* `Manifold3.KKT.integral_ray_screenWindow`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module
open scoped Topology

noncomputable section

namespace Manifold3.KKT

/-- **The integral against a normalisation of the rays is the integral over a window.** -/
theorem integral_mul_eq_setIntegral_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {g b : E → ℝ} {S : Set E}
    (hg : ∀ r : ℝ, 0 < r → ∀ x, r ^ finrank ℝ E * g (r • x) = g x)
    (hgm : AEStronglyMeasurable g μ) (hb : Measurable b) (hS : MeasurableSet S)
    (hb1 : ∀ᵐ x ∂μ, ∫ r in Ioi (0 : ℝ), r⁻¹ * b (r⁻¹ • x) = 1)
    (hS1 : ∀ᵐ x ∂μ, ∫ r in Ioi (0 : ℝ), r⁻¹ * S.indicator 1 (r • x) = 1)
    (hi : Integrable (fun x => g x * b x) μ) :
    IntegrableOn g S μ ∧ ∫ x, g x * b x ∂μ = ∫ x in S, g x ∂μ := by
  set n := finrank ℝ E
  set ν : Measure ℝ := volume.restrict (Ioi 0)
  set w : E → ℝ := S.indicator 1 with hw
  have hwm : Measurable w := measurable_const.indicator hS
  have hw0 : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  set H : ℝ → E → ℝ := fun r x => g x * b x * (r⁻¹ * w (r • x)) with hH
  set K : ℝ → E → ℝ := fun r x => g x * (r⁻¹ * b (r⁻¹ • x)) * w x with hK
  have hpos : ∀ᵐ r ∂ν, 0 < r := ae_restrict_mem measurableSet_Ioi
  have hHm : AEStronglyMeasurable (Function.uncurry H) (ν.prod μ) :=
    hi.1.comp_snd.mul (measurable_fst.inv.mul
      (hwm.comp (measurable_fst.smul measurable_snd))).aestronglyMeasurable
  have hKm : AEStronglyMeasurable (Function.uncurry K) (ν.prod μ) :=
    (hgm.comp_snd.mul (measurable_fst.inv.mul
      (hb.comp (measurable_fst.inv.smul measurable_snd))).aestronglyMeasurable).mul
        (hwm.comp measurable_snd).aestronglyMeasurable
  have hnorm : ∀ᵐ x ∂μ, ∫ r, ‖H r x‖ ∂ν = ‖g x * b x‖ := hS1.mono fun x hx => by
    rw [integral_congr_ae (g := fun r => ‖g x * b x‖ * (r⁻¹ * w (r • x)))
      (hpos.mono fun r hr => ?_), integral_const_mul, hx, mul_one]
    simp only [hH, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), Real.norm_of_nonneg (hw0 _)]
  have hHi : Integrable (Function.uncurry H) (ν.prod μ) :=
    (integrable_prod_iff' hHm).2 ⟨hS1.mono fun x hx =>
      (Integrable.of_integral_ne_zero (by rw [hx]; exact one_ne_zero)).const_mul (g x * b x),
      hi.norm.congr (hnorm.mono fun x hx => hx.symm)⟩
  -- at each parameter the two integrands differ by a dilation
  have hKH : ∀ r, 0 < r → ∀ x, K r x = (r ^ n)⁻¹ * H r (r⁻¹ • x) := fun r hr x => by
    have h := hg r⁻¹ (inv_pos.2 hr) x
    rw [inv_pow] at h
    simp only [hH, hK, smul_inv_smul₀ hr.ne', ← h]
    ring
  have hint : ∀ᵐ r ∂ν, Integrable (K r) μ ∧ ∫ x, K r x ∂μ = ∫ x, H r x ∂μ ∧
      ∫ x, ‖K r x‖ ∂μ = ∫ x, ‖H r x‖ ∂μ := by
    filter_upwards [hpos, hHi.prod_right_ae] with r hr hHr
    have hc : ∀ F : E → ℝ, (r ^ n)⁻¹ * ∫ x, F (r⁻¹ • x) ∂μ = ∫ x, F x ∂μ := fun F => by
      rw [Measure.integral_comp_smul, smul_eq_mul, inv_pow, inv_inv,
        abs_of_pos (pow_pos hr n), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
    refine ⟨((hHr.comp_smul (inv_ne_zero hr.ne')).const_mul _).congr
      (Eventually.of_forall fun x => (hKH r hr x).symm), ?_, ?_⟩
    · simp only [hKH r hr, integral_const_mul]
      exact hc (H r)
    · simp only [hKH r hr, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hr.le,
        integral_const_mul]
      exact hc fun x => ‖H r x‖
  have hKi : Integrable (Function.uncurry K) (ν.prod μ) :=
    (integrable_prod_iff hKm).2 ⟨hint.mono fun r h => h.1,
      hHi.integral_norm_prod_left.congr (hint.mono fun r h => h.2.2.symm)⟩
  have hray : ∀ᵐ x ∂μ, ∫ r, K r x ∂ν = S.indicator g x := hb1.mono fun x hx => by
    simp only [hK, integral_mul_const, integral_const_mul]
    rw [hx, mul_one, hw]
    by_cases h : x ∈ S <;> simp [h]
  refine ⟨(integrable_indicator_iff hS).1 (hKi.integral_prod_right.congr hray), ?_⟩
  rw [← integral_indicator hS, ← integral_congr_ae hray, ← integral_integral_swap hKi,
    integral_congr_ae (hint.mono fun r h => h.2.1), integral_integral_swap hHi]
  refine integral_congr_ae (hS1.mono fun x hx => ?_)
  simp only [hH, integral_const_mul, hx, mul_one]

variable {V : Type*} [Fintype V] [DecidableEq V] (a : V)

omit [Fintype V] in
theorem screenOf_smul (r : ℝ) (x : {v // v ≠ a} → R3) :
    screenOf a (r • x) = r • screenOf a x := by
  funext v
  by_cases h : v = a <;> simp [screenOf, h]

/-- Almost all screens have distinct points. -/
theorem ae_injective_screenOf :
    ∀ᵐ x : {v // v ≠ a} → R3, Function.Injective (screenOf a x) := by
  have h : ∀ v w : V, v ≠ w → ∀ᵐ x : {v // v ≠ a} → R3, screenOf a x v ≠ screenOf a x w := by
    intro v w hvw
    let φ : ({v // v ≠ a} → R3) →ₗ[ℝ] R3 :=
      (if h : v = a then 0 else LinearMap.proj ⟨v, h⟩) -
        if h : w = a then 0 else LinearMap.proj ⟨w, h⟩
    have hφ : ∀ x, φ x = screenOf a x v - screenOf a x w := fun x => by
      by_cases hv : v = a <;> by_cases hw : w = a <;> simp [φ, screenOf, hv, hw]
    rw [ae_iff]
    have e : {x : {v // v ≠ a} → R3 | ¬screenOf a x v ≠ screenOf a x w} = LinearMap.ker φ := by
      ext x
      simp [hφ, sub_eq_zero]
    rw [e]
    refine Measure.addHaar_submodule volume _ fun htop => ?_
    have hzero : ∀ x, φ x = 0 := fun x => LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) x
    obtain ⟨u, hu⟩ : ∃ u : {v // v ≠ a}, u.1 = v ∨ u.1 = w := by
      by_cases hv : v = a
      · exact ⟨⟨w, fun hw => hvw (hv.trans hw.symm)⟩, Or.inr rfl⟩
      · exact ⟨⟨v, hv⟩, Or.inl rfl⟩
    have h1 := hzero (Pi.single u (EuclideanSpace.single 0 1))
    have hs : ∀ b, screenOf a (Pi.single u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) b =
        if b = u.1 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ) else 0 := fun b => by
      by_cases hb : b = a
      · simp [screenOf, hb, Ne.symm u.2]
      · by_cases hbu : b = u.1
        · simp [screenOf, hbu, u.2]
        · simp [screenOf, hb, hbu, Subtype.ext_iff]
    rw [hφ, hs, hs] at h1
    rcases hu with hu | hu <;> subst hu <;> simp [hvw, Ne.symm hvw] at h1
  have hall := eventually_all.2 fun v => eventually_all.2 fun w =>
    (eventually_imp_distrib_left).2 (h v w)
  exact hall.mono fun x hx v w e => by_contra fun hne => hx v w hne e

/-- The window meets the ray of a screen with distinct points in a piece of measure one for
`dr / r`. -/
theorem integral_ray_screenWindow [Nontrivial V] {x : {v // v ≠ a} → R3}
    (hx : Function.Injective (screenOf a x)) :
    ∫ r in Ioi (0 : ℝ), r⁻¹ * (screenWindow a).indicator 1 (r • x) = 1 := by
  have hsum : 0 < ∑ v, ‖screenOf a x v‖ ^ 2 := by
    obtain ⟨v, hv⟩ := exists_ne a
    refine Finset.sum_pos' (fun w _ => sq_nonneg _) ⟨v, Finset.mem_univ v, ?_⟩
    have : screenOf a x v ≠ 0 := fun h => hv (hx (h.trans (screenOf_anchor a x).symm))
    positivity
  set c := screenGauge (screenOf a x) with hc
  have hgauge : ∀ r, 0 < r → screenGauge (screenOf a (r • x)) = Real.log r + c := fun r hr => by
    have e : ∑ v, ‖screenOf a (r • x) v‖ ^ 2 = r ^ 2 * ∑ v, ‖screenOf a x v‖ ^ 2 := by
      rw [screenOf_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by
        simp [norm_smul, abs_of_pos hr, mul_pow]
    rw [hc, screenGauge, screenGauge, e, Real.log_mul (by positivity) hsum.ne', Real.log_pow]
    push_cast
    ring
  set α := Real.exp (-c)
  set β := Real.exp (1 - c)
  have hiff : ∀ r, 0 < r → (r • x ∈ screenWindow a ↔ r ∈ Ioo α β) := fun r hr => by
    show (Function.Injective (screenOf a (r • x)) ∧
      screenGauge (screenOf a (r • x)) ∈ Ioo 0 1) ↔ _
    have hinj : Function.Injective (screenOf a (r • x)) := by
      rw [screenOf_smul]
      exact fun v w e => hx (smul_right_injective R3 hr.ne' e)
    rw [and_iff_right hinj, hgauge r hr]
    simp only [mem_Ioo, α, β, ← Real.lt_log_iff_exp_lt hr, ← Real.log_lt_iff_lt_exp hr]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [setIntegral_congr_fun (g := (Ioo α β).indicator fun r => r⁻¹) measurableSet_Ioi
    fun r hr => ?_]
  · rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right
        (show Ioo α β ⊆ Ioi (0 : ℝ) from fun r hr => (Real.exp_pos _).trans hr.1),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.exp_le_exp.2 (by linarith)),
      integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_sub, Real.log_exp]
    ring
  · show r⁻¹ * _ = _
    by_cases h : r • x ∈ screenWindow a
    · rw [indicator_of_mem h, indicator_of_mem ((hiff r hr).1 h), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hiff r hr).2 h')), mul_zero]

end Manifold3.KKT

end
