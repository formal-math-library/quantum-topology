/-
Short circles for a density of bounded square integral.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Circles of small length for a density with bounded area

By polar coordinates and the inequality of Cauchy and Schwarz, among the circles about a point
with radii between `r` and `R` there is one whose length `L` for a continuous density satisfies
`L² log (R / r) ≤ 2π E`, where `E` bounds the integral of the square of the density.

## Main results

* `MeasurableRiemann.exists_circle_length_le`: the short circle.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace MeasurableRiemann

/-- The square of an integral over an interval is at most the length times the integral of the
square. -/
theorem sq_intervalIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  set m := (∫ t in a..b, g t) / (b - a)
  have h0 : 0 ≤ ∫ t in a..b, (g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ => sq_nonneg _
  have hab' : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have he : ∫ t in a..b, (g t - m) ^ 2 =
      (∫ t in a..b, g t ^ 2) - 2 * m * (∫ t in a..b, g t) + (b - a) * m ^ 2 := by
    have hfun : ∀ t, (g t - m) ^ 2 = (g t ^ 2 - 2 * m * g t) + m ^ 2 := fun t => by ring
    simp only [hfun]
    rw [intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_sub ((Continuous.intervalIntegrable (by fun_prop)) _ _)
        ((Continuous.intervalIntegrable (by fun_prop)) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
  have hm : m * (b - a) = ∫ t in a..b, g t := div_mul_cancel₀ _ hab'
  nlinarith [mul_nonneg (sub_pos.2 hab).le h0]

/-- The integral of a density squared over an annulus in polar coordinates is at most the whole
integral. -/
theorem lintegral_annulus_le {ρ : ℂ → ℝ} (z₀ : ℂ) {r R : ℝ} (hr : 0 ≤ r) :
    ∫⁻ p in Ioo r R ×ˢ Ioo (-π) π, ENNReal.ofReal (p.1 * ρ (circleMap z₀ p.1 p.2) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (ρ z ^ 2) := by
  have h := Complex.lintegral_comp_polarCoord_symm fun w => ENNReal.ofReal (ρ (z₀ + w) ^ 2)
  rw [lintegral_add_left_eq_self (fun z => ENNReal.ofReal (ρ z ^ 2)) z₀] at h
  rw [← h]
  refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    fun p hp => ?_)) (lintegral_mono_set (prod_mono (Ioo_subset_Ioi_self.trans ?_) Subset.rfl))
  · have hp0 : 0 ≤ p.1 := hr.trans hp.1.1.le
    have hc : z₀ + Complex.polarCoord.symm p = circleMap z₀ p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    simp only [smul_eq_mul, hc, ← ENNReal.ofReal_mul hp0]
  · exact Ioi_subset_Ioi hr

/-- **The short circle.** -/
theorem exists_circle_length_le {ρ : ℂ → ℝ} (hρ : Continuous ρ) (z₀ : ℂ) {r R E : ℝ} (hr : 0 < r)
    (hrR : r < R) (hE0 : 0 ≤ E) (hE : ∫⁻ z, ENNReal.ofReal (ρ z ^ 2) ≤ ENNReal.ofReal E) :
    ∃ s ∈ Icc r R, (∫ θ in (-π)..π, ρ (circleMap z₀ s θ) * s) ^ 2 * Real.log (R / r) ≤
      2 * π * E := by
  have hcirc : Continuous fun p : ℝ × ℝ => p.1 * ρ (circleMap z₀ p.1 p.2) ^ 2 := by
    unfold circleMap
    fun_prop
  set D : ℝ → ℝ := fun s => ∫ θ in (-π)..π, s * ρ (circleMap z₀ s θ) ^ 2
  have hπ : -π < π := by linarith [Real.pi_pos]
  have hD : Continuous D := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s θ => s * ρ (circleMap z₀ s θ) ^ 2) hcirc (-π) π
  have hDE : ∫ s in r..R, D s ≤ E := by
    have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * ρ (circleMap z₀ p.1 p.2) ^ 2)
        (Ioo r R ×ˢ Ioo (-π) π) :=
      (hcirc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have h0 : 0 ≤ᵐ[volume.restrict (Ioo r R ×ˢ Ioo (-π) π)]
        fun p => p.1 * ρ (circleMap z₀ p.1 p.2) ^ 2 :=
      (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 <| .of_forall fun p hp =>
        mul_nonneg (hr.trans hp.1.1).le (sq_nonneg _)
    have h := (lintegral_annulus_le (ρ := ρ) z₀ (R := R) hr.le).trans hE
    rw [← ofReal_integral_eq_lintegral_ofReal hi h0, ENNReal.ofReal_le_ofReal_iff hE0,
      Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])] at h
    refine le_trans (le_of_eq ?_) h
    rw [intervalIntegral.integral_of_le hrR.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    simp only [D, intervalIntegral.integral_of_le hπ.le, integral_Ioc_eq_integral_Ioo]
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  by_contra! hall
  set c := E / Real.log (R / r)
  have hDs : ∀ s ∈ Icc r R, c * s⁻¹ < D s := fun s hs => by
    have hs0 : 0 < s := hr.trans_le hs.1
    have hcs := sq_intervalIntegral_le hπ
      (g := fun θ => ρ (circleMap z₀ s θ) * s) (by unfold circleMap; fun_prop)
    have he : ∫ θ in (-π)..π, (ρ (circleMap z₀ s θ) * s) ^ 2 = s * D s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with θ
      ring
    have h2 : 2 * π * E < 2 * π * (s * D s) * Real.log (R / r) := by
      refine (hall s hs).trans_le (mul_le_mul_of_nonneg_right ?_ hlog.le)
      rw [he] at hcs
      linarith [hcs]
    rw [mul_assoc (2 * π), mul_lt_mul_iff_right₀ (by positivity)] at h2
    rw [← div_eq_mul_inv, div_lt_iff₀ hs0, div_lt_iff₀ hlog]
    linarith
  have hlt : ∫ s in r..R, c * s⁻¹ < ∫ s in r..R, D s := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hrR
      (continuousOn_const.mul (continuousOn_inv₀.mono fun s hs => (hr.trans_le hs.1).ne'))
      hD.continuousOn (fun s hs => (hDs s (Ioc_subset_Icc_self hs)).le)
      ⟨r, left_mem_Icc.2 hrR.le, hDs r (left_mem_Icc.2 hrR.le)⟩
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr (hr.trans hrR),
    div_mul_cancel₀ _ hlog.ne'] at hlt
  linarith

end MeasurableRiemann
