/-
The height of the strips behind the pages, and its integral.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm

/-!
# The height of the strips, and its integral

The one-forms that vanish on the surface of a curve from an edge to a handle contain a function that
falls from the pages to the handle. It is an integral of the height of the strips.

## Main results

* `SeibergWitten.HeegaardPlug.hasDerivAt_collarWeight`: the derivative of this function.
* `SeibergWitten.HeegaardPlug.collarWeight_eq`: the function in the neck.
-/

open MeasureTheory Set

namespace SeibergWitten.HeegaardPlug

variable {B μ d D t r : ℝ} {S h : ℝ → ℝ}

/-- Behind the pages the height is not changed. -/
theorem collarHeight_eq (hμ : 0 < μ) (ht : μ / 16 ≤ t) : collarHeight μ h t = h t := by
  rw [collarHeight, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  rw [le_sub_iff_add_le, le_div_iff₀ hμ]
  linarith

/-- The height is continuous. -/
theorem continuous_collarHeight (hh : Continuous h) : Continuous (collarHeight μ h) := by
  have h1 := Real.smoothTransition.continuous
  unfold collarHeight
  fun_prop

/-- **The derivative of the function** that falls from the pages to the handle. -/
theorem hasDerivAt_collarWeight (hh : Continuous h) :
    HasDerivAt (collarWeight B μ d D h) (-(B * (neckCut μ d D t * collarHeight μ h t))) t := by
  have h1 : Continuous fun r => neckCut μ d D r * collarHeight μ h r :=
    contDiff_neckCut.continuous.mul (continuous_collarHeight hh)
  rw [← mul_neg]
  exact (intervalIntegral.integral_hasDerivAt_left (h1.intervalIntegrable _ _)
    (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).const_mul B

/-- **The function in the neck.** -/
theorem collarWeight_eq (hμ : 0 < μ) (ht : μ / 16 ≤ t) (htD : t ≤ D) :
    collarWeight B μ d D (neckHeight S μ D) t = B * (μ ^ 3 * neckArea S d ((D - t) / μ)) := by
  rw [← integral_neckHeight hμ, collarWeight]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le htD] at hr
  simp only [collarHeight_eq hμ (ht.trans hr.1)]

/-- Near the handle the integral is at most the factor times the distance. -/
theorem neckArea_mem_Icc (hd : 2 < d) (hS : ∀ r ≤ d, S r = 1) (hr : r ∈ Icc 0 d) :
    neckArea S d r ∈ Icc 0 (r * neckFade d r) := by
  have h1 : neckArea S d r = ∫ x in 0..r, neckFade d x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hr.1] at hx
    simp only [hS x (hx.2.trans hr.2), one_pow, mul_one]
  have h2 (a b : ℝ) : IntervalIntegrable (neckFade d) volume a b :=
    (contDiff_neckFade d).continuous.intervalIntegrable a b
  rw [h1]
  refine ⟨intervalIntegral.integral_nonneg hr.1 fun x _ => (neckFade_mem_Icc d x).1, ?_⟩
  have h3 := intervalIntegral.integral_mono_on hr.1 (h2 0 r) intervalIntegrable_const
    fun x hx => show neckFade d x ≤ neckFade d r from Real.smoothTransition.monotone (by
      have := hx.2
      have h4 : 0 < d - 2 := by linarith
      gcongr)
  simpa using h3

end SeibergWitten.HeegaardPlug
