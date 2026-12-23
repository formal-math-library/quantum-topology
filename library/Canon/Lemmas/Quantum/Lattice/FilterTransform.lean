/-
The transform of the tail function of a weight.
-/
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The transform of the tail function of a weight

The difference of the tail function of a weight and its translate by `h` is the convolution of the
weight with an indicator, up to that indicator. The first has transform zero outside the band, so
the tail function has there the transform `i / ω`; the weight may be neither even nor have a first
moment.

* `Quantum.SpectralFlow.IsWeight.integral_neg_filter_mul_exp`
-/

open MeasureTheory Set Real
open scoped Convolution

namespace Quantum.SpectralFlow

variable {γ : ℝ} {w : ℝ → ℝ}

/-- Minus the tail function of a weight has the transform `-i / ω` outside the band, wherever
the tail function is integrable. -/
theorem IsWeight.integral_neg_filter_mul_exp (hw : IsWeight γ w) (hint : Integrable (filter w))
    {ω : ℝ} (hω : γ ≤ |ω|) (hω0 : ω ≠ 0) :
    ∫ t, ((-filter w t : ℝ) : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω := by
  set c : ℂ := Complex.I * ω with hc
  set h : ℝ := π / |ω| with hh
  have hpos : 0 < h := by positivity
  have hc0 : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω0)
  set e : ℝ → ℂ := fun t => Complex.exp (c * t) with he
  have hec : Continuous e := by fun_prop
  have hbdd : ∀ t, ‖e t‖ ≤ 1 := fun t => le_of_eq <| by simp [he, hc, Complex.norm_exp]
  have heh : e (-h) = -1 := by
    rcases abs_choice ω with habs | habs
    · rw [← Complex.exp_pi_mul_I, ← mul_right_inj' (Complex.exp_ne_zero (π * Complex.I)),
        he, ← Complex.exp_add, ← Complex.exp_add]
      rw [show (π : ℂ) * Complex.I + c * ((-h : ℝ) : ℂ) = 0 by
        rw [hc, hh, habs]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hω0]; ring]
      rw [Complex.exp_zero, ← two_mul, ← mul_assoc, Complex.exp_two_pi_mul_I]
    · rw [← Complex.exp_pi_mul_I, he]
      refine congrArg Complex.exp ?_
      rw [hc, hh, habs]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hω0]
  have hwe : Integrable fun t => (w t : ℂ) * e t :=
    hw.integrable.ofReal.mul_bdd hec.aestronglyMeasurable (.of_forall hbdd)
  have hhat : ∫ t, (w t : ℂ) * e t = 0 := by
    refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_))
      (hw.fourier_eq_zero (-ω) (by rwa [abs_neg]))
    simp [he, hc]
  set g : ℝ → ℂ := (Ico (-h) 0).indicator e with hg
  have hgint : Integrable g := (integrable_indicator_iff measurableSet_Ico).2
    (hec.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hgval : ∫ t, g t = 2 / c := by
    rw [hg, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), he, integral_exp_mul_complex hc0]
    rw [show Complex.exp (c * ((-h : ℝ) : ℂ)) = -1 from heh]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    norm_num
  -- the tail integral differs from the tail function by a step
  have htail : ∀ t, ∫ u in Ioi t, w u = filter w t + (Iio 0).indicator 1 t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [filter, if_pos ht, indicator_of_notMem (show t ∉ Iio (0 : ℝ) from not_lt.2 ht), add_zero]
    · rw [filter, if_neg ht.not_ge, indicator_of_mem (mem_Iio.2 ht), Pi.one_apply,
        ← hw.integral_eq_one, ← intervalIntegral.integral_Iic_add_Ioi (b := t)
        hw.integrable.integrableOn hw.integrable.integrableOn]
      ring
  have hconv : ∀ t, ((fun t => (w t : ℂ) * e t) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) t =
      e t * ((filter w t - filter w (t + h) : ℝ) : ℂ) + g t := by
    intro t
    have hfun : (fun u => (w u : ℂ) * e u * g (t - u)) =
        (Ioc t (t + h)).indicator fun u => e t * (w u : ℂ) := by
      funext u
      by_cases hu : u ∈ Ioc t (t + h)
      · rw [hg, indicator_of_mem hu, indicator_of_mem (show t - u ∈ Ico (-h) 0 from
          ⟨by linarith [hu.2], by linarith [hu.1]⟩), he, mul_assoc, ← Complex.exp_add,
          mul_comm (w u : ℂ)]
        push_cast
        ring_nf
      · rw [hg, indicator_of_notMem hu, indicator_of_notMem (show t - u ∉ Ico (-h) 0 from
          fun h' => hu ⟨by linarith [h'.2], by linarith [h'.1]⟩), mul_zero]
    have hstep : g t = e t * (((Iio (0 : ℝ)).indicator 1 t -
        (Iio (0 : ℝ)).indicator 1 (t + h) : ℝ) : ℂ) := by
      rw [hg]
      simp only [indicator_apply, mem_Ico, mem_Iio, Pi.one_apply]
      split_ifs <;> first | (exfalso; grind) | simp
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    rw [hfun, integral_indicator measurableSet_Ioc, integral_const_mul, integral_complex_ofReal,
      hstep, ← mul_add, ← Complex.ofReal_add,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_Ioi_sub_Ioi hw.integrable.integrableOn
        (le_add_of_nonneg_right hpos.le), htail t, htail (t + h)]
    congr 2
    ring
  set F : ℝ → ℂ := fun t => e t * ((filter w t : ℝ) : ℂ) with hFdef
  have hF : Integrable F := hint.ofReal.bdd_mul hec.aestronglyMeasurable (.of_forall hbdd)
  have hdiff : ∀ t, e t * ((filter w t - filter w (t + h) : ℝ) : ℂ) = F t + F (t + h) := by
    intro t
    have hmul : e (t + h) * e (-h) = e t := by
      rw [he, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [heh, mul_neg_one] at hmul
    simp only [hFdef, Complex.ofReal_sub, ← hmul]
    ring
  have hFh : Integrable fun t => F (t + h) := hF.comp_add_right h
  have hkey := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hwe hgint
  rw [hhat, map_zero, zero_apply] at hkey
  simp only [hconv, hdiff] at hkey
  rw [integral_add (f := fun t => F t + F (t + h)) (hF.add hFh) hgint, integral_add hF hFh, integral_add_right_eq_self F h,
    hgval] at hkey
  calc ∫ t, ((-filter w t : ℝ) : ℂ) * Complex.exp (c * t)
      = -∫ t, F t := by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [hFdef, he, Complex.ofReal_neg]
        ring
    _ = 1 / c := by linear_combination (-1 / 2 : ℂ) * hkey
    _ = -Complex.I / ω := by
        rw [hc, one_div, mul_inv, Complex.inv_I, neg_mul, neg_div, div_eq_mul_inv]

end Quantum.SpectralFlow
