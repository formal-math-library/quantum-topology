/-
Absolutely convergent real Fourier series of functions supported in the unit cube.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Canon.Lemmas.Analysis.EllipticTorus.PeriodicSeries

/-!
# Real Fourier series in the unit cube

A smooth real function supported in the open unit cube is there the sum of an absolutely
convergent series in cosines and sines, whose coefficients are integrals against them.

## Main definitions

* `StatementNotions.BVBFV.trig`: the cosines and sines.

## Main results

* `StatementNotions.BVBFV.summable_integral_trig_mul`: the coefficients are summable.
* `StatementNotions.BVBFV.hasSum_trig`: **the series.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace StatementNotions.BVBFV

variable {ι : Type} [Fintype ι]

/-- The functions `cos (2 π k · x)` and `sin (2 π k · x)`. -/
def trig (e : (ι → ℤ) × Bool) (x : ι → ℝ) : ℝ :=
  if e.2 then (character e.1 x).re else (character e.1 x).im

/-- They are bounded by one. -/
theorem abs_trig_le (e : (ι → ℤ) × Bool) (x : ι → ℝ) : |trig e x| ≤ 1 := by
  rw [trig]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans_eq (norm_character _ _)
  · exact (Complex.abs_im_le_norm _).trans_eq (norm_character _ _)

/-- They are smooth. -/
theorem contDiff_trig (e : (ι → ℤ) × Bool) : ContDiff ℝ ∞ (trig e) := by
  obtain ⟨k, _ | _⟩ := e
  · exact Complex.imCLM.contDiff.comp (contDiff_character k)
  · exact Complex.reCLM.contDiff.comp (contDiff_character k)

variable {f : (ι → ℝ) → ℝ} (hf : tsupport f ⊆ openCube ι) (hd : ContDiff ℝ ∞ f)

include hf hd

/-- The products with the cosines and sines are integrable. -/
theorem integrable_trig_mul (e : (ι → ℤ) × Bool) : Integrable fun x => trig e x * f x := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport f)
    (hf.trans fun y hy => ⟨fun j => (hy j (mem_univ j)).1.le, fun j => (hy j (mem_univ j)).2.le⟩ :
      tsupport f ⊆ Icc 0 1)
  exact ((contDiff_trig e).continuous.mul hd.continuous).integrable_of_hasCompactSupport
    hc.mul_left

/-- The real and imaginary parts of the complex coefficients. -/
theorem coeff_periodize_ofReal (k : ι → ℤ) :
    coeff (periodize fun x => (f x : ℂ)) k =
      ((∫ x, trig (k, true) x * f x : ℝ) : ℂ) -
        ((∫ x, trig (k, false) x * f x : ℝ) : ℂ) * Complex.I := by
  rw [coeff_periodize_eq_integral (f := fun x => (f x : ℂ))
      ((tsupport_comp_subset Complex.ofReal_zero f).trans hf),
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub
      (integrable_trig_mul hf hd _).ofReal ((integrable_trig_mul hf hd _).ofReal.mul_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h : character (-k) x = (starRingEnd ℂ) (character k x) := by
    rw [← Complex.inv_eq_conj (norm_character k x)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← character_add, neg_add_cancel, character_zero]
  simp only [h, smul_eq_mul, trig, if_true, Bool.false_eq_true, if_false]
  refine Complex.ext ?_ ?_ <;> simp

/-- **The coefficients are summable.** -/
theorem summable_integral_trig_mul : Summable fun e => |∫ x, trig e x * f x| := by
  have hF : tsupport (fun x => (f x : ℂ)) ⊆ openCube ι :=
    (tsupport_comp_subset Complex.ofReal_zero f).trans hf
  have hs := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0
    (isPeriodic_periodize fun x => (f x : ℂ))
    (contDiff_periodize hF (Complex.ofRealCLM.contDiff.comp hd)))
  refine (summable_prod_of_nonneg fun e => abs_nonneg _).2 ⟨fun k => .of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun b => abs_nonneg _) (fun k => ?_)
    (hs.mul_left 2)
  rw [tsum_fintype, Fintype.sum_bool, two_mul, coeff_periodize_ofReal hf hd k]
  refine add_le_add ?_ ?_
  · refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    simp
  · refine le_of_eq_of_le ?_ (Complex.abs_im_le_norm _)
    simp

/-- **The series.** -/
theorem hasSum_trig {x : ι → ℝ} (hx : x ∈ openCube ι) :
    HasSum (fun e => (∫ y, trig e y * f y) * trig e x) (f x) := by
  have hF : tsupport (fun x => (f x : ℂ)) ⊆ openCube ι :=
    (tsupport_comp_subset Complex.ofReal_zero f).trans hf
  have hp := isPeriodic_periodize fun x => (f x : ℂ)
  have hpd := contDiff_periodize hF (Complex.ofRealCLM.contDiff.comp hd)
  have hs := summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 hp hpd)
  have h1 : Summable fun e => (∫ y, trig e y * f y) * trig e x :=
    Summable.of_norm_bounded (summable_integral_trig_mul hf hd) fun e => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_trig_le e x)
  have h2 : HasSum (fun k => (character k x • coeff (periodize fun x => (f x : ℂ)) k).re)
      (f x) := by
    have h := (Summable.of_norm (f := fun k => character k x •
      coeff (periodize fun x => (f x : ℂ)) k) (hs.congr fun n => by simp)).hasSum
    rw [tsum_character_smul_coeff hp hpd.continuous hs x, periodize_of_mem_openCube _ hx] at h
    exact Complex.hasSum_re h
  have h3 := h1.hasSum.prod_fiberwise fun k => hasSum_fintype _
  convert h1.hasSum
  refine h2.unique (h3.congr_fun fun k => ?_)
  rw [Fintype.sum_bool, coeff_periodize_ofReal hf hd k]
  simp [trig]
  ring

end StatementNotions.BVBFV
