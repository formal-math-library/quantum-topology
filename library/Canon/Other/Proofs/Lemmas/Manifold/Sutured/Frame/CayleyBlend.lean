import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Maps to the circle read on the line

The circle less one is the line by the Cayley transform, and the circle itself near one by a second
such chart. So maps to the circle that miss one are blended by blending their values on the line.

## Main definitions

* `Canon.cayleyChart`: the chart of the circle at one;
* `Canon.cayleyBlend`: a map to the circle blended with the chart.
-/

noncomputable section

open Complex
open scoped ContDiff ComplexConjugate

namespace Canon

/-- The chart of the circle at one: at `t` the point `(1 + t i) / (1 - t i)`. -/
def cayleyChart (t : ℝ) : ℂ := (1 + t * I) / (1 - t * I)

/-- The value on the line of a point of the circle other than one. -/
def cayleyLine (z : ℂ) : ℂ := I * (z + 1) / (z - 1)

/-- The point of the circle at the value `(1 - a) u + a / t`, where `u` is that of `z`. -/
def cayleyBlend (a t : ℝ) (z : ℂ) : ℂ :=
  ((1 - a) * cayleyLine z + a / t + I) / ((1 - a) * cayleyLine z + a / t - I)

theorem one_sub_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - t * I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem contDiff_cayleyChart : ContDiff ℝ ∞ cayleyChart := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) * I :=
    (ofRealCLM.contDiff (n := ∞)).mul contDiff_const
  simpa only [cayleyChart, div_eq_mul_inv] using!
    (contDiff_const.add h).mul ((contDiff_const.sub h).inv one_sub_mul_I_ne_zero)

theorem norm_cayleyChart (t : ℝ) : ‖cayleyChart t‖ = 1 := by
  have h : (1 : ℂ) + t * I = conj (1 - t * I) := by simp
  rw [cayleyChart, norm_div, h, RCLike.norm_conj, div_self]
  exact norm_ne_zero_iff.2 (one_sub_mul_I_ne_zero t)

theorem cayleyChart_eq_one_iff {t : ℝ} : cayleyChart t = 1 ↔ t = 0 := by
  rw [cayleyChart, div_eq_one_iff_eq (one_sub_mul_I_ne_zero t)]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := congrArg Complex.im h
  simp at this
  linarith

theorem hasDerivAt_im_cayleyChart :
    HasDerivAt (fun t => (cayleyChart t).im) 2 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const I
  have hd : HasDerivAt cayleyChart (2 * I) 0 := by
    refine ((HasDerivAt.fun_mul (h.const_add 1)
      (HasDerivAt.fun_inv (h.const_sub 1) (one_sub_mul_I_ne_zero 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => div_eq_mul_inv _ _)).congr_deriv ?_
    simp
    ring
  exact (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv (by simp)

/-- The value on the line of a point of the circle is real. -/
theorem im_cayleyLine {z : ℂ} (hz : ‖z‖ = 1) : (cayleyLine z).im = 0 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  rw [cayleyLine, mul_div_assoc, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re]
  simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, add_zero, sub_zero]
  rw [← add_div, show (z.re + 1) * (z.re - 1) + z.im * z.im = 0 by linear_combination h, zero_div]

/-- On the circle less one the blend stays there. -/
theorem norm_cayleyBlend {a t : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    (‖cayleyBlend a t z‖ = 1 ∧ cayleyBlend a t z ≠ 1) ∧
      (1 - (a : ℂ)) * cayleyLine z + a / t ≠ I := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 - (a : ℂ)) * cayleyLine z + a / t = r :=
    ⟨(1 - a) * (cayleyLine z).re + a / t, by
      rw [show cayleyLine z = ((cayleyLine z).re : ℂ) from
        Complex.ext (by simp) (by simp [im_cayleyLine hz])]
      simp⟩
  have h0 : (r : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hI : (r : ℂ) + I = conj ((r : ℂ) - I) := by simp
  unfold cayleyBlend
  rw [hr]
  refine ⟨⟨?_, fun h => ?_⟩, sub_ne_zero.1 h0⟩
  · rw [norm_div, hI, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h0)]
  · rw [div_eq_one_iff_eq h0] at h
    have := congrArg Complex.im h
    norm_num at this

theorem cayleyBlend_zero {t : ℝ} {z : ℂ} (hz : z ≠ 1) : cayleyBlend 0 t z = z := by
  have h1 : z - 1 ≠ 0 := sub_ne_zero.2 hz
  simp only [cayleyBlend, cayleyLine, ofReal_zero, sub_zero, one_mul, zero_div, add_zero]
  rw [show I * (z + 1) / (z - 1) + I = 2 * I * z / (z - 1) by field_simp; ring,
    show I * (z + 1) / (z - 1) - I = 2 * I / (z - 1) by field_simp; ring]
  field_simp

theorem cayleyBlend_one {t : ℝ} (ht : t ≠ 0) {z : ℂ} : cayleyBlend 1 t z = cayleyChart t := by
  have h : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  simp only [cayleyBlend, cayleyChart, ofReal_one, sub_self, zero_mul, zero_add]
  rw [show 1 / (t : ℂ) + I = (1 + t * I) / t by field_simp,
    show 1 / (t : ℂ) - I = (1 - t * I) / t by field_simp, div_div_div_cancel_right₀ h]

theorem contDiffAt_cayleyBlend {a t : ℝ} {z : ℂ} (hz : z ≠ 1) (ht : t ≠ 0)
    (hu : (1 - (a : ℂ)) * cayleyLine z + a / t ≠ I) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => cayleyBlend p.1 p.2.1 p.2.2) (a, t, z) := by
  have hz' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => p.2.2) (a, t, z) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hline : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => cayleyLine p.2.2) (a, t, z) :=
    (contDiffAt_const.mul (hz'.add contDiffAt_const)).mul
      ((hz'.sub contDiffAt_const).inv (sub_ne_zero.2 hz))
  have ha : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => (p.1 : ℂ)) (a, t, z) :=
    (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  have ht' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℂ => (p.2.1 : ℂ)) (a, t, z) :=
    (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hsum := ((contDiffAt_const (c := (1 : ℂ))).sub ha).mul hline |>.add
    (ha.mul (ht'.inv (ofReal_ne_zero.2 ht)))
  exact ((hsum.add contDiffAt_const).mul
    ((hsum.sub contDiffAt_const).inv (sub_ne_zero.2 hu))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => by simp only [cayleyBlend, div_eq_mul_inv]; rfl)

end Canon

end
