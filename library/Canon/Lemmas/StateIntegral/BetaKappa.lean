/-
The constant of the beta integral.
-/
import Canon.Lemmas.StateIntegral.BalancedIntegral

/-!
# The constant of the beta integral

For `0 < b ≤ 1` the constant `κ = -ib Φ_b(i(b - b⁻¹)/2)` is `exp (-πi(b² + b⁻² + 3)/12)`.  The
inversion formula and conjugation determine the phase of `Φ_b` on the imaginary segment in the
strip up to a sign, which continuity from `0` fixes; the modulus of `κ` is one.

## Main results

* `StateIntegral.exists_faddeevPhi_mul_I`: the phase of `Φ_b` on the imaginary segment.
* `StateIntegral.betaKappa_eq`: the closed form of `κ`.
-/

open Complex Set
open scoped Real ComplexConjugate

noncomputable section

namespace StateIntegral

variable {b : ℝ}

/-- On the imaginary segment in the strip `Φ_b(iy)` is a positive number times
`exp (πi((b² + b⁻²)/24 - y²/2))`. -/
theorem exists_faddeevPhi_mul_I (hb : 0 < b) {y : ℝ} (hy : |y| < phiHalfWidth b) :
    ∃ r : ℝ, 0 < r ∧ faddeevPhi b (y * I) =
      r * exp (I * ((π * ((b ^ 2 + (b ^ 2)⁻¹) / 24 - y ^ 2 / 2) : ℝ) : ℂ)) := by
  set g : ℝ → ℂ := fun t => faddeevPhi b (t * I) *
    exp (-(I * ((π * ((b ^ 2 + (b ^ 2)⁻¹) / 24 - t ^ 2 / 2) : ℝ) : ℂ))) with hg
  have him : ∀ t : ℝ, |t| < phiHalfWidth b → |((t : ℂ) * I).im| < phiHalfWidth b := fun t ht => by
    simpa using ht
  have hreal : ∀ t : ℝ, |t| < phiHalfWidth b → ((g t).re : ℂ) = g t := fun t ht => by
    refine conj_eq_iff_re.1 ?_
    have hi := faddeevPhi_mul_neg' hb (him t ht)
    rw [faddeevPhi_zero hb, ← exp_nat_mul] at hi
    have hn := faddeevPhi_ne_zero' hb (z := -((t : ℂ) * I)) (by simpa using ht)
    simp only [hg, map_mul, AndersenKashaev.conj_faddeevPhi hb (him t ht), ← exp_conj, map_neg,
      conj_ofReal, conj_I, neg_mul, neg_neg]
    rw [show (t : ℂ) * -I = -(t * I) by ring, eq_div_of_mul_eq hn hi, exp_neg]
    field_simp
    simp only [sq, ← exp_add]
    congr 1
    push_cast
    have hbb : (b : ℂ) * (b : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.2 hb.ne')
    linear_combination (-(π * I * (t : ℂ) ^ 2)) * I_sq -
      π * I * (t : ℂ) ^ 2 * ((b : ℂ) * (b : ℂ)⁻¹ + 1) * hbb
  have hc : ContinuousOn (fun t => (g t).re) (Ioo (-phiHalfWidth b) (phiHalfWidth b)) := fun t ht =>
    (continuous_re.continuousAt.comp (((differentiableAt_faddeevPhi' hb
      (him t (abs_lt.2 ht))).continuousAt.comp (f := fun t : ℝ => (t : ℂ) * I)
      (by fun_prop)).mul (by fun_prop))).continuousWithinAt
  have hne : ∀ t : ℝ, |t| < phiHalfWidth b → (g t).re ≠ 0 := fun t ht h => by
    have := hreal t ht
    rw [h, ofReal_zero] at this
    exact mul_ne_zero (faddeevPhi_ne_zero' hb (him t ht)) (exp_ne_zero _) this.symm
  have h0 : (g 0).re = 1 := by
    simp only [hg, ofReal_zero, zero_mul, faddeevPhi_zero hb, ← exp_add]
    rw [show (π : ℂ) * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24 +
      -(I * ((π * ((b ^ 2 + (b ^ 2)⁻¹) / 24 - (0 : ℝ) ^ 2 / 2) : ℝ) : ℂ)) = 0 by
        push_cast; ring, exp_zero, one_re]
  refine ⟨(g y).re, ?_, ?_⟩
  · refine (lt_or_gt_of_ne (hne y hy)).resolve_left fun hlt => ?_
    have h0' : (0 : ℝ) ∈ Ioo (-phiHalfWidth b) (phiHalfWidth b) :=
      ⟨neg_lt_zero.2 (phiHalfWidth_pos hb), phiHalfWidth_pos hb⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc (hc.mono ((ordConnected_Ioo).uIcc_subset
      (abs_lt.1 hy) h0')) (Icc_subset_uIcc (⟨hlt.le, by rw [h0]; exact zero_le_one⟩ :
        (0 : ℝ) ∈ Icc (g y).re (g 0).re))
    exact hne t (abs_lt.2 (ordConnected_Ioo.uIcc_subset (abs_lt.1 hy) h0' ht)) ht'
  · rw [hreal y hy, hg, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **The constant of the beta integral** for `b ≤ 1`. -/
theorem betaKappa_eq (hb : 0 < b) (hb1 : b ≤ 1) :
    betaKappa b = exp (I * ((-(π * ((b ^ 2 + (b ^ 2)⁻¹ + 3) / 12)) : ℝ) : ℂ)) := by
  have hy : |(b - b⁻¹) / 2| < phiHalfWidth b := by
    have := inv_pos.2 hb
    simp only [phiHalfWidth, abs_lt]
    constructor <;> linarith
  obtain ⟨r, hr, he⟩ := exists_faddeevPhi_mul_I hb hy
  have hn := norm_betaKappa hb hb1
  simp only [betaKappa, he, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hb, abs_of_pos hr, norm_exp_I_mul_ofReal, mul_one] at hn
  rw [betaKappa, he, show -I * (b : ℂ) * ((r : ℂ) *
      exp (I * ((π * ((b ^ 2 + (b ^ 2)⁻¹) / 24 - ((b - b⁻¹) / 2) ^ 2 / 2) : ℝ) : ℂ))) =
      ((b * r : ℝ) : ℂ) * (-I * exp (I * ((π * ((b ^ 2 + (b ^ 2)⁻¹) / 24 -
        ((b - b⁻¹) / 2) ^ 2 / 2) : ℝ) : ℂ))) by push_cast; ring, hn, ofReal_one, one_mul,
    show -I = exp (I * ((-(π / 2) : ℝ) : ℂ)) by
      rw [mul_comm I, exp_mul_I]; simp, ← exp_add]
  congr 1
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  push_cast
  field_simp
  ring

end StateIntegral
