/-
The closed form of the beta integral of Faddeev's quantum dilogarithm.
-/
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.StateIntegral.BetaKappa
import Canon.Lemmas.StateIntegral.PhiProduct
import Canon.Published3.StateIntegral.RamanujanIntegral

/-!
# The closed form of the beta integral

The value of the Fourier integral of `Φ_b(x + u) / Φ_b(x + v)` has two closed forms, which are
related by the inversion formula for `Φ_b(z) Φ_b(-z)`.  The constants of the two forms are inverse
to each other.

## Main results

* `Published3.Links.RamanujanIntegral.betaKappa_eq_inv`: the constants.
* `Published3.Links.RamanujanIntegral.betaValue_eq`: the closed forms.
-/

open Complex StateIntegral
open scoped Real

namespace Published3.Links.RamanujanIntegral

variable {b : ℝ}

/-- The inverse of the constant, in terms of `b`. -/
private theorem inv_ramanujanConstant (hb : 0 < b) : (ramanujanConstant b)⁻¹ =
    exp (-(π * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹ + 3) / 12)) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  rw [ramanujanConstant, ← exp_neg, dilogarithmPole, div_pow, mul_pow, I_sq]
  congr 1
  field_simp
  ring

/-- **The constants of the two closed forms** are inverse to each other. -/
theorem betaKappa_eq_inv (hb : 0 < b) : betaKappa b = (ramanujanConstant b)⁻¹ := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  rw [inv_ramanujanConstant hb]
  rcases le_total b 1 with h1 | h1
  · rw [betaKappa_eq hb h1]
    congr 1
    push_cast
    ring
  · set z : ℂ := ((b - b⁻¹) / 2 : ℝ) * I with hz
    have hi : |z.im| < phiHalfWidth b := by
      have := inv_pos.2 hb
      simp only [hz, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero, abs_lt,
        phiHalfWidth]
      constructor <;> linarith
    have hi' : |(-z).im| < phiHalfWidth b := by simpa using hi
    have hk := betaKappa_eq (inv_pos.2 hb) (inv_le_one_of_one_le₀ h1)
    rw [betaKappa, show (((b⁻¹ - b⁻¹⁻¹) / 2 : ℝ) : ℂ) * I = -z by
      rw [hz, inv_inv]; push_cast; ring, faddeevPhi_inv_strip hb hi'] at hk
    have hn : faddeevPhi b (-z) ≠ 0 := faddeevPhi_ne_zero' hb hi'
    have hm := faddeevPhi_mul_neg' hb hi
    rw [faddeevPhi_zero hb, ← exp_nat_mul, ← exp_add] at hm
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
      (inv_ne_zero hb')) hn) ?_
    rw [betaKappa, ← hz]
    have e1 : -I * b * faddeevPhi b z * (-I * (b : ℂ)⁻¹ * faddeevPhi b (-z)) =
        -(faddeevPhi b z * faddeevPhi b (-z)) := by
      field_simp
      linear_combination faddeevPhi b z * I_sq
    rw [e1, hm]
    rw [ofReal_inv] at hk
    rw [hk, ← exp_add, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    rw [hz, mul_pow, I_sq]
    push_cast
    field_simp
    ring

/-- **The closed forms agree.**  For a positive real `b` and parameters for which the integral
converges the two closed forms of the beta integral are equal. -/
theorem betaValue_eq (hb : 0 < b) {u v w : ℂ} (hd : u.im - v.im < 2 * phiHalfWidth b)
    (hw : w.im < 0) (hw' : v.im - u.im < w.im) : betaValue b u v w = ramanujanValue b u v w := by
  have hp := phiHalfWidth_pos hb
  have hc : dilogarithmPole b = phiHalfWidth b * I := by
    rw [dilogarithmPole, phiHalfWidth]
    push_cast
    ring
  have hi : (dilogarithmPole b).im = phiHalfWidth b := by simp [hc]
  have hinv : ∀ {z : ℂ}, |z.im| < phiHalfWidth b →
      faddeevPhi b (-z) = faddeevPhi b 0 ^ 2 * exp (π * I * z ^ 2) / faddeevPhi b z := fun hz =>
    eq_div_of_mul_eq (faddeevPhi_ne_zero' hb hz) ((mul_comm _ _).trans (faddeevPhi_mul_neg' hb hz))
  have hk : betaKappa b = ramanujanConstant b * faddeevPhi b 0 ^ 2 *
      exp (π * I * dilogarithmPole b ^ 2) := by
    have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    rw [betaKappa_eq_inv hb, faddeevPhi_zero hb, ramanujanConstant, ← exp_neg, ← exp_nat_mul,
      ← exp_add, ← exp_add, dilogarithmPole, div_pow, mul_pow, I_sq]
    congr 1
    push_cast
    field_simp
    ring
  simp only [betaValue, ramanujanValue, AndersenKashaev.faddeevPhiC_ofReal hb, ← hc]
  set c := dilogarithmPole b
  have i1 : |(u - v - c).im| < phiHalfWidth b := by
    simp only [sub_im, hi, abs_lt]
    constructor <;> linarith
  have i2 : |(w + c).im| < phiHalfWidth b := by
    simp only [add_im, hi, abs_lt]
    constructor <;> linarith
  have i3 : |(u - v + w - c).im| < phiHalfWidth b := by
    simp only [sub_im, add_im, hi, abs_lt]
    constructor <;> linarith
  rw [show v - u + c - w = -(u - v + w - c) by ring, show v - u + c = -(u - v - c) by ring,
    show -w - c = -(w + c) by ring, hinv i1, hinv i2, hinv i3, hk]
  have n0 : faddeevPhi b 0 ≠ 0 := faddeevPhi_ne_zero' hb (by simpa using hp)
  have n1 := faddeevPhi_ne_zero' hb i1
  have n2 := faddeevPhi_ne_zero' hb i2
  have n3 := faddeevPhi_ne_zero' hb i3
  have key : exp (π * I * c ^ 2) * exp (-2 * π * I * w * (u - c)) *
      exp (π * I * (u - v + w - c) ^ 2) = exp (-2 * π * I * w * (v + c)) *
        (exp (π * I * (u - v - c) ^ 2) * exp (π * I * (w + c) ^ 2)) := by
    simp only [← exp_add]
    congr 1
    ring
  have k2 := exp_ne_zero (π * I * (u - v - c) ^ 2)
  have k3 := exp_ne_zero (π * I * (w + c) ^ 2)
  generalize exp (π * I * (u - v - c) ^ 2) = A at *
  generalize exp (π * I * (w + c) ^ 2) = B at *
  generalize exp (-2 * π * I * w * (u - c)) = D at *
  generalize exp (-2 * π * I * w * (v + c)) = E at *
  field_simp
  linear_combination ramanujanConstant b * key

end Published3.Links.RamanujanIntegral
