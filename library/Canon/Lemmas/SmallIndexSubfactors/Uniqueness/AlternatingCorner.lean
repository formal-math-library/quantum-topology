import Mathlib.Analysis.Complex.Basic

/-!
# The corner of size four of `A₄ < A₅`

The renormalised cells of the square of `A₄ < A₅` at the two vertices of weight `3√5` form a
unitary matrix of size four.  After a gauge its first row and its last column are positive, and
the orthogonality relations then fix the third column and leave two complex conjugate choices for
the first two.

The key remark is that for numbers `p, p', q, q'` of absolute value one the product
`(p * conj q + p' * conj q') * conj (p + p') * (q + q')` is real.

## Main results

* `SmallIndexSubfactors.corner_third_column`, `SmallIndexSubfactors.corner_first_column`,
  `SmallIndexSubfactors.corner_second_column`.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The conjugate of a number of absolute value one is its inverse. -/
private theorem conj_eq_inv_of_norm {p : ℂ} (hp : ‖p‖ = 1) : conj p = p⁻¹ :=
  (Complex.inv_eq_conj hp).symm

/-- For four numbers of absolute value one, the product of the three sums is real. -/
theorem conj_product_eq {p p' q q' : ℂ} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hq : ‖q‖ = 1)
    (hq' : ‖q'‖ = 1) :
    conj ((p * conj q + p' * conj q') * (conj p + conj p') * (q + q')) =
      (p * conj q + p' * conj q') * (conj p + conj p') * (q + q') := by
  have h0 : ∀ {r : ℂ}, ‖r‖ = 1 → r ≠ 0 := fun h hr => by simp [hr] at h
  have := h0 hp
  have := h0 hp'
  have := h0 hq
  have := h0 hq'
  simp only [map_mul, map_add, Complex.conj_conj]
  simp only [conj_eq_inv_of_norm hp, conj_eq_inv_of_norm hp', conj_eq_inv_of_norm hq,
    conj_eq_inv_of_norm hq']
  field_simp
  ring

/-- From one off-diagonal relation of the rows, a linear relation between the imaginary parts of
`a`, `b` and `a * conj b`. -/
theorem im_relation {a b p p' q q' : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1)
    (hp' : ‖p'‖ = 1) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (hA : 3 * (p + p') + a + 5 = 0)
    (hB : 3 * (q + q') + 4 * b + 5 / 2 = 0)
    (hAB : 3 * (p * conj q + p' * conj q') + a * conj b + 5 / 2 = 0) :
    11 * a.im + 38 * b.im + 2 * (a * conj b).im = 0 := by
  have hA' : 3 * (conj p + conj p') + conj a + 5 = 0 := by
    simpa [map_ofNat] using congrArg conj hA
  have haa : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hbb : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  have e : 4 + 20 * a + 10 * (conj a * b) + 50 * b + 5 / 2 * conj b + 25 / 2 * (a * conj b) +
      25 / 4 * conj a + 125 / 4 =
      -27 * ((p * conj q + p' * conj q') * (conj p + conj p') * (q + q')) := by
    linear_combination (a * conj b + 5 / 2) * (conj a + 5) * hB -
      (3 * (q + q')) * (a * conj b + 5 / 2) * hA' +
      9 * (conj p + conj p') * (q + q') * hAB -
      conj b * (4 * b + 5 / 2) * haa - 4 * (1 + 5 * a) * hbb
  have h0 : (4 + 20 * a + 10 * (conj a * b) + 50 * b + 5 / 2 * conj b +
      25 / 2 * (a * conj b) + 25 / 4 * conj a + 125 / 4).im = 0 := by
    rw [e]
    have him := Complex.conj_eq_iff_im.1 (conj_product_eq hp hp' hq hq')
    simp [Complex.mul_im, him]
  simp [Complex.mul_re, Complex.mul_im] at h0 ⊢
  linarith

/-- The third column of the corner is `(1, 1, -1, -1)`. -/
theorem corner_third_column {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : 3 + a + 2 * b + 2 * c = 0)
    (hab : 11 * a.im + 38 * b.im + 2 * (a * conj b).im = 0) : a = 1 ∧ b = -1 ∧ c = -1 := by
  have hre : a.re = -3 - 2 * b.re - 2 * c.re := by
    have := congrArg Complex.re h; simp at this; linarith
  have him : a.im = -2 * b.im - 2 * c.im := by
    have := congrArg Complex.im h; simp at this; linarith
  have na : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  have nb : b.re * b.re + b.im * b.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
  have nc : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  simp only [Complex.mul_im, Complex.conj_im, mul_neg, Complex.conj_re] at hab
  rw [hre, him] at na hab
  have e1 : b.re * c.re + b.im * c.im = -2 - 3 / 2 * (b.re + c.re) := by nlinarith
  have e2 : 11 * (b.im - c.im) = 2 * (c.im * b.re - b.im * c.re) := by linarith
  have e3 : (b.im - c.im) * (8 * (b.re + c.re) - 2) = 0 := by
    linear_combination (b.re + c.re) * e2 + 2 * c.im * nb - 2 * b.im * nc -
      2 * (b.im - c.im) * e1
  have e4 : b.im = c.im := by
    rcases mul_eq_zero.1 e3 with h0 | h0
    · linarith
    · nlinarith [mul_self_nonneg (b.re + c.re), mul_self_nonneg (b.im + c.im)]
  have e5 : b.re = c.re := by
    have hz : (b.re - c.re) * (b.re + c.re) = 0 := by
      linear_combination nb - nc - (b.im + c.im) * e4
    rcases mul_eq_zero.1 hz with h0 | h0
    · linarith
    · rw [show c.re = -b.re by linarith, ← e4] at e1
      linarith [mul_self_nonneg b.im]
  rw [← e4, ← e5] at e1
  have hbr : b.re = -1 := by linarith
  have hbi : b.im = 0 := mul_self_eq_zero.1 (by rw [hbr] at nb; linarith)
  have hb1 : b = -1 := Complex.ext (by simpa using hbr) (by simpa using hbi)
  have hc1 : c = -1 := by
    rw [← hb1]; exact Complex.ext e5.symm e4.symm
  refine ⟨?_, hb1, hc1⟩
  rw [hb1, hc1] at h
  linear_combination h

/-- The first column of the corner, given the third. -/
theorem corner_first_column {p q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (h₁ : 3 + 4 * p + 2 * q + 2 * r = 0) (h₂ : 3 + p - 4 * q - 4 * r = 0) :
    p = -1 ∧ r = conj q ∧ q.re = 1 / 4 ∧ q.im ^ 2 = 15 / 16 := by
  have hp : p = -1 := by linear_combination (2 / 9 : ℂ) * h₁ + (1 / 9 : ℂ) * h₂
  have hsum : q + r = 1 / 2 := by
    rw [hp] at h₁
    linear_combination (1 / 2 : ℂ) * h₁
  have hre : q.re + r.re = 1 / 2 := by simpa using congrArg Complex.re hsum
  have him : q.im + r.im = 0 := by simpa using congrArg Complex.im hsum
  have nq : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  have nr : r.re * r.re + r.im * r.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hr, one_pow]
  rw [show r.im = -q.im by linarith, show r.re = 1 / 2 - q.re by linarith] at nr
  have hq4 : q.re = 1 / 4 := by nlinarith
  refine ⟨hp, Complex.ext (by simp; linarith) (by simp; linarith), hq4, ?_⟩
  rw [hq4] at nq
  linarith

/-- Two orthogonal solutions for the first column are complex conjugate. -/
theorem corner_second_column {q q' : ℂ} (hq : q.re = 1 / 4) (hi : q.im ^ 2 = 15 / 16)
    (hq' : q'.re = 1 / 4) (hi' : q'.im ^ 2 = 15 / 16)
    (h : 3 + 4 * (1 + q * conj q' + conj q * q') = 0) : q' = conj q := by
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.one_re, hq, one_div,
    Complex.conj_re, hq', Complex.conj_im, mul_neg, sub_neg_eq_add, neg_mul, Complex.im_ofNat,
    Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, zero_mul, sub_zero, Complex.zero_re]
    at h'
  have hne : q.im - q'.im ≠ 0 := fun h0 => by
    rw [sub_eq_zero] at h0
    rw [h0] at h'
    nlinarith
  have : (q.im - q'.im) * (q.im + q'.im) = 0 := by nlinarith
  refine Complex.ext (by simp [hq, hq']) ?_
  have := (mul_eq_zero.1 this).resolve_left hne
  simp; linarith

end SmallIndexSubfactors
