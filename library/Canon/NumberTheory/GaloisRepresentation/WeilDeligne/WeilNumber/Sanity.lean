import Canon.Lemmas.ComplementaryLemmas.WeilNumber

namespace ComplementaryLemmas.FontaineOuyang.Sanity

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The complex roots of `X² + X + 2` have absolute value `√2`. -/
theorem norm_eq_of_sq_add_self_add_two {β : ℂ} (hβ : β ^ 2 + β + 2 = 0) :
    ‖β‖ = ((2 : ℕ) : ℝ) ^ (((1 : ℤ) : ℝ) / 2) := by
  have hre := congrArg Complex.re hβ
  have him := congrArg Complex.im hβ
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im] at hre him
  have hy : β.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (β.re + 1 / 2)]
  have hx : β.re = -1 / 2 := by
    have : β.im * (2 * β.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hy
    · linarith
  have hn : ‖β‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hx] at hre ⊢
    nlinarith
  rw [show ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Nat.cast_ofNat, ← hn,
    Real.sqrt_sq (norm_nonneg _)]

/-- A real example: the eigenvalues of the Frobenius of the elliptic curve `y² + x y = x³ + 1` over
the field with two elements, the roots of `X² + X + 2`, are Weil numbers of weight `1`. -/
theorem isWeilNumber_of_sq_add_self_add_two {α : K} (hα : α ^ 2 + α + 2 = 0) :
    IsWeilNumber 2 1 α where
  exists_isIntegral := by
    refine ⟨0, X ^ 2 + X + C 2, by monicity!, ?_⟩
    simpa using hα
  isWeilNumber := by
    refine isWeilNumber_of_aeval_eq_zero (P := X ^ 2 + X + C 2) (fun h ↦ ?_) (by simpa using hα)
      fun β hβ ↦ norm_eq_of_sq_add_self_add_two (by simpa using hβ)
    simpa using congrArg (eval 0) h

/-- Remark 1.16 of the source: if `α` is a Weil number of weight `w`, then `qⁱ α` is one of weight
`w + 2 i`, for every integer `i`. -/
theorem isWeilNumber_zpow_mul {q : ℕ} (hq : 0 < q) {w : ℤ} {α : K} (h : IsWeilNumber q w α)
    (i : ℤ) : IsWeilNumber q (w + 2 * i) ((q : K) ^ i * α) :=
  h.zpow_mul hq i

/-- Weil numbers need not be algebraic integers (the source calls those that are effective):
relative to the field with two elements, `1 / 2` is a Weil number of weight `-2`. -/
theorem isWeilNumber_half : IsWeilNumber 2 (-2) (1 / 2 : K) ∧ ¬ IsIntegral ℤ (1 / 2 : K) := by
  refine ⟨by simpa using isWeilNumber_zpow (K := K) two_pos (-1), fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_intCast_eq_of_isIntegral (K := K) (r := 1 / 2) (by simpa using h)
  have h2 : n * 2 = 1 := by exact_mod_cast (by rw [hn]; norm_num : (n : ℚ) * 2 = 1)
  omega

/-- The first condition does not follow from the second: all conjugates of `(3 + 4 i) / 5` have
absolute value `1`, but it is no Weil number relative to the field with two elements. -/
theorem not_isWeilNumber_three_add_four_I_div_five :
    _root_.IsWeilNumber 2 0 threeFourFifths ∧ ¬ IsWeilNumber 2 0 threeFourFifths :=
  ⟨isWeilNumber_root_threeFourFifths 2, not_isWeilNumber_threeFourFifths 0⟩

/-- The second condition does not follow from the first: the integer `2` has weight `2`, not `1`. -/
theorem not_isWeilNumber_two : ¬ IsWeilNumber 2 1 (2 : K) := by
  intro h
  have h1 : aeval (2 : ℂ) (minpoly ℚ (2 : K)) = 0 := by
    rw [show (2 : K) = algebraMap ℚ K 2 by simp, minpoly.eq_X_sub_C]
    simp
  have h2 := h.isWeilNumber.2 2 h1
  have h3 : ((2 : ℕ) : ℝ) ^ (((1 : ℤ) : ℝ) / 2) < ((2 : ℕ) : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [← h2, Real.rpow_one] at h3
  norm_num at h3

end ComplementaryLemmas.FontaineOuyang.Sanity
