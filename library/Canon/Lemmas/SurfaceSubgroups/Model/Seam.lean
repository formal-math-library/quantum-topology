import Canon.Lemmas.SurfaceSubgroups.GoodPants.Trace
import Canon.Lemmas.SurfaceSubgroups.Model.Comparison
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The seams of good pants

For half lengths near `R` the three seams and three half cuffs of a pair of pants close up to
sign, and each seam is near the seam of the model, with an error proportional to its length.

## Main results

* `SurfaceSubgroups.seam_cycle`: the three moves of a pair of pants compose to `±1`.
* `SurfaceSubgroups.norm_sinh_cosh_seam_sub_le`: the seam compared with the seam of the model.
* `SurfaceSubgroups.GluedPants.IsGood.seamsWithin`, `SurfaceSubgroups.GluedPants.IsGood.closesUp`:
  the two conditions of the model for good glued pants.
-/

open scoped MatrixGroups
open Complex Hyperbolic.GoodPants

noncomputable section

namespace SurfaceSubgroups

/-- Nearby exponents give nearby exponentials. -/
theorem norm_exp_sub_exp_le {a b : ℂ} (h : ‖a - b‖ ≤ 1) :
    ‖exp a - exp b‖ ≤ 2 * Real.exp b.re * ‖a - b‖ := by
  rw [show exp a - exp b = exp b * (exp (a - b) - 1) by
    rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one], norm_mul, Complex.norm_exp,
    mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le h) (Real.exp_pos _).le

/-- Near a real number the hyperbolic cosine and sine are near their values there. -/
theorem norm_cosh_sub_le_and_norm_sinh_sub_le {l : ℂ} {x : ℝ} (h : ‖l - x‖ ≤ 1) :
    ‖cosh l - Real.cosh x‖ ≤ 2 * Real.cosh x * ‖l - x‖ ∧
      ‖sinh l - Real.sinh x‖ ≤ 2 * Real.cosh x * ‖l - x‖ := by
  have h1 := norm_exp_sub_exp_le h
  have h2 := norm_exp_sub_exp_le (a := -l) (b := -(x : ℂ)) (by rwa [neg_sub_neg, norm_sub_rev])
  simp only [neg_sub_neg, norm_sub_rev (x : ℂ) l, neg_re, ofReal_re] at h1 h2
  constructor
  · rw [ofReal_cosh, cosh, cosh, ← sub_div, norm_div, RCLike.norm_ofNat, add_sub_add_comm,
      div_le_iff₀ two_pos, Real.cosh_eq]
    linarith [norm_add_le (exp l - exp (x : ℂ)) (exp (-l) - exp (-(x : ℂ)))]
  · rw [ofReal_sinh, sinh, sinh, ← sub_div, norm_div, RCLike.norm_ofNat,
      show exp l - exp (-l) - (exp (x : ℂ) - exp (-(x : ℂ))) =
        exp l - exp (x : ℂ) - (exp (-l) - exp (-(x : ℂ))) by ring,
      div_le_iff₀ two_pos, Real.cosh_eq]
    linarith [norm_sub_le (exp l - exp (x : ℂ)) (exp (-l) - exp (-(x : ℂ)))]

/-- The chosen eigenvalue of a cuff with large half length `l` is `exp l`. -/
theorem eigen_two_mul_cosh {l : ℂ} (h : 1 ≤ l.re) : eigen (2 * cosh l) = exp l := by
  have he : 2 * cosh l = exp l + exp (-l) := Complex.two_cosh l
  have h2 : 2 ≤ ‖exp l‖ := by
    rw [Complex.norm_exp]; linarith [Real.add_one_le_exp l.re]
  have hp : exp l * exp (-l) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : ‖exp (-l)‖ ≤ 1 / 2 := by
    have := congrArg norm hp
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (exp (-l))]
  have hn := norm_sub_norm_le (exp l) (-exp (-l))
  rw [sub_neg_eq_add, norm_neg, ← he] at hn
  have hu : 2 * cosh l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hroot : (eigen (2 * cosh l) - exp l) * (eigen (2 * cosh l) - exp (-l)) = 0 := by
    linear_combination eigen_root hu + eigen (2 * cosh l) * he + hp
  rcases mul_eq_zero.1 hroot with e | e
  · exact sub_eq_zero.1 e
  · have h3 := norm_eigen_sub_le hu
    rw [sub_eq_zero.1 e, he, sub_add_cancel_right, norm_neg,
      le_div_iff₀ (by rw [← he]; linarith), ← he] at h3
    nlinarith

variable {R ε : ℝ} {l l₁ l₂ l₃ : ℂ}

/-- The hyperbolic functions of a half length near `R`, compared with those of `R`. -/
theorem norm_cosh_sinh_sub_le (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h : ‖l - R‖ ≤ ε) :
    ‖cosh l - Real.cosh R‖ ≤ 2 * ε * Real.cosh R ∧
      ‖sinh l - Real.sinh R‖ ≤ 3 * ε * Real.sinh R := by
  obtain ⟨h1, h2⟩ := norm_cosh_sub_le_and_norm_sinh_sub_le (h.trans (by linarith))
  have hcs : 2 * Real.cosh R ≤ 3 * Real.sinh R := by
    have := Real.cosh_sub_sinh R
    have : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : R ≤ Real.sinh R := Real.self_le_sinh_iff.2 (by linarith)
    linarith
  have := Real.cosh_pos R
  have := norm_nonneg (l - R)
  constructor
  · calc _ ≤ 2 * Real.cosh R * ‖l - R‖ := h1
      _ ≤ _ := by nlinarith
  · calc _ ≤ 2 * Real.cosh R * ‖l - R‖ := h2
      _ ≤ 3 * Real.sinh R * ε := mul_le_mul hcs h (norm_nonneg _) (by linarith)
      _ = _ := by ring

/-- The half length of a cuff is recovered from its negated trace. -/
theorem halfLength_two_mul_cosh (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h : ‖l - R‖ ≤ ε) :
    halfLength (2 * cosh l) = l := by
  have hre := abs_le.1 ((abs_re_le_norm _).trans h)
  have him := abs_le.1 ((abs_im_le_norm _).trans h)
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hre him
  rw [halfLength, eigen_two_mul_cosh (by linarith), Complex.log_exp] <;>
    linarith [Real.two_le_pi]

/-- The product of the two differences of eigenvalues. -/
theorem eigen_sub_inv_mul (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) :
    (eigen (2 * cosh l₁) - (eigen (2 * cosh l₁))⁻¹) *
      (eigen (2 * cosh l₂) - (eigen (2 * cosh l₂))⁻¹) = 4 * (sinh l₁ * sinh l₂) := by
  have hre : ∀ {z : ℂ}, ‖z - R‖ ≤ ε → 1 ≤ z.re := fun {z} hz => by
    have := abs_le.1 ((abs_re_le_norm _).trans hz)
    simp only [sub_re, ofReal_re] at this
    linarith
  rw [eigen_two_mul_cosh (hre h₁), eigen_two_mul_cosh (hre h₂), ← Complex.exp_neg,
    ← Complex.exp_neg, sinh, sinh]
  ring

/-- The symmetric polynomial of three cuffs as a product. -/
theorem markov_two_mul_cosh (l₁ l₂ l₃ : ℂ) :
    markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃) =
      4 * ((cosh (l₁ - l₂) + cosh l₃) * (cosh (l₁ + l₂) + cosh l₃)) := by
  rw [markov, cosh_sub, cosh_add]
  linear_combination -4 * (cosh l₂ ^ 2 - 1) * cosh_sq_sub_sinh_sq l₁ -
    4 * sinh l₁ ^ 2 * cosh_sq_sub_sinh_sq l₂

/-- The two factors of the symmetric polynomial, compared with their values at `R`. -/
theorem norm_cosh_add_cosh_sub_le (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) :
    ‖cosh (l₁ - l₂) + cosh l₃ - ((1 + Real.cosh R : ℝ) : ℂ)‖ ≤ 4 * ε * (1 + Real.cosh R) ∧
      ‖cosh (l₁ + l₂) + cosh l₃ - ((Real.cosh (2 * R) + Real.cosh R : ℝ) : ℂ)‖ ≤
        4 * ε * (Real.cosh (2 * R) + Real.cosh R) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h₁
  obtain ⟨c3, -⟩ := norm_cosh_sinh_sub_le hR hε h₃
  have := Real.cosh_pos R
  have hd : ‖(l₁ - l₂) - ((0 : ℝ) : ℂ)‖ ≤ 2 * ε := by
    rw [show l₁ - l₂ - ((0 : ℝ) : ℂ) = (l₁ - R) - (l₂ - R) by push_cast; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hs : ‖(l₁ + l₂) - ((2 * R : ℝ) : ℂ)‖ ≤ 2 * ε := by
    rw [show l₁ + l₂ - ((2 * R : ℝ) : ℂ) = (l₁ - R) + (l₂ - R) by push_cast; ring]
    exact (norm_add_le _ _).trans (by linarith)
  constructor
  · rw [ofReal_add, ofReal_one, add_sub_add_comm]
    have e := (norm_cosh_sub_le_and_norm_sinh_sub_le (hd.trans (by linarith))).1
    rw [Real.cosh_zero, ofReal_one] at e
    have := norm_add_le (cosh (l₁ - l₂) - 1) (cosh l₃ - (Real.cosh R : ℂ))
    nlinarith
  · rw [ofReal_add, add_sub_add_comm]
    have e := (norm_cosh_sub_le_and_norm_sinh_sub_le (hs.trans (by linarith))).1
    have := Real.cosh_pos (2 * R)
    have := norm_add_le (cosh (l₁ + l₂) - (Real.cosh (2 * R) : ℂ))
      (cosh l₃ - (Real.cosh R : ℂ))
    nlinarith

/-- Traces of cuffs with half lengths near `R` are good, and their symmetric polynomial lies in
the sector about the positive axis. -/
theorem isGood_two_mul_cosh (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) :
    IsGood (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃) ∧
      |(markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃)).im| ≤
        (markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃)).re := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h₁
  have hne : ∀ {z : ℂ}, ‖z - R‖ ≤ ε → 2 * cosh z ≠ 0 ∧ (2 * cosh z) ^ 2 ≠ 4 := fun {z} hz => by
    obtain ⟨hc, hs⟩ := norm_cosh_sinh_sub_le hR hε hz
    have := Real.one_le_cosh R
    have : R ≤ Real.sinh R := Real.self_le_sinh_iff.2 (by linarith)
    refine ⟨mul_ne_zero two_ne_zero fun e => ?_, fun e => ?_⟩
    · rw [e, zero_sub, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hc
      nlinarith
    · have e0 : sinh z = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
        linear_combination e / 4 - cosh_sq_sub_sinh_sq z)
      rw [e0, zero_sub, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hs
      nlinarith
  obtain ⟨hN, hP⟩ := norm_cosh_add_cosh_sub_le hR hε h₁ h₂ h₃
  set M := markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃) with hM
  rw [markov_two_mul_cosh] at hM
  set n := cosh (l₁ - l₂) + cosh l₃
  set p := cosh (l₁ + l₂) + cosh l₃
  set n₀ := 1 + Real.cosh R
  set p₀ := Real.cosh (2 * R) + Real.cosh R
  have hn₀ : 0 < n₀ := by linarith [Real.cosh_pos R]
  have hp₀ : 0 < p₀ := by linarith [Real.cosh_pos R, Real.cosh_pos (2 * R)]
  have hd : ‖M - ((4 * (n₀ * p₀) : ℝ) : ℂ)‖ ≤ 2 * (n₀ * p₀) := by
    rw [hM, show 4 * (n * p) - ((4 * (n₀ * p₀) : ℝ) : ℂ) =
      4 * ((n - n₀) * p) + 4 * ((n₀ : ℂ) * (p - p₀)) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hn₀]
    have hp : ‖p‖ ≤ 2 * p₀ := by
      refine (norm_le_norm_add_norm_sub' p (p₀ : ℂ)).trans ?_
      rw [norm_real, Real.norm_eq_abs, abs_of_pos hp₀]
      nlinarith
    have k1 := mul_le_mul hN hp (norm_nonneg _) (by positivity)
    have k2 := mul_le_mul_of_nonneg_left hP hn₀.le
    have k3 := mul_le_mul_of_nonneg_right hε (mul_pos hn₀ hp₀).le
    nlinarith
  have hre := abs_le.1 ((abs_re_le_norm _).trans hd)
  have him := abs_le.1 ((abs_im_le_norm _).trans hd)
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at hre him
  have hpos := mul_pos hn₀ hp₀
  refine ⟨⟨(hne h₁).1, (hne h₂).1, (hne h₃).1, (hne h₁).2, (hne h₂).2, (hne h₃).2, fun e => ?_⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩
  change M = 0 at e
  rw [e, zero_re] at hre
  linarith

/-- Across the seam and half way round the next cuff, a frame moves to the next corner. -/
theorem isFrame_next {a b h : SL(2, ℂ)} (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) (ha : negTrace a = 2 * cosh l₁)
    (hb : negTrace b = 2 * cosh l₂) (hab : negTrace (a * b) = 2 * cosh l₃)
    (hh : IsFrame a b h) :
    IsFrame b (b * a)⁻¹
        (h * (seamShift (seam l₁ l₂ l₃) * Hyperbolic.GoodPants.flip * axisShift l₂)) ∧
      negTrace (b * a)⁻¹ = 2 * cosh l₃ ∧ negTrace (b * (b * a)⁻¹) = 2 * cosh l₁ := by
  have hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b)) := by
    rw [ha, hb, hab]; exact (isGood_two_mul_cosh hR hε h₁ h₂ h₃).1
  have hg' : IsGood (negTrace b) (negTrace a) (negTrace (b * a)) := by
    rw [negTrace_mul_comm b a]; exact hg.comm₁₂
  have hn := (hh.seam hg).halfTurn hg'
  obtain ⟨e1, e2⟩ := negTrace_halfTurn b a
  rw [ha, hb, hab, halfLength_two_mul_cosh hR hε h₂, mul_assoc] at hn
  refine ⟨?_, by rw [e1, negTrace_mul_comm, hab], by rw [e2, ha]⟩
  exact hn

/-- The three seams and three half cuffs of a pair of pants close up to sign. -/
theorem seam_cycle (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε) (h₂ : ‖l₂ - R‖ ≤ ε)
    (h₃ : ‖l₃ - R‖ ≤ ε) :
    seamShift (seam l₁ l₂ l₃) * Hyperbolic.GoodPants.flip * axisShift l₂ *
        (seamShift (seam l₂ l₃ l₁) * Hyperbolic.GoodPants.flip * axisShift l₃) *
        (seamShift (seam l₃ l₁ l₂) * Hyperbolic.GoodPants.flip * axisShift l₁) = 1 ∨
      seamShift (seam l₁ l₂ l₃) * Hyperbolic.GoodPants.flip * axisShift l₂ *
        (seamShift (seam l₂ l₃ l₁) * Hyperbolic.GoodPants.flip * axisShift l₃) *
        (seamShift (seam l₃ l₁ l₂) * Hyperbolic.GoodPants.flip * axisShift l₁) = -1 := by
  set t := -exp l₃ with ht
  have ht0 : t ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  let a : SL(2, ℂ) := ⟨!![-(2 * cosh l₁), -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let b : SL(2, ℂ) := ⟨!![0, t; -t⁻¹, -(2 * cosh l₂)], by simp [Matrix.det_fin_two, ht0]⟩
  have ha : negTrace a = 2 * cosh l₁ := by simp [negTrace, a]
  have hb : negTrace b = 2 * cosh l₂ := by simp [negTrace, b]
  have hab : negTrace (a * b) = 2 * cosh l₃ := by
    rw [negTrace, Matrix.SpecialLinearGroup.coe_mul]
    simp [a, b, ht, Complex.two_cosh, Complex.exp_neg]
  have hg : IsGood (negTrace a) (negTrace b) (negTrace (a * b)) := by
    rw [ha, hb, hab]; exact (isGood_two_mul_cosh hR hε h₁ h₂ h₃).1
  obtain ⟨h, hh⟩ := exists_isFrame hg
  obtain ⟨s1, t1, u1⟩ := isFrame_next hR hε h₁ h₂ h₃ ha hb hab hh
  obtain ⟨s2, t2, u2⟩ := isFrame_next hR hε h₂ h₃ h₁ hb t1 u1 s1
  obtain ⟨s3, -, -⟩ := isFrame_next hR hε h₃ h₁ h₂ t1 t2 u2 s2
  rw [show ((b * a)⁻¹ * b)⁻¹ = a by group, show (a * (b * a)⁻¹)⁻¹ = b by group] at s3
  rw [mul_assoc, mul_assoc h] at s3
  rcases hh.eq_or_eq_neg hg s3 with e | e
  · left
    rw [mul_eq_left] at e
    simpa only [mul_assoc] using e
  · right
    rw [show -h = h * -1 by rw [mul_neg, mul_one], mul_right_inj] at e
    simpa only [mul_assoc] using e

/-- The product of the sines of two half lengths, compared with its value at `R`. -/
theorem norm_sinh_mul_sinh_sub_le (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) :
    ‖sinh l₁ * sinh l₂ - ((Real.sinh R ^ 2 : ℝ) : ℂ)‖ ≤ 7 * ε * Real.sinh R ^ 2 ∧
      sinh l₁ * sinh l₂ ≠ 0 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h₁
  obtain ⟨-, s1⟩ := norm_cosh_sinh_sub_le hR hε h₁
  obtain ⟨-, s2⟩ := norm_cosh_sinh_sub_le hR hε h₂
  have hS : 0 < Real.sinh R := Real.sinh_pos_iff.2 (by linarith)
  have h : ‖sinh l₁ * sinh l₂ - ((Real.sinh R ^ 2 : ℝ) : ℂ)‖ ≤ 7 * ε * Real.sinh R ^ 2 := by
    rw [show sinh l₁ * sinh l₂ - ((Real.sinh R ^ 2 : ℝ) : ℂ) =
      (sinh l₁ - Real.sinh R) * (sinh l₂ - Real.sinh R) +
        (Real.sinh R : ℂ) * ((sinh l₁ - Real.sinh R) + (sinh l₂ - Real.sinh R)) by
        rw [ofReal_pow]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hS]
    nlinarith [mul_le_mul s1 s2 (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add s1 s2)) hS.le,
      mul_le_mul_of_nonneg_right hε (mul_nonneg hε0 (sq_nonneg (Real.sinh R)))]
  refine ⟨h, fun e => ?_⟩
  rw [e, zero_sub, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  nlinarith [pow_pos hS 2]

/-- The hyperbolic functions of the seam. -/
theorem cosh_seam_and_sinh_seam (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) :
    (cosh (seam l₁ l₂ l₃) - 1) * (sinh l₁ * sinh l₂) = cosh (l₁ - l₂) + cosh l₃ ∧
      sinh (seam l₁ l₂ l₃) * (2 * (sinh l₁ * sinh l₂)) =
        (markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃)).sqrt := by
  obtain ⟨hc, hs⟩ := (isGood_two_mul_cosh hR hε h₁ h₂ h₃).1.seamLength_eq
  rw [eigen_sub_inv_mul hR hε h₁ h₂] at hc hs
  rw [seam, cosh_sub l₁]
  exact ⟨by linear_combination hc / 4, by linear_combination hs / 2⟩

/-- The hyperbolic cosine of the seam is within a multiple of its excess over one. -/
theorem norm_cosh_seam_sub_le (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) :
    ‖cosh (seam l₁ l₂ l₃) - Real.cosh (2 * halfSeam R)‖ ≤
      24 * ε * Real.sinh (halfSeam R) ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h₁
  obtain ⟨hp, hp0⟩ := norm_sinh_mul_sinh_sub_le hR hε h₁ h₂
  have hn := (norm_cosh_add_cosh_sub_le hR hε h₁ h₂ h₃).1
  have hc := (cosh_seam_and_sinh_seam hR hε h₁ h₂ h₃).1
  have hA₀ : 2 * Real.sinh (halfSeam R) ^ 2 * Real.sinh R ^ 2 = 1 + Real.cosh R := by
    have h2 : Real.sinh (R / 2) ≠ 0 := (Real.sinh_pos_iff.2 (by linarith)).ne'
    have eS : Real.sinh R = 2 * Real.sinh (R / 2) * Real.cosh (R / 2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    have eC : Real.cosh R = Real.cosh (R / 2) ^ 2 + Real.sinh (R / 2) ^ 2 := by
      rw [← Real.cosh_two_mul]; ring_nf
    rw [sinh_halfSeam, eS, eC]
    field_simp
    linear_combination Real.cosh_sq_sub_sinh_sq (R / 2)
  have ht0 : 0 < Real.sinh (halfSeam R) := sinh_halfSeam_pos (by linarith)
  have e0 : Real.cosh (2 * halfSeam R) = 1 + 2 * Real.sinh (halfSeam R) ^ 2 := by
    rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (halfSeam R)]
  rw [← hA₀] at hn
  set p := sinh l₁ * sinh l₂
  set n := cosh (l₁ - l₂) + cosh l₃
  set T := Real.sinh (halfSeam R) ^ 2
  set S := Real.sinh R ^ 2
  have hT : 0 < T := pow_pos ht0 2
  have hS : 0 < S := pow_pos (Real.sinh_pos_iff.2 (by linarith)) 2
  have e1 : cosh (seam l₁ l₂ l₃) - (Real.cosh (2 * halfSeam R) : ℂ) =
      ((n - ((2 * T * S : ℝ) : ℂ)) - ((2 * T : ℝ) : ℂ) * (p - (S : ℂ))) / p := by
    rw [eq_div_iff hp0, e0, ofReal_add, ofReal_one, ofReal_mul (2 * T)]
    linear_combination hc
  rw [e1, norm_div, div_le_iff₀ (norm_pos_iff.2 hp0)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * T)]
  have hlow : S * (93 / 100) ≤ ‖p‖ := by
    have := norm_sub_norm_le (S : ℂ) p
    rw [norm_sub_rev, norm_real, Real.norm_eq_abs, abs_of_pos hS] at this
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlow (mul_nonneg hε0 hT.le),
    mul_le_mul_of_nonneg_left hp hT.le, mul_nonneg (mul_nonneg hε0 hT.le) hS.le]

/-- The hyperbolic sine of the seam has nonnegative real part. -/
theorem re_sinh_seam_nonneg (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) : 0 ≤ (sinh (seam l₁ l₂ l₃)).re := by
  obtain ⟨hp, hp0⟩ := norm_sinh_mul_sinh_sub_le hR hε h₁ h₂
  have hsec := (isGood_two_mul_cosh hR hε h₁ h₂ h₃).2
  have hs := (cosh_seam_and_sinh_seam hR hε h₁ h₂ h₃).2
  set p := sinh l₁ * sinh l₂
  set w := (markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃)).sqrt with hw
  set S := Real.sinh R ^ 2
  have hS : 0 < S := pow_pos (Real.sinh_pos_iff.2 (by linarith)) 2
  have w0 : 0 ≤ w.re := sqrt_re_nonneg _
  rw [← sqrt_sq (markov (2 * cosh l₁) (2 * cosh l₂) (2 * cosh l₃)), ← hw, sq, mul_re,
    mul_im] at hsec
  have p1 := abs_le.1 ((abs_re_le_norm _).trans hp)
  have p2 := abs_le.1 ((abs_im_le_norm _).trans hp)
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at p1 p2
  have hεS := mul_le_mul_of_nonneg_right hε hS.le
  have hpim : |p.im| ≤ p.re := abs_le.2 ⟨by linarith, by linarith⟩
  have hwim : |w.im| ≤ w.re := by
    rw [← abs_of_nonneg w0]
    exact sq_le_sq.1 (by nlinarith [abs_nonneg (w.re * w.im + w.im * w.re)])
  rw [show sinh (seam l₁ l₂ l₃) = w / (2 * p) by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hp0)]; linear_combination hs]
  rw [div_re, ← add_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero]
  have := mul_le_mul hwim hpim (abs_nonneg _) w0
  rw [← abs_mul] at this
  nlinarith [neg_abs_le (w.im * p.im)]

/-- The seam compared with the seam of the model. -/
theorem norm_sinh_cosh_seam_sub_le (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) (h₁ : ‖l₁ - R‖ ≤ ε)
    (h₂ : ‖l₂ - R‖ ≤ ε) (h₃ : ‖l₃ - R‖ ≤ ε) :
    ‖sinh (seam l₁ l₂ l₃ / 2) - Real.sinh (halfSeam R)‖ ≤ 150 * ε * Real.sinh (halfSeam R) ∧
      ‖cosh (seam l₁ l₂ l₃ / 2) - Real.cosh (halfSeam R)‖ ≤
        150 * ε * Real.sinh (halfSeam R) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h₁
  have hAe := norm_cosh_seam_sub_le hR hε h₁ h₂ h₃
  have hre := re_sinh_seam_nonneg hR hε h₁ h₂ h₃
  have hlogexp : log (exp (seam l₁ l₂ l₃)) = seam l₁ l₂ l₃ := by
    refine log_exp ?_ ?_ <;> rw [seam, seamLength]
    exacts [neg_pi_lt_log_im _, log_im_le_pi _]
  set σ := seam l₁ l₂ l₃
  set t := halfSeam R
  have ht0 : 0 < Real.sinh t := sinh_halfSeam_pos (by linarith)
  have ht1 : Real.sinh t ≤ 1 / 2 := sinh_halfSeam_le (by linarith)
  have htt : Real.sinh t ^ 2 ≤ 1 / 2 * Real.sinh t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right ht1 ht0.le
  set s₀ := Real.sinh (2 * t) with hs₀
  set c₀ := Real.cosh (2 * t) with hc₀
  have hs₀low : 2 * Real.sinh t ≤ s₀ := by
    rw [hs₀, Real.sinh_two_mul]
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_cosh t)
  have hc₀hi : c₀ ≤ 3 / 2 := by
    rw [hc₀, Real.cosh_two_mul, Real.cosh_sq]
    linarith
  have hsum : ‖cosh σ + (c₀ : ℂ)‖ ≤ 10 / 3 := by
    rw [show cosh σ + (c₀ : ℂ) = (cosh σ - c₀) + ((c₀ + c₀ : ℝ) : ℂ) by rw [ofReal_add]; ring]
    refine ((norm_add_le _ _).trans (add_le_add hAe le_rfl)).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.cosh_pos (2 * t), hc₀])]
    have := mul_le_mul hε htt (sq_nonneg _) (by norm_num)
    linarith
  have hse : ‖sinh σ - (s₀ : ℂ)‖ ≤ 40 * ε * Real.sinh t := by
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < s₀)
    have e : (c₀ : ℂ) ^ 2 - (s₀ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * t)
    calc ‖sinh σ - (s₀ : ℂ)‖ * s₀ ≤ ‖sinh σ - (s₀ : ℂ)‖ * ‖sinh σ + (s₀ : ℂ)‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (re_le_norm _)) (norm_nonneg _)
          rw [add_re, ofReal_re]; linarith
      _ = ‖cosh σ - (c₀ : ℂ)‖ * ‖cosh σ + (c₀ : ℂ)‖ := by
          rw [← norm_mul, ← norm_mul]
          congr 1
          linear_combination e - cosh_sq_sub_sinh_sq σ
      _ ≤ (24 * ε * Real.sinh t ^ 2) * (10 / 3) := by gcongr
      _ = 40 * ε * Real.sinh t * (2 * Real.sinh t) := by ring
      _ ≤ _ := by gcongr
  set r := Real.exp (2 * t) with hr
  have hr1 : 1 ≤ r := Real.one_le_exp (by
    have := Real.arsinh_nonneg_iff.2 ht0.le
    rw [Real.arsinh_sinh] at this
    linarith)
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hz : ‖exp σ / r - 1‖ ≤ 52 * ε * Real.sinh t := by
    rw [show exp σ / r - 1 = ((cosh σ - c₀) + (sinh σ - s₀)) / (r : ℂ) by
      rw [eq_div_iff hr0, sub_mul, div_mul_cancel₀ _ hr0, hr, ← Real.cosh_add_sinh, ← hc₀,
        ← hs₀, ofReal_add, ← Complex.cosh_add_sinh]
      ring, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
    refine ((div_le_self (norm_nonneg _) hr1).trans (norm_add_le _ _)).trans ?_
    have := mul_le_mul_of_nonneg_left htt hε0
    linarith
  have hεt : ε * Real.sinh t ≤ 1 / 200 := by
    calc ε * Real.sinh t ≤ 1 / 100 * (1 / 2) := mul_le_mul hε ht1 ht0.le (by norm_num)
      _ = _ := by norm_num
  have hz2 : ‖exp σ / r - 1‖ ≤ 1 / 2 := hz.trans (by linarith)
  have hlog : σ = ((2 * t : ℝ) : ℂ) + log (1 + (exp σ / r - 1)) := by
    rw [add_sub_cancel, ← Real.log_exp (2 * t), ← hr,
      ← log_ofReal_mul (by linarith : 0 < r) (div_ne_zero (exp_ne_zero _) hr0),
      mul_div_cancel₀ _ hr0, hlogexp]
  have hδ : ‖σ / 2 - (t : ℂ)‖ ≤ 39 * ε * Real.sinh t := by
    rw [show σ / 2 - (t : ℂ) = log (1 + (exp σ / r - 1)) / 2 by
      conv_lhs => rw [hlog]
      push_cast; ring, norm_div, RCLike.norm_ofNat, div_le_iff₀ two_pos]
    linarith [norm_log_one_add_half_le_self hz2]
  have hch : 2 * Real.cosh t ≤ 3 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]
  have hbig : 2 * Real.cosh t * ‖σ / 2 - (t : ℂ)‖ ≤ 150 * ε * Real.sinh t := by
    have := mul_le_mul hch hδ (norm_nonneg _) (by norm_num)
    have := mul_nonneg hε0 ht0.le
    linarith
  obtain ⟨k1, k2⟩ := norm_cosh_sub_le_and_norm_sinh_sub_le (x := t) (hδ.trans (by linarith))
  exact ⟨k2.trans hbig, k1.trans hbig⟩

namespace GluedPants.IsGood

variable {Γ : Subgroup SL(2, ℂ)} {S : GluedPants Γ}

/-- The seams of good glued pants are within a multiple of `ε` of the seam of the model. -/
theorem seamsWithin (hgood : S.IsGood R ε) (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) :
    S.SeamsWithin R (150 * ε * Real.sinh (halfSeam R)) := fun _ =>
  norm_sinh_cosh_seam_sub_le hR hε (hgood.norm_halfLength_sub_le _)
    (hgood.norm_halfLength_sub_le _) (hgood.norm_halfLength_sub_le _)

/-- The hexagons of good glued pants close up. -/
theorem closesUp (hgood : S.IsGood R ε) (hR : 20 ≤ R) (hε : ε ≤ 1 / 100) : S.ClosesUp := by
  intro s
  have h := seam_cycle hR hε (hgood.norm_halfLength_sub_le s)
    (hgood.norm_halfLength_sub_le (S.rot s)) (hgood.norm_halfLength_sub_le (S.rot (S.rot s)))
  simp only [seamMatrix, S.rot_rot_rot]
  refine toPSL_eq_iff.2 ?_
  exact h

end GluedPants.IsGood

end SurfaceSubgroups
