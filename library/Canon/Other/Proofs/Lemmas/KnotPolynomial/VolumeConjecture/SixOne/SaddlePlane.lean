import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Lines
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Saddle

/-!
# The plane through the saddle of `6₁`

On the plane of points with the imaginary parts of the saddle, over the parallelogram of real
points, the real part of the potential has its maximum at the saddle, with a quadratic bound. The
plane is concave near the saddle; further away the signs of the two first derivatives, which are
elementary in cosines, lead back to that neighbourhood. The saddle value exceeds `0.5015`, and on
the edges of the parallelogram the whole homotopy to the plane stays below it.

## Main results

* `Canon.SixOne.le_re_potential_saddle`
* `Canon.SixOne.re_potential_plane_le`
* `Canon.SixOne.re_potential_diag_le`
-/

noncomputable section

open Complex Set

namespace Canon.SixOne

open FiveTwo (curvature le_add_of_deriv2_le)

/-- A lower bound of sine on a sub-interval of `[0, π]` from both ends. -/
theorem le_sin_pi_mul {t a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ b) (hb : b ≤ 1)
    (hsa : s ≤ Real.sin (Real.pi * a)) (hsb : s ≤ Real.sin (Real.pi * b)) :
    s ≤ Real.sin (Real.pi * t) := by
  have hpi := Real.pi_pos
  rcases le_total t (1 / 2) with h | h
  · exact hsa.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith)
      (mul_le_mul_of_nonneg_left h1 hpi.le))
  · rw [← Real.sin_pi_sub (Real.pi * b)] at hsb
    rw [← Real.sin_pi_sub (Real.pi * t)]
    exact hsb.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith)
      (by nlinarith))

/-- Cosine decreases on `[0, π]`. -/
theorem cos_pi_mul_le {a t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (ht : t ≤ 1) :
    Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * a) :=
  Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ha)
    (mul_le_of_le_one_right Real.pi_pos.le ht) (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)

/-- Sine increases on `[-π/2, π/2]`. -/
theorem sin_pi_mul_le {a t : ℝ} (ha : -(1 / 2) ≤ a) (h : a ≤ t) (ht : t ≤ 1 / 2) :
    Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * t) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [mul_le_mul_of_nonneg_left ha Real.pi_pos.le])
    (by linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le])
    (mul_le_mul_of_nonneg_left h Real.pi_pos.le)

/-- Cosine is non-negative on `[-π/2, π/2]`. -/
theorem cos_pi_mul_nonneg {t : ℝ} (h : -(1 / 2) ≤ t) (h' : t ≤ 1 / 2) :
    0 ≤ Real.cos (Real.pi * t) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le],
    by linarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]⟩

/-- Cosine is non-positive on `[π/2, 3π/2]`. -/
theorem cos_pi_mul_nonpos {t : ℝ} (h : 1 / 2 ≤ t) (h' : t ≤ 3 / 2) :
    Real.cos (Real.pi * t) ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le])
    (by linarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le])

/-- Sine is non-negative on `[0, π]`. -/
theorem sin_pi_mul_nonneg {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) : 0 ≤ Real.sin (Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h)
    (mul_le_of_le_one_right Real.pi_pos.le h')

/-- Rational bounds of sine and cosine of `π q` by Taylor polynomials. -/
theorem sin_cos_pi_rat {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 47 / 100) :
    (∀ s, s ≤ (3141592 / 1000000 * q) - (3141592 / 1000000 * q) ^ 3 / 6 +
        (3141592 / 1000000 * q) ^ 5 / 120 - (3141592 / 1000000 * q) ^ 7 / 5040 →
      s ≤ Real.sin (Real.pi * q)) ∧
    (∀ s, (3141593 / 1000000 * q) - (3141593 / 1000000 * q) ^ 3 / 6 +
        (3141593 / 1000000 * q) ^ 5 / 120 ≤ s → Real.sin (Real.pi * q) ≤ s) ∧
    (∀ s, s ≤ 1 - (3141593 / 1000000 * q) ^ 2 / 2 + (3141593 / 1000000 * q) ^ 4 / 24 -
        (3141593 / 1000000 * q) ^ 6 / 720 → s ≤ Real.cos (Real.pi * q)) ∧
    (∀ s, 1 - (3141592 / 1000000 * q) ^ 2 / 2 + (3141592 / 1000000 * q) ^ 4 / 24 -
        (3141592 / 1000000 * q) ^ 6 / 720 + (3141592 / 1000000 * q) ^ 8 / 40320 ≤ s →
      Real.cos (Real.pi * q) ≤ s) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := sin_cos_pi_mul_mem (q := q) (a := 3141592 / 1000000 * q)
    (b := 3141593 / 1000000 * q) (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d6]) h)
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d6]) h) (by linarith)
  exact ⟨fun _ hs => hs.trans a, fun _ hs => b.trans hs, fun _ hs => hs.trans c,
    fun _ hs => d.trans hs⟩

/-- Rational bounds of sines and cosines at the multiples of `π` that are used. -/
theorem trig_values :
    (Real.cos (Real.pi * (11 / 25)) ≤ 1875 / 10000) ∧
    (7289 / 10000 ≤ Real.cos (Real.pi * (6 / 25))) ∧
    (Real.cos (Real.pi * (9 / 40)) ≤ 7605 / 10000) ∧
    (3681 / 10000 ≤ Real.sin (Real.pi * (3 / 25)) ∧ Real.sin (Real.pi * (3 / 25)) ≤ 3683 / 10000 ∧
      Real.cos (Real.pi * (3 / 25)) ≤ 93 / 100) ∧
    (9295 / 10000 ≤ Real.sin (Real.pi * (19 / 50)) ∧
      Real.cos (Real.pi * (19 / 50)) ≤ 3685 / 10000) ∧
    (875 / 1000 ≤ Real.sin (Real.pi * (17 / 50))) ∧
    (637 / 1000 ≤ Real.sin (Real.pi * (11 / 50)) ∧ Real.sin (Real.pi * (11 / 50)) ≤ 6378 / 10000) ∧
    (728 / 1000 ≤ Real.sin (Real.pi * (13 / 50)) ∧ Real.sin (Real.pi * (13 / 50)) ≤ 730 / 1000 ∧
      684 / 1000 ≤ Real.cos (Real.pi * (13 / 50)) ∧ Real.cos (Real.pi * (13 / 50)) ≤ 685 / 1000) ∧
    (684 / 1000 ≤ Real.sin (Real.pi * (6 / 25))) ∧
    (535 / 1000 ≤ Real.sin (Real.pi * (9 / 50))) ∧
    (833 / 1000 ≤ Real.cos (Real.pi * (93 / 500))) ∧
    (-107 / 1000 ≤ Real.cos (Real.pi * (267 / 500))) ∧
    (Real.sin (Real.pi * (32 / 125)) ≤ 722 / 1000 ∧ 692 / 1000 ≤ Real.cos (Real.pi * (32 / 125))) ∧
    (Real.sin (Real.pi * (2 / 25)) ≤ 249 / 1000 ∧ 968 / 1000 ≤ Real.cos (Real.pi * (2 / 25))) ∧
    (Real.sin (Real.pi * (1 / 5)) ≤ 588 / 1000 ∧ 808 / 1000 ≤ Real.cos (Real.pi * (1 / 5))) ∧
    (951 / 1000 ≤ Real.sin (Real.pi * (2 / 5))) ∧
    (843 / 1000 ≤ Real.sin (Real.pi * (8 / 25)) ∧ Real.cos (Real.pi * (8 / 25)) ≤ 537 / 1000) ∧
    (982 / 1000 ≤ Real.sin (Real.pi * (11 / 25))) ∧
    (Real.cos (Real.pi * (6 / 25)) ≤ 730 / 1000) := by
  have hcos : -107 / 1000 ≤ Real.cos (Real.pi * (267 / 500)) := by
    rw [show Real.pi * (267 / 500) = Real.pi * (17 / 500) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
    linarith [(sin_cos_pi_rat (q := 17 / 500) (by norm_num) (by norm_num)).2.1 (107 / 1000) (by
        norm_num)]
  exact ⟨(sin_cos_pi_rat (q := 11 / 25) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num),
    (sin_cos_pi_rat (q := 6 / 25) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num),
    (sin_cos_pi_rat (q := 9 / 40) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num),
    ⟨(sin_cos_pi_rat (q := 3 / 25) (by norm_num) (by norm_num)).1 _ (by norm_num),
      (sin_cos_pi_rat (q := 3 / 25) (by norm_num) (by norm_num)).2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 3 / 25) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num)⟩,
    ⟨(sin_cos_pi_rat (q := 19 / 50) (by norm_num) (by norm_num)).1 _ (by norm_num),
      (sin_cos_pi_rat (q := 19 / 50) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num)⟩,
    (sin_cos_pi_rat (q := 17 / 50) (by norm_num) (by norm_num)).1 _ (by norm_num),
    ⟨(sin_cos_pi_rat (q := 11 / 50) (by norm_num) (by norm_num)).1 _ (by norm_num),
      (sin_cos_pi_rat (q := 11 / 50) (by norm_num) (by norm_num)).2.1 _ (by norm_num)⟩,
    ⟨(sin_cos_pi_rat (q := 13 / 50) (by norm_num) (by norm_num)).1 _ (by norm_num),
      (sin_cos_pi_rat (q := 13 / 50) (by norm_num) (by norm_num)).2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 13 / 50) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 13 / 50) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num)⟩,
    (sin_cos_pi_rat (q := 6 / 25) (by norm_num) (by norm_num)).1 _ (by norm_num),
    (sin_cos_pi_rat (q := 9 / 50) (by norm_num) (by norm_num)).1 _ (by norm_num),
    (sin_cos_pi_rat (q := 93 / 500) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num),
    hcos,
    ⟨(sin_cos_pi_rat (q := 32 / 125) (by norm_num) (by norm_num)).2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 32 / 125) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num)⟩,
    ⟨(sin_cos_pi_rat (q := 2 / 25) (by norm_num) (by norm_num)).2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 2 / 25) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num)⟩,
    ⟨(sin_cos_pi_rat (q := 1 / 5) (by norm_num) (by norm_num)).2.1 _ (by norm_num),
      (sin_cos_pi_rat (q := 1 / 5) (by norm_num) (by norm_num)).2.2.1 _ (by norm_num)⟩,
    (sin_cos_pi_rat (q := 2 / 5) (by norm_num) (by norm_num)).1 _ (by norm_num),
    ⟨(sin_cos_pi_rat (q := 8 / 25) (by norm_num) (by norm_num)).1 _ (by norm_num),
      (sin_cos_pi_rat (q := 8 / 25) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num)⟩,
    (sin_cos_pi_rat (q := 11 / 25) (by norm_num) (by norm_num)).1 _ (by norm_num),
    (sin_cos_pi_rat (q := 6 / 25) (by norm_num) (by norm_num)).2.2.2 _ (by norm_num)⟩

/-- A bound `cosh u - 1 ≤ u² κ` for `|u| ≤ U ≤ 1`. -/
theorem cosh_sub_one_le {u U : ℝ} (hu : |u| ≤ U) (hU : U ≤ 1) :
    Real.cosh u - 1 ≤
      u ^ 2 * (1 / 2 + U ^ 2 / 24 + U ^ 4 / 720 + U ^ 6 / 40320 + U ^ 7 / 326592) := by
  have h1 := abs_le.1 (abs_exp_sub_expSum_le (hu.trans hU))
  have h2 := abs_le.1 (abs_exp_sub_expSum_le (r := -u) (by rw [abs_neg]; exact hu.trans hU))
  rw [abs_neg] at h2
  simp only [expSum] at h1 h2
  have hk : ∀ k, |u| ^ k ≤ U ^ k := fun k => pow_le_pow_left₀ (abs_nonneg u) hu k
  have h := mul_le_mul_of_nonneg_left
    (show |u| ^ 2 / 24 + |u| ^ 4 / 720 + |u| ^ 6 / 40320 + |u| ^ 7 / 326592 ≤
        U ^ 2 / 24 + U ^ 4 / 720 + U ^ 6 / 40320 + U ^ 7 / 326592 by
      linarith [hk 2, hk 4, hk 6, hk 7]) (sq_nonneg u)
  rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, show |u| ^ 6 = (|u| ^ 2) ^ 3 by ring, sq_abs] at h
  rw [show |u| ^ 9 = |u| ^ 2 * |u| ^ 7 by ring, sq_abs] at h1 h2
  rw [Real.cosh_eq]
  linarith

/-- Hyperbolic cosines and exponentials at the heights of the saddle. -/
theorem heights_values {η ζ : ℝ} (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) :
    (11745 / 10000 ≤ Real.cosh (2 * Real.pi * η) ∧ Real.cosh (2 * Real.pi * η) ≤ 11756 / 10000) ∧
    (1066 / 1000 ≤ Real.cosh (2 * Real.pi * ζ) ∧ Real.cosh (2 * Real.pi * ζ) ≤ 10666 / 10000) ∧
    (148 / 100 ≤ Real.cosh (2 * Real.pi * (η - ζ)) ∧
      Real.cosh (2 * Real.pi * (η - ζ)) ≤ 1483 / 1000) ∧
    (1435 / 1000 ≤ Real.exp (2 * Real.pi * ζ) ∧ Real.exp (2 * Real.pi * ζ) ≤ 14373 / 10000) ∧
    (11499 / 10000 ≤ Real.exp (2 * Real.pi * (2 * ζ + η)) ∧
      Real.exp (2 * Real.pi * (2 * ζ + η)) ≤ 11530 / 10000) := by
  obtain ⟨a1, a2⟩ := hη
  obtain ⟨b1, b2⟩ := hζ
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp := Real.pi_pos
  have up : ∀ {u U : ℝ}, |u| ≤ U → U ≤ 1 → Real.cosh u ≤ 1 + U ^ 2 * (1 / 2 + U ^ 2 / 24 +
      U ^ 4 / 720 + U ^ 6 / 40320 + U ^ 7 / 326592) := fun {u U} hu hU => by
    have h := cosh_sub_one_le hu hU
    have hU0 := (abs_nonneg _).trans hu
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 2)
      (show (0 : ℝ) ≤ 1 / 2 + U ^ 2 / 24 + U ^ 4 / 720 + U ^ 6 / 40320 + U ^ 7 / 326592 by
        positivity)
    rw [sq_abs] at this
    linarith
  have low : ∀ {u L : ℝ}, 0 ≤ L → L ≤ |u| → L ≤ 1 →
      1 + L ^ 2 / 2 + L ^ 4 / 24 + L ^ 6 / 720 + L ^ 8 / 40320 - L ^ 9 / 326592 ≤ Real.cosh u := by
    intro u L h0 hL hL1
    have e1 := abs_le.1 (abs_exp_sub_expSum_le (r := L) (by rwa [abs_of_nonneg h0]))
    have e2 := abs_le.1 (abs_exp_sub_expSum_le (r := -L) (by rwa [abs_neg, abs_of_nonneg h0]))
    rw [abs_of_nonneg h0] at e1
    rw [abs_neg, abs_of_nonneg h0] at e2
    simp only [expSum] at e1 e2
    refine le_trans ?_ (Real.cosh_le_cosh.2 (show |L| ≤ |u| by rwa [abs_of_nonneg h0]))
    rw [Real.cosh_eq]
    linarith
  have x1 : (58307 / 100000 : ℝ) ≤ |2 * Real.pi * η| ∧ |2 * Real.pi * η| ≤ 58372 / 100000 := by
    rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith
  have x2 : (3619 / 10000 : ℝ) ≤ |2 * Real.pi * ζ| ∧ |2 * Real.pi * ζ| ≤ 36255 / 100000 := by
    rw [abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith
  have x3 : (94499 / 100000 : ℝ) ≤ |2 * Real.pi * (η - ζ)| ∧
      |2 * Real.pi * (η - ζ)| ≤ 94626 / 100000 := by
    rw [abs_of_nonpos (by nlinarith)]
    constructor <;> nlinarith
  have y2 : (3619 / 10000 : ℝ) ≤ 2 * Real.pi * ζ ∧ 2 * Real.pi * ζ ≤ 36255 / 100000 := by
    constructor <;> nlinarith
  have y3 : (14011 / 100000 : ℝ) ≤ 2 * Real.pi * (2 * ζ + η) ∧
      2 * Real.pi * (2 * ζ + η) ≤ 14201 / 100000 := by
    constructor <;> nlinarith
  have eup : ∀ {u U : ℝ}, u ≤ U → |U| ≤ 1 → Real.exp u ≤ expSum U + |U| ^ 9 / 326592 :=
    fun hu hU => (Real.exp_le_exp.2 hu).trans (by linarith [(abs_le.1 (abs_exp_sub_expSum_le
        hU)).2])
  have elow : ∀ {u L : ℝ}, L ≤ u → |L| ≤ 1 → expSum L - |L| ^ 9 / 326592 ≤ Real.exp u :=
    fun hu hU => le_trans (by linarith [(abs_le.1 (abs_exp_sub_expSum_le hU)).1])
      (Real.exp_le_exp.2 hu)
  refine ⟨⟨le_trans ?_ (low ?_ x1.1 ?_), (up x1.2 ?_).trans ?_⟩,
    ⟨le_trans ?_ (low ?_ x2.1 ?_), (up x2.2 ?_).trans ?_⟩,
    ⟨le_trans ?_ (low ?_ x3.1 ?_), (up x3.2 ?_).trans ?_⟩,
    ⟨le_trans ?_ (elow y2.1 ?_), (eup y2.2 ?_).trans ?_⟩,
    le_trans ?_ (elow y3.1 ?_), (eup y3.2 ?_).trans ?_⟩ <;> norm_num [expSum, abs_le]

/-- Curvature beyond the middle. -/
theorem curvature_eq_right (a b : ℝ) :
    curvature a b = -(Real.pi * Real.sin (Real.pi * (2 * a - 1)) /
      (Real.cosh (2 * Real.pi * b) + Real.cos (Real.pi * (2 * a - 1)))) := by
  rw [curvature, show 2 * Real.pi * a = Real.pi * (2 * a - 1) + Real.pi by ring, Real.sin_add_pi,
    Real.cos_add_pi, mul_neg, neg_div, sub_neg_eq_add]

/-- An upper bound of the negative curvature beyond the middle. -/
theorem neg_curvature_le {a b T S c D : ℝ} (ha : 1 / 2 ≤ a) (hT : 2 * a - 1 ≤ T) (hT1 : T ≤ 1)
    (hS : Real.sin (Real.pi * (2 * a - 1)) ≤ S) (hc : c ≤ Real.cos (Real.pi * T))
    (hD : D ≤ Real.cosh (2 * Real.pi * b)) (hpos : 0 < D + c) :
    -curvature a b ≤ Real.pi * S / (D + c) := by
  have hs : 0 ≤ Real.sin (Real.pi * (2 * a - 1)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith))
  rw [curvature_eq_right, neg_neg]
  exact div_le_div₀ (mul_nonneg Real.pi_pos.le (hs.trans hS))
    (mul_le_mul_of_nonneg_left hS Real.pi_pos.le) hpos
    (by linarith [cos_pi_mul_le (show 0 ≤ 2 * a - 1 by linarith) hT hT1])

/-- A lower bound of the negative curvature beyond the middle. -/
theorem le_neg_curvature {a b t₁ s c D : ℝ} (ht : 0 ≤ t₁) (h1 : t₁ ≤ 2 * a - 1)
    (h2 : 2 * a - 1 < 1) (hs0 : 0 ≤ s) (hs : s ≤ Real.sin (Real.pi * (2 * a - 1)))
    (hc : Real.cos (Real.pi * t₁) ≤ c) (hD : Real.cosh (2 * Real.pi * b) ≤ D) :
    Real.pi * s / (D + c) ≤ -curvature a b := by
  rw [curvature_eq_right, neg_neg]
  refine div_le_div₀ (mul_nonneg Real.pi_pos.le (hs0.trans hs))
    (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) ?_
    (by linarith [cos_pi_mul_le ht h1 h2.le])
  have : Real.cos (Real.pi * (2 * a - 1)) > -1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (ht.trans h1)) le_rfl
      (by nlinarith [Real.pi_pos])
    rwa [Real.cos_pi] at this
  linarith [Real.one_le_cosh (2 * Real.pi * b)]

/-- A lower bound of the curvature on an interval where it may change sign only outside. -/
theorem le_curvature_mid {a b t₁ t₂ s c D : ℝ} (ht₁ : 0 ≤ t₁) (h1 : t₁ ≤ 2 * a) (h2 : 2 * a ≤ t₂)
    (ht₂ : t₂ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ Real.sin (Real.pi * t₁))
    (hs2 : s ≤ Real.sin (Real.pi * t₂)) (hc : c ≤ Real.cos (Real.pi * t₂))
    (hD : Real.cosh (2 * Real.pi * b) ≤ D) (hpos : 0 < a) :
    Real.pi * s / (D - c) ≤ curvature a b := by
  rw [curvature, show 2 * Real.pi * a = Real.pi * (2 * a) by ring]
  have hs := le_sin_pi_mul ht₁ h1 h2 ht₂ hs1 hs2
  refine div_le_div₀ (mul_nonneg Real.pi_pos.le (hs0.trans hs))
    (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) ?_ (by
        linarith [cos_pi_mul_le (ht₁.trans h1) h2 ht₂])
  have := FiveTwo.cos_two_pi_mul_lt_one hpos (by linarith)
  rw [show 2 * Real.pi * a = Real.pi * (2 * a) by ring] at this
  linarith [Real.one_le_cosh (2 * Real.pi * b)]

/-- A quadratic form `A a² + B b² + C (a - b)²` with positive discriminant is non-negative. -/
theorem quad_nonneg {A B C : ℝ} (h1 : 0 < A + C) (h2 : C ^ 2 ≤ (A + C) * (B + C)) (a b : ℝ) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * (a - b) ^ 2 := by
  refine nonneg_of_mul_nonneg_right ?_ h1
  linarith [sq_nonneg ((A + C) * a - C * b),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg b),
    show (A + C) * (A * a ^ 2 + B * b ^ 2 + C * (a - b) ^ 2) =
      ((A + C) * a - C * b) ^ 2 + ((A + C) * (B + C) - C ^ 2) * b ^ 2 by ring]

variable {x y η ζ : ℝ}

/-- The coefficient of the first variable near the saddle. -/
theorem le_neg_curvature_band (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000)) (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000))
        :
    (651 / 100 : ℝ) ≤ -3 * curvature x η := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨⟨-, hC1⟩, ⟨hC2, -⟩, ⟨-, hC3⟩, -, -⟩ := heights_values hη hζ
  obtain ⟨c1125, -, -, -, -, -, -, ⟨-, s1350, c1350, -⟩, s625, -, -, -, -, ⟨s225, c225⟩,
    ⟨s15, c15⟩, s25, ⟨s825, c825⟩, s1125, c625⟩ := trig_values
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hs := le_sin_pi_mul (t := 2 * x - 1) (a := 14 / 25) (b := 19 / 25) (s := 684 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (14 / 25) = Real.pi * (11 / 25) by ring]
        linarith)
    (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (19 / 25) = Real.pi * (6 / 25) by ring]
        exact s625)
  have h14 : Real.cos (Real.pi * (14 / 25)) ≤ -187 / 1000 := by
    rw [show Real.pi * (14 / 25) = Real.pi - Real.pi * (11 / 25) by ring, Real.cos_pi_sub]
    have := sin_cos_pi_mul_mem (q := 11 / 25) (a := 1382300 / 1000000) (b := 1382301 / 1000000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
    norm_num at this
    linarith [this.2.1]
  have h := le_neg_curvature (t₁ := 14 / 25) (c := -187 / 1000) (by norm_num) (by linarith)
    (by linarith) (by norm_num) hs h14 hC1
  rw [div_le_iff₀ (by norm_num)] at h
  nlinarith

/-- The coefficients of the other variables near the saddle. -/
theorem exists_band_coefficients (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000)) (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000))
    (hw : y - x / 2 ∈ Icc (3 / 50 : ℝ) (19 / 100)) :
    ∃ B C : ℝ, B ≤ curvature y ζ ∧ C ≤ curvature (x - y) (η - ζ) ∧
      0 < 651 / 100 - 1 / 20 + C ∧
        C ^ 2 ≤ (651 / 100 - 1 / 20 + C) * (B - 1 / 20 + C) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨⟨-, hC1⟩, ⟨hC2, -⟩, ⟨-, hC3⟩, -, -⟩ := heights_values hη hζ
  obtain ⟨c1125, -, -, -, -, -, -, ⟨-, s1350, c1350, -⟩, s625, -, -, -, -, ⟨s225, c225⟩,
    ⟨s15, c15⟩, s25, ⟨s825, c825⟩, s1125, c625⟩ := trig_values
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hC : ∀ Z : ℝ, x - y ≤ Z → Z ≤ 1 / 2 → ∀ s c : ℝ, 0 ≤ s →
      s ≤ Real.sin (Real.pi * (2 / 5)) → s ≤ Real.sin (Real.pi * (2 * Z)) →
      c ≤ Real.cos (Real.pi * (2 * Z)) →
      Real.pi * s / (1483 / 1000 - c) ≤ curvature (x - y) (η - ζ) := fun Z hZ hZ' s c hs h1 h2 h3 =>
    le_curvature_mid (t₁ := 2 / 5) (t₂ := 2 * Z) (by norm_num) (by linarith) (by linarith)
      (by linarith) hs h1 h2 h3 hC3 (by linarith)
  have h38 : 97 / 100 ≤ curvature (x - y) (η - ζ) := by
    have h := hC (19 / 50) (by linarith) (by norm_num) (684 / 1000) (-730 / 1000) (by norm_num)
      (by linarith)
      (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (2 * (19 / 50)) =
          Real.pi * (6 / 25) by ring]
          exact s625)
      (by rw [show Real.pi * (2 * (19 / 50)) = Real.pi - Real.pi * (6 / 25) by ring,
          Real.cos_pi_sub]
          linarith)
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  rcases le_total y (1 / 2) with c1 | c1
  · refine ⟨0, 97 / 100, ?_, h38, by norm_num, by norm_num⟩
    rcases c1.eq_or_lt with e | e
    · simp [curvature, e, show 2 * Real.pi * (2 : ℝ)⁻¹ = Real.pi by ring]
    · exact FiveTwo.curvature_nonneg (by linarith) e ζ
  have hB : ∀ T S c : ℝ, 2 * y - 1 ≤ T → T ≤ 1 / 2 → Real.sin (Real.pi * T) ≤ S →
      c ≤ Real.cos (Real.pi * T) → 0 < 1066 / 1000 + c →
      -(Real.pi * S / (1066 / 1000 + c)) ≤ curvature y ζ := fun T S c h1 h1' h2 h3 h4 => by
    have := neg_curvature_le c1 h1 (by linarith) ((Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith)).trans h2) h3 hC2 h4
    linarith
  rcases le_total y (27 / 50) with c2 | c2
  · refine ⟨-(385 / 1000), 97 / 100, le_trans ?_ (hB (2 / 25) _ _ (by linarith) (by norm_num)
      s225 c225 (by norm_num)), h38, by norm_num, by norm_num⟩
    rw [neg_le_neg_iff, div_le_iff₀ (by norm_num)]
    linarith
  rcases le_total y (3 / 5) with c3 | c3
  · refine ⟨-(988 / 1000), 1310 / 1000, le_trans ?_ (hB (1 / 5) _ _ (by linarith) (by norm_num)
      s15 c15 (by norm_num)), le_trans ?_ (hC (17 / 50) (by linarith) (by norm_num)
        (843 / 1000) (-537 / 1000) (by norm_num) (by linarith)
        (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (2 * (17 / 50)) =
            Real.pi * (8 / 25) by ring]
            exact s825)
        (by rw [show Real.pi * (2 * (17 / 50)) = Real.pi - Real.pi * (8 / 25) by ring,
            Real.cos_pi_sub]
            linarith)), by norm_num, by norm_num⟩
    · rw [neg_le_neg_iff, div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
  · refine ⟨-(1312 / 1000), 1785 / 1000, le_trans ?_ (hB (13 / 50) _ _ (by linarith)
      (by norm_num) s1350 c1350 (by norm_num)), le_trans ?_ (hC (7 / 25) (by linarith)
        (by norm_num) (951 / 1000) (-1875 / 10000) (by norm_num) s25
        (by rw [← Real.sin_pi_sub, show Real.pi - Real.pi * (2 * (7 / 25)) =
            Real.pi * (11 / 25) by ring]
            linarith)
        (by rw [show Real.pi * (2 * (7 / 25)) = Real.pi - Real.pi * (11 / 25) by ring,
            Real.cos_pi_sub]
            linarith)), by norm_num, by norm_num⟩
    · rw [neg_le_neg_iff, div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith

/-- The plane is uniformly concave near the saddle. -/
theorem le_formQ_band (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000)) (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000))
    (hw : y - x / 2 ∈ Icc (3 / 50 : ℝ) (19 / 100))
    (a b : ℝ) : 1 / 20 * (a ^ 2 + b ^ 2) ≤ formQ x y η ζ a b := by
  have hA := le_neg_curvature_band hx hη hζ
  obtain ⟨B, C, hB, hC', hdet⟩ := exists_band_coefficients hx hη hζ hw
  have := quad_nonneg hdet.1 hdet.2 a b
  rw [formQ]
  linarith [mul_le_mul_of_nonneg_right hA (sq_nonneg a),
      mul_le_mul_of_nonneg_right hB (sq_nonneg b),
    mul_le_mul_of_nonneg_right hC' (sq_nonneg (a - b))]

/-- To the left of `0.78` the plane rises towards the saddle in `x`. -/
theorem re_potentialFst_pos (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) (hy : 0 < y) (hyx : y < x)
    (hx : 63 / 100 ≤ x) (hx' : x ≤ 39 / 50) :
    0 < (potentialFst (x + η * I) (y + ζ * I)).re := by
  obtain ⟨⟨hC1, -⟩, -, ⟨-, hC3⟩, ⟨hE, -⟩, -⟩ := heights_values hη hζ
  obtain ⟨c11, -⟩ := trig_values
  rw [re_potentialFst hy hyx (by linarith)]
  have hcx : Real.cos (2 * Real.pi * x) ≤ 1875 / 10000 := by
    rw [← Real.cos_two_pi_sub, show 2 * Real.pi - 2 * Real.pi * x = Real.pi * (2 - 2 * x) by ring]
    exact (cos_pi_mul_le (a := 11 / 25) (by norm_num) (by linarith) (by
        linarith [Real.pi_pos]) |>.trans'
      le_rfl).trans c11
  have hcz := Real.neg_one_le_cos (2 * Real.pi * (x - y))
  have hA : (19 / 10 : ℝ) ≤ 2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x)) := by
    linarith
  have hB : 2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y))) ≤ 5 := by
    linarith
  have hB0 : 0 < 2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y))) :=
    mul_pos two_pos (FiveTwo.curvature_den_pos (by linarith) (by linarith) _)
  have hlt : 2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y))) <
      (2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x))) ^ 3 *
        Real.exp (2 * Real.pi * ζ) := by
    have := mul_le_mul (pow_le_pow_left₀ (n := 3) (by norm_num) hA) hE (by norm_num)
      (pow_nonneg (by linarith) 3)
    norm_num at this ⊢
    linarith
  have := Real.log_lt_log hB0 hlt
  rw [Real.log_mul (pow_ne_zero 3 (by linarith)) (Real.exp_ne_zero _), Real.log_exp, Real.log_pow]
    at this
  push_cast at this
  linarith

/-- To the right of `0.88` the plane falls away from the saddle in `x`. -/
theorem re_potentialFst_neg (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) (hy : 0 < y) (hz : 9 / 80 ≤ x - y)
    (hz' : x - y ≤ 71 / 80) (hx : 22 / 25 ≤ x) (hx' : x < 1) :
    (potentialFst (x + η * I) (y + ζ * I)).re < 0 := by
  obtain ⟨⟨-, hC1⟩, -, ⟨hC3, -⟩, ⟨-, hE⟩, -⟩ := heights_values hη hζ
  obtain ⟨-, c625, c5625, -⟩ := trig_values
  rw [re_potentialFst hy (by linarith) hx']
  have hcx : 7289 / 10000 ≤ Real.cos (2 * Real.pi * x) := by
    rw [← Real.cos_two_pi_sub, show 2 * Real.pi - 2 * Real.pi * x = Real.pi * (2 - 2 * x) by ring]
    exact c625.trans (cos_pi_mul_le (by linarith) (by linarith) (by norm_num))
  have hcz : Real.cos (2 * Real.pi * (x - y)) ≤ 7605 / 10000 := by
    rcases le_total (x - y) (1 / 2) with h | h
    · rw [show 2 * Real.pi * (x - y) = Real.pi * (2 * (x - y)) by ring]
      exact (cos_pi_mul_le (a := 9 / 40) (by norm_num) (by linarith) (by linarith)).trans c5625
    · rw [← Real.cos_two_pi_sub,
        show 2 * Real.pi - 2 * Real.pi * (x - y) = Real.pi * (2 - 2 * (x - y)) by ring]
      exact (cos_pi_mul_le (a := 9 / 40) (by norm_num) (by linarith) (by linarith)).trans c5625
  have hA : 2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x)) ≤ 8935 / 10000 := by
    linarith
  have hA0 : 0 < 2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x)) :=
    mul_pos two_pos (FiveTwo.curvature_den_pos (by linarith) hx' _)
  have hlt : (2 * (Real.cosh (2 * Real.pi * η) - Real.cos (2 * Real.pi * x))) ^ 3 *
      Real.exp (2 * Real.pi * ζ) <
        2 * (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x - y))) := by
    have := mul_le_mul (pow_le_pow_left₀ (n := 3) hA0.le hA) hE (Real.exp_pos _).le (by norm_num)
    norm_num at this ⊢
    linarith
  have := Real.log_lt_log (mul_pos (pow_pos hA0 3) (Real.exp_pos _)) hlt
  rw [Real.log_mul (pow_ne_zero 3 hA0.ne') (Real.exp_ne_zero _), Real.log_exp, Real.log_pow] at this
  push_cast at this
  linarith

/-- The derivative in the second variable is half the logarithm of a ratio linear in the cosines. -/
theorem re_potentialSnd_eq {w : ℝ} (hy : 0 < x / 2 + w) (hyx : x / 2 + w < x) (hx : x < 1)
    (η ζ : ℝ) :
    0 < Real.cosh (2 * Real.pi * ζ) - Real.cos (2 * Real.pi * (x / 2 + w)) ∧
    0 < Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x / 2 - w)) ∧
    (potentialSnd (x + η * I) ((x / 2 + w : ℝ) + ζ * I)).re =
      Real.log ((Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x / 2 - w))) *
        Real.exp (2 * Real.pi * (2 * ζ + η)) /
          (Real.cosh (2 * Real.pi * ζ) - Real.cos (2 * Real.pi * (x / 2 + w)))) / 2 ∧
    (Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x / 2 - w))) *
        Real.exp (2 * Real.pi * (2 * ζ + η)) -
          (Real.cosh (2 * Real.pi * ζ) - Real.cos (2 * Real.pi * (x / 2 + w))) =
      (Real.exp (2 * Real.pi * (2 * ζ + η)) * Real.cosh (2 * Real.pi * (η - ζ)) -
        Real.cosh (2 * Real.pi * ζ)) -
      (Real.exp (2 * Real.pi * (2 * ζ + η)) - 1) *
        (Real.cos (Real.pi * x) * Real.cos (Real.pi * (2 * w))) -
      (Real.exp (2 * Real.pi * (2 * ζ + η)) + 1) *
        (Real.sin (Real.pi * x) * Real.sin (Real.pi * (2 * w))) := by
  have h1 := FiveTwo.curvature_den_pos hy (by linarith) ζ
  have h2 := FiveTwo.curvature_den_pos (x := x / 2 - w) (by linarith) (by linarith) (η - ζ)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [re_potentialSnd hy hyx hx, show x - (x / 2 + w) = x / 2 - w by ring,
      Real.log_mul two_ne_zero h1.ne', Real.log_mul two_ne_zero h2.ne',
      Real.log_div (mul_ne_zero h2.ne' (Real.exp_ne_zero _)) h1.ne',
      Real.log_mul h2.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  · rw [show 2 * Real.pi * (x / 2 + w) = Real.pi * x + Real.pi * (2 * w) by ring,
      show 2 * Real.pi * (x / 2 - w) = Real.pi * x - Real.pi * (2 * w) by ring, Real.cos_add,
      Real.cos_sub]
    ring

/-- Above the middle band the plane falls in `y`. -/
theorem re_potentialSnd_neg {w : ℝ} (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hw : 19 / 100 ≤ w) (hw' : w ≤ 33 / 100) :
    (potentialSnd (x + η * I) ((x / 2 + w : ℝ) + ζ * I)).re < 0 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨h1, h2, he, hnum⟩ := re_potentialSnd_eq (x := x) (w := w) (by linarith) (by linarith)
    (by linarith) η ζ
  obtain ⟨-, ⟨hZ, -⟩, ⟨-, hT⟩, -, hK1, hK2⟩ := heights_values hη hζ
  obtain ⟨-, -, -, ⟨s375, -, c375⟩, ⟨s1875, c1875⟩, s17, -⟩ := trig_values
  have hp := Real.pi_pos
  have hsS : 3681 / 10000 ≤ Real.sin (Real.pi * x) := by
    rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact le_sin_pi_mul (a := 3 / 25) (b := 22 / 100) (by norm_num) (by linarith) (by linarith)
      (by norm_num) s375 (s375.trans (sin_pi_mul_le (by linarith) (by linarith) (by linarith)))
  have hcS : -(93 / 100) ≤ Real.cos (Real.pi * x) := by
    rw [← neg_le, ← Real.cos_pi_sub, ← mul_one_sub]
    exact (cos_pi_mul_le (a := 3 / 25) (by norm_num) (by linarith) (by linarith)).trans c375
  have hcS' : Real.cos (Real.pi * x) ≤ 0 :=
    cos_pi_mul_nonpos (by linarith) (by linarith)
  rw [he]
  refine div_neg_of_neg_of_pos (Real.log_neg (div_pos (mul_pos h2 (Real.exp_pos _)) h1) ?_) two_pos
  rw [div_lt_one h1, ← sub_neg, hnum]
  have hKT := mul_le_mul hK2 hT ((Real.one_le_cosh _).trans' zero_le_one) (by norm_num)
  rcases le_total w (1 / 4) with h | h
  · have hsD : 9295 / 10000 ≤ Real.sin (Real.pi * (2 * w)) :=
      s1875.trans (sin_pi_mul_le (by linarith) (by linarith) (by linarith))
    have hcD : Real.cos (Real.pi * (2 * w)) ≤ 3685 / 10000 :=
      (cos_pi_mul_le (by norm_num) (by linarith) (by linarith)).trans c1875
    have hcD' : 0 ≤ Real.cos (Real.pi * (2 * w)) := cos_pi_mul_nonneg (by linarith)
      (by linarith)
    have e1 : -(Real.cos (Real.pi * x) * Real.cos (Real.pi * (2 * w))) ≤ 93 / 100 * (3685 / 10000)
        :=
      by
        rw [← neg_mul]
        exact mul_le_mul (by linarith) hcD hcD' (by norm_num)
    have e2 := mul_le_mul (show 21499 / 10000 ≤ Real.exp (2 * Real.pi * (2 * ζ + η)) + 1 by
        linarith)
      (mul_le_mul hsS hsD (by norm_num) (by linarith)) (by norm_num) (by linarith)
    have e3 := mul_le_mul (show Real.exp (2 * Real.pi * (2 * ζ + η)) - 1 ≤ 1530 / 10000 by linarith)
      e1 (by
        rw [← neg_mul]
        exact mul_nonneg (by linarith) hcD') (by norm_num)
    linarith
  · have hsD : 875 / 1000 ≤ Real.sin (Real.pi * (2 * w)) := by
      rw [← Real.sin_pi_sub, ← mul_one_sub]
      exact s17.trans (sin_pi_mul_le (by linarith) (by linarith) (by linarith))
    have hcD : Real.cos (Real.pi * (2 * w)) ≤ 0 :=
      cos_pi_mul_nonpos (by linarith) (by linarith)
    have e2 := mul_le_mul (show 21499 / 10000 ≤ Real.exp (2 * Real.pi * (2 * ζ + η)) + 1 by
        linarith)
      (mul_le_mul hsS hsD (by norm_num) (by linarith)) (by norm_num) (by linarith)
    have e3 := mul_nonneg (show 0 ≤ Real.exp (2 * Real.pi * (2 * ζ + η)) - 1 by linarith)
      (mul_nonneg_of_nonpos_of_nonpos hcS' hcD)
    linarith

/-- Below the middle band the plane rises in `y`. -/
theorem re_potentialSnd_pos {w : ℝ} (hη : η ∈ Icc (-929 / 10000 : ℝ) (-928 / 10000))
    (hζ : ζ ∈ Icc (576 / 10000 : ℝ) (577 / 10000)) (hx : x ∈ Icc (39 / 50 : ℝ) (22 / 25))
    (hy : 0 < x / 2 + w) (hw : -(39 / 100) ≤ w) (hw' : w ≤ 3 / 50) :
    0 < (potentialSnd (x + η * I) ((x / 2 + w : ℝ) + ζ * I)).re ∧
      (w ≤ 0 → 115 / 1000 ≤ (potentialSnd (x + η * I) ((x / 2 + w : ℝ) + ζ * I)).re) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨h1, h2, he, hnum⟩ := re_potentialSnd_eq (x := x) (w := w) hy (by linarith) (by linarith)
    η ζ
  obtain ⟨-, ⟨-, hZ⟩, ⟨hT, -⟩, -, hK1, hK2⟩ := heights_values hη hζ
  obtain ⟨-, -, -, ⟨s375, s375', -⟩, -, -, ⟨s6875, s6875'⟩, -⟩ := trig_values
  have hp := Real.pi_pos
  set K := Real.exp (2 * Real.pi * (2 * ζ + η))
  set T := Real.cosh (2 * Real.pi * (η - ζ)) - Real.cos (2 * Real.pi * (x / 2 - w))
  set Y := Real.cosh (2 * Real.pi * ζ) - Real.cos (2 * Real.pi * (x / 2 + w))
  have hKT := mul_le_mul hK1 hT (by norm_num) (Real.exp_pos _).le
  have hY : Y ≤ 20666 / 10000 := by
    simp only [Y]
    linarith [Real.neg_one_le_cos (2 * Real.pi * (x / 2 + w))]
  have hcS : Real.cos (Real.pi * x) ≤ 0 :=
    cos_pi_mul_nonpos (by linarith) (by linarith)
  have hsS : 0 ≤ Real.sin (Real.pi * x) := (sin_pi_mul_pos (by linarith) (by linarith)).le
  have hsS' : Real.sin (Real.pi * x) ≤ 6378 / 10000 := by
    rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact (sin_pi_mul_le (by linarith) (by linarith) (by linarith)).trans s6875'
  have hcase : 0 < T * K - Y ∧ (w ≤ 0 → 635 / 1000 ≤ T * K - Y) := by
    rw [hnum]
    rcases le_total 0 w with h | h
    · have hcD : 0 ≤ Real.cos (Real.pi * (2 * w)) :=
        cos_pi_mul_nonneg (by linarith) (by linarith)
      have hsD0 : 0 ≤ Real.sin (Real.pi * (2 * w)) :=
        sin_pi_mul_nonneg (by linarith) (by linarith)
      have hsD : Real.sin (Real.pi * (2 * w)) ≤ 3683 / 10000 :=
        (sin_pi_mul_le (by linarith) (by linarith) (by linarith)).trans s375'
      have e2 := mul_le_mul (show K + 1 ≤ 21530 / 10000 by linarith)
        (mul_le_mul hsS' hsD hsD0 (by norm_num)) (mul_nonneg hsS hsD0) (by norm_num)
      have e3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K - 1 by linarith)
        (mul_nonpos_of_nonpos_of_nonneg hcS hcD)
      refine ⟨by linarith, fun h' => ?_⟩
      have : Real.sin (Real.pi * (2 * w)) = 0 := by rw [le_antisymm h' h]; simp
      have e4 : (K + 1) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * (2 * w))) = 0 := by
          simp [this]
      linarith
    · have hsD : Real.sin (Real.pi * (2 * w)) ≤ 0 :=
        by simpa using sin_pi_mul_nonneg (t := -(2 * w)) (by linarith) (by linarith)
      have hq : 635 / 1000 ≤ K * Real.cosh (2 * Real.pi * (η - ζ)) - Real.cosh (2 * Real.pi * ζ) -
          (K - 1) * (Real.cos (Real.pi * x) * Real.cos (Real.pi * (2 * w))) -
          (K + 1) * (Real.sin (Real.pi * x) * Real.sin (Real.pi * (2 * w))) := by
        rcases le_total (-(1 / 4)) w with g | g
        · have hcD : 0 ≤ Real.cos (Real.pi * (2 * w)) :=
            cos_pi_mul_nonneg (by linarith) (by linarith)
          linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K - 1 by linarith)
              (mul_nonpos_of_nonpos_of_nonneg hcS hcD),
            mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K + 1 by linarith)
              (mul_nonpos_of_nonneg_of_nonpos hsS hsD)]
        · have hsD' : Real.sin (Real.pi * (2 * w)) ≤ -(637 / 1000) := by
            have : 637 / 1000 ≤ Real.sin (Real.pi * (-(2 * w))) :=
              le_sin_pi_mul (a := 11 / 50) (b := 39 / 50) (by norm_num) (by linarith) (by linarith)
                (by norm_num) s6875
                (by rw [show Real.pi * (39 / 50) = Real.pi - Real.pi * (11 / 50) by ring,
                    Real.sin_pi_sub]
                    exact s6875)
            rw [mul_neg, Real.sin_neg] at this
            linarith
          have hsS2 : 3681 / 10000 ≤ Real.sin (Real.pi * x) := by
            rw [← Real.sin_pi_sub, ← mul_one_sub]
            exact le_sin_pi_mul (a := 3 / 25) (b := 11 / 50) (by norm_num) (by linarith) (by
                linarith)
              (by norm_num) s375 (by linarith)
          have hpr : Real.cos (Real.pi * x) * Real.cos (Real.pi * (2 * w)) ≤ 1 :=
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
          have e2 := mul_le_mul (show 21499 / 10000 ≤ K + 1 by linarith)
            (mul_le_mul hsS2 (le_neg.1 hsD') (by norm_num) hsS) (by norm_num) (by linarith)
          have e3 := mul_le_mul_of_nonneg_left hpr (show 0 ≤ K - 1 by linarith)
          linarith
      exact ⟨by linarith, fun _ => hq⟩
  obtain ⟨c1, c2⟩ := hcase
  have hpos : 1 < T * K / Y := (one_lt_div h1).2 (by linarith)
  rw [he]
  refine ⟨div_pos (Real.log_pos hpos) two_pos, fun hw0 => ?_⟩
  have hge : (1307 / 1000 : ℝ) ≤ T * K / Y := by
    rw [le_div_iff₀ h1]
    linarith [c2 hw0]
  have := Real.one_sub_inv_le_log_of_pos (show 0 < T * K / Y by linarith)
  have hinv : (T * K / Y)⁻¹ ≤ 1000 / 1307 :=
    (inv_anti₀ (by norm_num) hge).trans (by norm_num)
  linarith


end Canon.SixOne

end
