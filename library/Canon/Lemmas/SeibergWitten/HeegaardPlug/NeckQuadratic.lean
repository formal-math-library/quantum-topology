/-
The quadratic form that belongs to a one-form near a moving curve, in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideVector
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNear

/-!
# A quadratic form in the neck

In the neck of a small handle the lines turn fast. Near the curve that they follow the derivative of
a one-form is a quadratic form, given by a few numbers. We show that it is positive.

## Main result

* `SeibergWitten.HeegaardPlug.neck_quadratic_le`
-/

open Complex Set
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The length of a vector across the lines, in the neck. -/
private theorem sqrt_turnSq_le {μ : ℝ} (hμ : 0 < μ) (a : ℂ) :
    √(turnSq ((μ ^ 2 : ℝ) * I) (a, 0)) ≤ |μ * a.re| + |a.im / μ| := by
  rw [turnSq_mul_I (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : μ ^ 2 * a.re ^ 2 + a.im ^ 2 / μ ^ 2 + 0 ^ 2 = |μ * a.re| ^ 2 + |a.im / μ| ^ 2 := by
    rw [sq_abs, sq_abs]
    ring
  have h2 : 0 ≤ |μ * a.re| * |a.im / μ| := by positivity
  simp only
  linarith

/-- The quarter turn behind the front. -/
private theorem quarterTurn_mul_I (r : ℝ) (a : ℂ) :
    quarterTurn (r * I) a = ⟨-(a.im / r), r * a.re⟩ := by
  apply Complex.ext
  · simp [quarterTurn]
  · simp [quarterTurn]
    ring

/-- The error term in the neck, in coordinates. -/
private theorem error_eq {σ μ l t a u x y q m n : ℝ} (hσ : σ ^ 2 = 1) (hμ : μ ≠ 0)
    (h : t * (1 + (μ * x) ^ 2 - a * u) = a + u) :
    let V : ℂ × ℝ := (⟨-(l * t) / μ, -(l * m * μ * (y + q))⟩, l)
    let c : ℂ := ⟨-a / μ, -(σ * μ ^ 2 * x) - μ * y * m⟩
    let b : ℂ := ⟨x, σ * μ * u - μ ^ 2 * y * n⟩
    let ν : ℂ := (μ ^ 2 : ℝ) * I
    let e := V.2 * quarterTurn ν c - quarterTurn ν V.1 - (conj V.1 * c).im * c -
      σ * ((conj V.1 * quarterTurn ν c).im + V.2) * b
    let T := l * m * (y * (t - a) - a * q)
    let C := l * m * (y + q) * (σ * μ * x + y * m)
    μ * e.re = -(l * m * q) + T * a - σ * C * (μ * x) ∧
      e.im / μ = T * (σ * μ * x + y * m) + l * t * (σ * μ * x) * (y * m) +
        σ * (l * t * a + l) * (μ * y * n) - σ * C * (σ * u - μ * y * n) := by
  intro V c b ν e T C
  have h1 (a : ℂ) : quarterTurn ν a = ⟨-(a.im / μ ^ 2), μ ^ 2 * a.re⟩ :=
    quarterTurn_mul_I (μ ^ 2) a
  have h2 : e = V.2 * ⟨-(c.im / μ ^ 2), μ ^ 2 * c.re⟩ - ⟨-(V.1.im / μ ^ 2), μ ^ 2 * V.1.re⟩ -
      (conj V.1 * c).im * c -
      σ * ((conj V.1 * ⟨-(c.im / μ ^ 2), μ ^ 2 * c.re⟩).im + V.2) * b := by
    simp only [e, h1]
  rw [h2]
  constructor
  · simp only [V, c, b, T, C, sub_re, mul_re, mul_im, add_re, ofReal_re, ofReal_im, ofReal_add,
      add_im, conj_re, conj_im]
    field_simp
    ring
  · refine sub_eq_zero.1 (Eq.trans (b := l * (t * (1 + (μ * x) ^ 2 - a * u) - (a + u)) +
      (σ ^ 2 - 1) * (l * (t * (μ * x) ^ 2 - t * a * u - u))) ?_ (by rw [h, hσ]; ring))
    simp only [V, c, b, T, C, sub_im, mul_re, mul_im, add_re, ofReal_re, ofReal_im, ofReal_add,
      add_im, conj_re, conj_im]
    field_simp
    ring

/-- The parts of the error term in the neck. -/
private theorem abs_parts_le {σ μ l t a u x y q m n K B T C : ℝ} (hσ : |σ| = 1) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hK : 1 ≤ K) (hl : |l| ≤ 1) (ht : |t| ≤ 1) (ha : |a| ≤ 1) (hm : |m| ≤ 1)
    (hn : |n| ≤ 1) (hx : |x| ≤ K) (hu : |u| ≤ K * μ) (hy : |y| ≤ 1) (hB : 0 ≤ B) (hq : |q| ≤ B)
    (hyB : μ * |y| ≤ B) (hT : |T| ≤ K * B) (hC : |C| * μ ≤ 2 * K * B) :
    |-(l * m * q) + T * a - σ * C * (μ * x)| + |T * (σ * μ * x + y * m) +
      l * t * (σ * μ * x) * (y * m) + σ * (l * t * a + l) * (μ * y * n) -
        σ * C * (σ * u - μ * y * n)| ≤ 13 * K ^ 2 * B := by
  have hy0 := abs_nonneg y
  have hK0 : 0 ≤ K := by linarith
  have hS : |σ * μ * x + y * m| ≤ 2 * K := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hμ]
    calc _ ≤ 1 * 1 * K + 1 * 1 := by gcongr
      _ ≤ _ := by linarith
  have hW : |l * t * a + l| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * 1 + (1 : ℝ) := by gcongr
      _ = _ := by norm_num
  have hR : |σ * u - μ * y * n| ≤ (K + 1) * μ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hμ]
    calc _ ≤ 1 * (K * μ) + μ * 1 * 1 := by gcongr
      _ = _ := by ring
  have e1 : |-(l * m * q) + T * a - σ * C * (μ * x)| ≤ B + K * B + 2 * K * B * K := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_neg, abs_mul, abs_mul]
      calc _ ≤ 1 * 1 * B := by gcongr
        _ = B := by ring
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hT
    · rw [abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hμ]
      calc _ = |C| * μ * |x| := by ring
        _ ≤ _ := by gcongr
  have e2 : |T * (σ * μ * x + y * m) + l * t * (σ * μ * x) * (y * m) +
        σ * (l * t * a + l) * (μ * y * n) - σ * C * (σ * u - μ * y * n)| ≤
      K * B * (2 * K) + K * B + 2 * B + 2 * K * B * (K + 1) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul]
      gcongr
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hμ]
      calc _ ≤ 1 * 1 * (1 * μ * K) * (|y| * 1) := by gcongr
        _ = K * (μ * |y|) := by ring
        _ ≤ _ := by gcongr
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, hσ, abs_of_pos hμ]
      calc _ ≤ 1 * 2 * (μ * |y| * 1) := by gcongr
        _ = 2 * (μ * |y|) := by ring
        _ ≤ _ := by gcongr
    · rw [abs_mul, abs_mul, hσ]
      calc _ ≤ 1 * |C| * ((K + 1) * μ) := by gcongr
        _ = |C| * μ * (K + 1) := by ring
        _ ≤ _ := by gcongr
  have e3 : B ≤ K * B := le_mul_of_one_le_left hB hK
  have e4 : K * B ≤ K * (K * B) := le_mul_of_one_le_left (by positivity) hK
  calc _ ≤ _ := add_le_add e1 e2
    _ ≤ _ := by linarith

/-- The error term in the neck. -/
private theorem error_le {σ μ l t a u x y q m n K : ℝ} (hσ : σ ^ 2 = 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (h : t * (1 + (μ * x) ^ 2 - a * u) = a + u) (hK : 1 ≤ K) (hl : |l| ≤ 1) (ht : |t| ≤ 1)
    (ha : |a| ≤ 1) (hm : |m| ≤ 1) (hn : |n| ≤ 1) (hx : |x| ≤ K) (hu : |u| ≤ K * μ)
    (hta : |t - a| ≤ K * μ) (hy : |y| ≤ 1) :
    let V : ℂ × ℝ := (⟨-(l * t) / μ, -(l * m * μ * (y + q))⟩, l)
    let c : ℂ := ⟨-a / μ, -(σ * μ ^ 2 * x) - μ * y * m⟩
    let b : ℂ := ⟨x, σ * μ * u - μ ^ 2 * y * n⟩
    let ν : ℂ := (μ ^ 2 : ℝ) * I
    √(turnSq ν (V.2 * quarterTurn ν c - quarterTurn ν V.1 - (conj V.1 * c).im * c -
      σ * ((conj V.1 * quarterTurn ν c).im + V.2) * b, 0)) ≤
        13 * K ^ 2 * (μ * |y| + |q|) := by
  intro V c b ν
  obtain ⟨h1, h2⟩ := error_eq (l := l) (y := y) (q := q) (m := m) (n := n) hσ hμ.ne' h
  refine (sqrt_turnSq_le hμ _).trans ?_
  simp only [V, c, b, ν] at h1 h2 ⊢
  rw [h1, h2]
  have hσ1 : |σ| = 1 := by
    rw [← sq_abs] at hσ
    nlinarith [abs_nonneg σ]
  have hq := abs_nonneg q
  have hy0 := abs_nonneg y
  refine abs_parts_le hσ1 hμ hμ1 hK hl ht ha hm hn hx hu hy (by positivity)
    (by linarith [mul_nonneg hμ.le hy0]) (by linarith) ?_ ?_
  · rw [abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * (|y| * (K * μ) + 1 * |q|) := by
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
          gcongr
      _ ≤ K * (μ * |y| + |q|) := by
        linarith [mul_nonneg (sub_nonneg.2 hK) hq]
  · have hS : |σ * μ * x + y * m| ≤ 2 * K := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, hσ1, abs_of_pos hμ]
      calc _ ≤ 1 * 1 * K + 1 * 1 := by gcongr
        _ ≤ _ := by linarith
    rw [abs_mul, abs_mul, abs_mul]
    calc _ ≤ 1 * 1 * (|y| + |q|) * (2 * K) * μ := by
          gcongr
          exact abs_add_le _ _
      _ ≤ _ := by
        linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ K) hq) (sub_nonneg.2 hμ1)]

/-- The terms of the first order are small. -/
private theorem sum_sq_le {μ l y q K p p' R G : ℝ} (hμ : 0 < μ) (hK : 1 ≤ K)
    (hμK : 400000 * K ^ 4 * μ ≤ 1) (hl : l ∈ Icc (99 / 100) 1) (hp : 8 * μ ^ 2 * p ^ 2 ≤ p')
    (hp' : 1 ≤ μ ^ 3 * p') (hR : |R| / μ ≤ G / 4) (hq : 26 * K ^ 2 * |q| ≤ G / 4) :
    (2 * |p| * l ^ 2 * (μ ^ 2 * |y|) * μ + (|R| + l * (μ ^ 2 * |y|)) / μ +
      2 * (13 * K ^ 2 * (μ * |y| + |q|))) ^ 2 ≤ p' * (l * (μ ^ 2 * y)) ^ 2 + G ^ 2 := by
  obtain ⟨hl1, hl2⟩ := hl
  have hl0 : 0 < l := by linarith
  have hy := abs_nonneg y
  have hp0 : 0 ≤ p' := le_trans (by positivity) hp
  have h1 : 2 * |p| * l * μ ≤ 3 / 4 * √p' := by
    have h2 : (2 * |p| * l * μ * (4 / 3)) ^ 2 ≤ p' := by
      have h3 : (2 * |p| * l * μ * (4 / 3)) ^ 2 = 8 * μ ^ 2 * p ^ 2 * (8 / 9 * l ^ 2) := by
        rw [← sq_abs p]
        ring
      rw [h3]
      refine (mul_le_of_le_one_right (by positivity) ?_).trans hp
      nlinarith
    linarith [Real.le_sqrt_of_sq_le h2]
  have h2 : 632 * K ^ 2 ≤ √p' * μ := by
    have h3 : (632 * K ^ 2 / μ) ^ 2 ≤ p' := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hμ
      calc _ = 399424 * K ^ 4 * μ := by ring
        _ ≤ 400000 * K ^ 4 * μ := by gcongr; norm_num
        _ ≤ 1 := hμK
        _ ≤ _ := hp'
        _ = _ := by ring
    have h4 := Real.le_sqrt_of_sq_le h3
    rwa [div_le_iff₀ hμ] at h4
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h3 : (l + 26 * K ^ 2) ≤ √p' * μ * l / 20 := by
    have h4 : 632 * K ^ 2 * l ≤ √p' * μ * l := by gcongr
    nlinarith
  have h4 : 2 * |p| * l ^ 2 * (μ ^ 2 * |y|) * μ + (|R| + l * (μ ^ 2 * |y|)) / μ +
      2 * (13 * K ^ 2 * (μ * |y| + |q|)) ≤ 4 / 5 * (√p' * (l * (μ ^ 2 * |y|))) + G / 2 := by
    calc _ = 2 * |p| * l * μ * (l * (μ ^ 2 * |y|)) + |R| / μ + (l + 26 * K ^ 2) * (μ * |y|) +
          26 * K ^ 2 * |q| := by
          field_simp
          ring
      _ ≤ 3 / 4 * √p' * (l * (μ ^ 2 * |y|)) + G / 4 + √p' * μ * l / 20 * (μ * |y|) + G / 4 := by
          gcongr
      _ = _ := by ring
  have h5 : (√p' * (l * (μ ^ 2 * |y|))) ^ 2 = p' * (l * (μ ^ 2 * y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp0, mul_pow, mul_pow, sq_abs]
    ring
  rw [← h5]
  refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
  generalize √p' * (l * (μ ^ 2 * |y|)) = g
  nlinarith [sq_nonneg (g - G), sq_nonneg g, sq_nonneg G]

/-- The coordinates of a vector across the lines, in the neck. -/
private theorem le_sqrt_turnSq {μ : ℝ} (hμ : 0 < μ) (a : ℂ) :
    |a.re| ≤ √(turnSq ((μ ^ 2 : ℝ) * I) (a, 0)) / μ ∧
      |a.im| ≤ μ * √(turnSq ((μ ^ 2 : ℝ) * I) (a, 0)) := by
  rw [turnSq_mul_I (by positivity)]
  constructor
  · rw [le_div_iff₀ hμ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    have : 0 ≤ a.im ^ 2 / μ ^ 2 := by positivity
    simp only
    linarith
  · rw [← div_le_iff₀' hμ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, sq_abs]
    have : 0 ≤ μ ^ 2 * a.re ^ 2 := by positivity
    simp only
    linarith

/-- The lengths of the vectors in the neck. -/
private theorem lengths_le {σ μ l t a u x y q m n : ℝ} (hσ : |σ| = 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hl : |l| ≤ 1) (ht : |t| ≤ 1 / 100) (ha : |a| ≤ 1 / 50) (hm : |m| ≤ 1 / 100)
    (hn : |n| ≤ 1 / 100) (hx : |μ * x| ≤ 1 / 100) (hu : |u| ≤ 1 / 100) (hy : |y| ≤ 1)
    (hq : |q| ≤ 1) :
    let ν : ℂ := (μ ^ 2 : ℝ) * I
    √(turnSq ν (⟨-(l * t) / μ, -(l * m * μ * (y + q))⟩, 0)) ≤ 1 / 30 ∧
      √(turnSq ν (⟨-a / μ, -(σ * μ ^ 2 * x) - μ * y * m⟩, 0)) ≤ 1 / 20 ∧
        √(turnSq ν (⟨x, σ * μ * u - μ ^ 2 * y * n⟩, 0)) ≤ 1 / 20 := by
  intro ν
  have h1 {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a + b| ≤ c + d :=
    (abs_add_le _ _).trans (add_le_add ha hb)
  have h2 {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) : |a * b| ≤ c * d := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)
  have h3 : |μ| ≤ 1 := by rwa [abs_of_pos hμ]
  refine ⟨(sqrt_turnSq_le hμ _).trans ?_, (sqrt_turnSq_le hμ _).trans ?_,
    (sqrt_turnSq_le hμ _).trans ?_⟩
  · have e1 : μ * (-(l * t) / μ) = -(l * t) := by field_simp
    have e2 : -(l * m * μ * (y + q)) / μ = -(l * m * (y + q)) := by field_simp
    simp only
    rw [e1, e2, abs_neg, abs_neg]
    linarith [h2 hl ht, h2 (h2 hl hm) (h1 hy hq)]
  · have e1 : μ * (-a / μ) = -a := by field_simp
    have e2 : (-(σ * μ ^ 2 * x) - μ * y * m) / μ = -(σ * (μ * x) + y * m) := by
      field_simp
      ring
    simp only
    rw [e1, e2, abs_neg, abs_neg]
    linarith [h1 (h2 hσ.le hx) (h2 hy hm)]
  · have e1 : (σ * μ * u - μ ^ 2 * y * n) / μ = σ * u + μ * (y * -n) := by
      field_simp
      ring
    simp only
    rw [e1]
    linarith [h1 (h2 hσ.le hu) (h2 h3 (h2 hy ((abs_neg n).trans_le hn)))]

/-- The numbers in the neck are small. -/
private theorem numbers_le {μ t a u x K : ℝ} (hμ : 0 < μ)
    (h : t * (1 + (μ * x) ^ 2 - a * u) = a + u) (hK : 1 ≤ K) (hμK : 400000 * K ^ 4 * μ ≤ 1)
    (ht : |t| ≤ 1 / 100) (hx : |x| ≤ K) (hu : |u| ≤ K * μ ^ 2) (ha : |a| ≤ K) :
    μ ≤ 1 / 100 ∧ |μ * x| ≤ 1 / 100 ∧ |u| ≤ μ / 100 ∧ |t - a| ≤ μ := by
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
  have hK4 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have h1 : K ^ 2 * μ ≤ 1 / 400000 := by
    linarith [mul_le_mul_of_nonneg_right hK4 hμ.le]
  have h2 : K * μ ≤ 1 / 400000 := (mul_le_mul_of_nonneg_right hK2 hμ.le).trans h1
  have h3 : μ ≤ 1 / 400000 := (le_mul_of_one_le_left hμ.le hK).trans h2
  have h4 : |u| ≤ μ / 400000 := by
    refine hu.trans ?_
    linarith [mul_le_mul_of_nonneg_right h2 hμ.le]
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · rw [abs_mul, abs_of_pos hμ]
    linarith [mul_le_mul_of_nonneg_left hx hμ.le]
  · have h5 : t - a = u - t * (μ * x * (μ * x) - a * u) := by linear_combination h
    have h6 : |μ * x * (μ * x) - a * u| ≤ μ * (K ^ 2 * μ) + μ * (K ^ 2 * μ) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hμ]
        calc _ ≤ μ * K * (μ * K) := by gcongr
          _ = _ := by ring
      · rw [abs_mul]
        calc _ ≤ K * (K * μ ^ 2) := by gcongr
          _ = _ := by ring
    rw [h5]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ μ / 400000 + 1 / 100 * (μ * (1 / 400000) + μ * (1 / 400000)) := by
          gcongr
          exact h6.trans (by gcongr)
      _ ≤ _ := by linarith

/-- **The quadratic form** in the neck is positive. -/
theorem neck_quadratic_le {σ μ l t a u x y q m n K p p' R G : ℝ} (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (h : t * (1 + (μ * x) ^ 2 - a * u) = a + u) (hK : 1 ≤ K) (hμK : 400000 * K ^ 4 * μ ≤ 1)
    (hl : l ∈ Icc (99 / 100) 1) (ht : |t| ≤ 1 / 100) (hm : |m| ≤ 1 / 100) (hn : |n| ≤ 1 / 100)
    (hx : |x| ≤ K) (hu : |u| ≤ K * μ ^ 2) (ha : |a| ≤ K) (hy : |y| ≤ 1) (hq : |q| ≤ 1)
    (hp : 8 * μ ^ 2 * p ^ 2 ≤ p') (hp' : 1 ≤ μ ^ 3 * p') (hR : |R| / μ ≤ G / 4)
    (hqG : 26 * K ^ 2 * |q| ≤ G / 4) (hk : p' * (l * (μ ^ 2 * y)) ^ 2 + G ^ 2 ≤ 2) :
    let V : ℂ × ℝ := (⟨-(l * t) / μ, -(l * m * μ * (y + q))⟩, l)
    let c : ℂ := ⟨-a / μ, -(σ * μ ^ 2 * x) - μ * y * m⟩
    let b : ℂ := ⟨x, σ * μ * u - μ ^ 2 * y * n⟩
    let ν : ℂ := (μ ^ 2 : ℝ) * I
    let k := p' * (l * (μ ^ 2 * y)) ^ 2 + G ^ 2
    V.2 + (conj V.1 * quarterTurn ν c).im ≠ 0 ∧
    ∀ c₀ ∈ Icc (-1 : ℝ) 1, ∀ v : ℂ × ℝ, let w := fieldTurn σ ν V v
      let β := v.1 - v.2 * c
      (k * w.1 ^ 2 + turnSq ν (β, 0)) / 16 ≤
        l * (conj β * (w.2.1 - w.2.2 * c - w.1 * b)).im + σ * w.1 * (k * v.2 +
          (2 * p * l ^ 2 * (μ ^ 2 * y) * β.im - R * β.re)) +
            c₀ * w.1 * (-(l * (μ ^ 2 * y)) * β.re) := by
  intro V c b ν k
  have hσ1 : |σ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
  obtain ⟨hμ1, hx1, hu1, hta⟩ := numbers_le hμ h hK hμK ht hx hu ha
  have ha1 : |a| ≤ 1 / 50 := by linarith [abs_sub_abs_le_abs_sub a t, abs_sub_comm a t]
  obtain ⟨hl1, hl2⟩ := hl
  have hl0 : |l| ≤ 1 := abs_le.2 ⟨by linarith, hl2⟩
  obtain ⟨hV, hc, hb⟩ := lengths_le (y := y) (q := q) hσ1 hμ (by linarith) hl0 ht ha1 hm hn hx1
    (hu1.trans (by linarith)) hy hq
  have hν : 0 < ν.im := by
    have e1 : ν.im = μ ^ 2 := by simp only [ν, mul_I_im, ofReal_re]
    rw [e1]
    positivity
  have hKμ : μ ≤ K * μ := le_mul_of_one_le_left hμ.le hK
  have hE := error_le (y := y) (q := q) (m := m) (n := n) hσ hμ (by linarith) h hK hl0
    (by linarith) (by linarith) (by linarith) (by linarith) hx (by linarith) (hta.trans hKμ) hy
  have hS := sum_sq_le (y := y) (R := R) hμ hK hμK ⟨hl1, hl2⟩ hp hp' hR hqG
  have hl3 : |l - 1| ≤ 1 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun h1 => ?_, fun c₀ hc₀ v => ?_⟩
  · have h2 := (abs_im_conj_mul_le hν V.1 c).2.trans
      (mul_le_mul hV hc (Real.sqrt_nonneg _) (by norm_num))
    have h3 : V.2 = l := rfl
    linarith [(abs_le.1 h2).1]
  intro w β
  let f : ℂ →L[ℝ] ℝ := (2 * p * l ^ 2 * (μ ^ 2 * y)) • imCLM -
    (R + σ * c₀ * (l * (μ ^ 2 * y))) • reCLM
  have hf (z : ℂ) : f z = 2 * p * l ^ 2 * (μ ^ 2 * y) * z.im -
    (R + σ * c₀ * (l * (μ ^ 2 * y))) * z.re := rfl
  have h1 := mul_sq_fieldTurn_le (a := f) hσ hν hl3 hl3 ?_ ?_ ?_ hE hS v
  · refine h1.trans_eq ?_
    rw [hf]
    linear_combination (-(w.1 * c₀ * (l * (μ ^ 2 * y)) * β.re)) * hσ
  · refine (mul_le_mul hV (add_le_add (add_le_add le_rfl hb) hc) (by positivity)
      (by norm_num)).trans (by norm_num)
  · refine (mul_le_mul hk ((Real.sqrt_le_left (by norm_num)).1 hV) ?_ (by norm_num)).trans
      (by norm_num)
    rw [turnSq_mul_I (by positivity)]
    positivity
  · intro z
    obtain ⟨h2, h3⟩ := le_sqrt_turnSq hμ z
    rw [hf]
    have h4 : |2 * p * l ^ 2 * (μ ^ 2 * y)| = 2 * |p| * l ^ 2 * (μ ^ 2 * |y|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg l),
        abs_of_nonneg (sq_nonneg μ)]
    have h5 : |R + σ * c₀ * (l * (μ ^ 2 * y))| ≤ |R| + l * (μ ^ 2 * |y|) := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hσ1, one_mul, abs_of_nonneg (sq_nonneg μ),
        abs_of_nonneg (by linarith : 0 ≤ l)]
      exact mul_le_of_le_one_left (by have := abs_nonneg y; positivity) (abs_le.2 hc₀)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ z.im, abs_mul _ z.re, h4]
    have h6 := (abs_nonneg _).trans h5
    calc _ ≤ 2 * |p| * l ^ 2 * (μ ^ 2 * |y|) * (μ * √(turnSq ν (z, 0))) +
          (|R| + l * (μ ^ 2 * |y|)) * (√(turnSq ν (z, 0)) / μ) := by gcongr
      _ = _ := by ring

end SeibergWitten.HeegaardPlug
