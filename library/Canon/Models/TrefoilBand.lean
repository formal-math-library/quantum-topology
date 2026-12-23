import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

namespace TrefoilBandModel

open Set unitInterval ComplexConjugate

/-- A product of two numbers bounded in absolute value by `a` and `b` is bounded by `a b`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem abs_mul_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A number whose square is at most `1` lies in `[-1, 1]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem abs_le_one_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : |x| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1)]

/-- The case of two points over a crossing: if the plane equations hold with `c² < 1/2` and the
heights agree up to `1/10`, a contradiction. Here `(c, e)` is `κ`, `P + iQ` is `μ³`,
`C3 + i S3` is `κ³`, `β₁, β₂` the band coordinates, `l₁, l₂` the vertical offsets, `h = ±1` the
sign of the heights.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem heights_far {c e P Q C3 S3 β₁ β₂ l₁ l₂ h X₁ X₂ Y₁ Y₂ : ℝ} (hce : c ^ 2 + e ^ 2 = 1)
    (hc2 : c ^ 2 ≤ 3 / 20) (hPQ : P ^ 2 + Q ^ 2 = 1) (hC3 : |C3| ≤ 1)
    (hS3 : S3 = 3 * c ^ 2 * e - e ^ 3)
    (hβ₁ : |β₁| ≤ 1 / 1000) (hβ₂ : |β₂| ≤ 1 / 1000) (hl : |l₂ - l₁| ≤ 1 / 10) (hh : h ^ 2 = 1)
    (hX₁ : X₁ = (2 + (P * C3 + Q * S3)) * (1 - 2 * β₁))
    (hX₂ : X₂ = (2 + (P * C3 - Q * S3)) * (1 - 2 * β₂))
    (hY : |Y₁ + Y₂| ≤ 6 / 1000)
    (hRe : (c ^ 2 - e ^ 2) * (X₁ - X₂) + 2 * c * e * (Y₁ + Y₂) = 0)
    (hz : h * (Q * C3 - P * S3) + l₁ = h * (Q * C3 + P * S3) + l₂) : False := by
  obtain ⟨hb1l, hb1u⟩ := abs_le.1 hβ₁
  obtain ⟨hb2l, hb2u⟩ := abs_le.1 hβ₂
  obtain ⟨hll, hlu⟩ := abs_le.1 hl
  have hP : |P| ≤ 1 := abs_le_one_of_sq hPQ
  have hPS : 4 * (P * S3) ^ 2 = (l₂ - l₁) ^ 2 := by
    have : l₂ - l₁ = -2 * h * (P * S3) := by linarith
    rw [this]
    linear_combination (-4 * (P * S3) ^ 2) * hh
  have hl2 : (l₂ - l₁) ^ 2 ≤ (1 / 10) ^ 2 := sq_le_sq' hll hlu
  have he2 : 17 / 20 ≤ e ^ 2 := by linarith
  have hT : 3 * c ^ 2 - e ^ 2 ≤ -(2 / 5) := by linarith
  have hT2 : (2 / 5) ^ 2 ≤ (3 * c ^ 2 - e ^ 2) ^ 2 := by
    rw [← neg_sq (3 * c ^ 2 - e ^ 2)]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hS3sq : 17 / 125 ≤ S3 ^ 2 := by
    have e1 : S3 ^ 2 = e ^ 2 * (3 * c ^ 2 - e ^ 2) ^ 2 := by rw [hS3]; ring
    rw [e1]
    have := mul_le_mul he2 hT2 (by norm_num) (sq_nonneg e)
    linarith
  have hQS : (Q * S3) ^ 2 = S3 ^ 2 - (P * S3) ^ 2 := by
    linear_combination S3 ^ 2 * hPQ
  have hQS2 : 267 / 2000 ≤ (Q * S3) ^ 2 := by rw [hQS]; linarith
  set Z := Q * S3 * (1 - (β₁ + β₂)) with hZ
  have h1S : (499 / 500) ^ 2 ≤ (1 - (β₁ + β₂)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hZ2 : (9 / 25) ^ 2 ≤ Z ^ 2 := by
    rw [hZ, mul_pow]
    have := mul_le_mul hQS2 h1S (by norm_num) (sq_nonneg _)
    linarith
  have hZa : 9 / 25 ≤ |Z| := by
    have := sq_le_sq.1 hZ2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 25)] at this
  have hWd : |(β₂ - β₁) * (2 + P * C3)| ≤ (2 / 1000) * 3 := by
    apply abs_mul_le
    · rw [abs_le]; constructor <;> linarith
    · have := abs_mul_le hP hC3
      rw [abs_le] at this ⊢
      constructor <;> linarith
  have hXd : X₁ - X₂ = 2 * Z + 2 * ((β₂ - β₁) * (2 + P * C3)) := by
    rw [hX₁, hX₂, hZ]; ring
  have hXa : 7 / 10 ≤ |X₁ - X₂| := by
    rw [hXd]
    have := abs_sub_abs_le_abs_sub (2 * Z) (-(2 * ((β₂ - β₁) * (2 + P * C3))))
    rw [sub_neg_eq_add, abs_neg, abs_mul 2 Z, abs_mul 2 ((β₂ - β₁) * (2 + P * C3)),
      abs_two] at this
    linarith
  have hC2 : 7 / 10 ≤ |c ^ 2 - e ^ 2| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hS2 : |2 * c * e| ≤ 1 := by
    have h1 : 2 * c * e + 1 = (c + e) ^ 2 := by linear_combination (-1) * hce
    have h2 : 1 - 2 * c * e = (c - e) ^ 2 := by linear_combination (-1) * hce
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (c + e), sq_nonneg (c - e)]
  have hL : |(c ^ 2 - e ^ 2) * (X₁ - X₂)| = |2 * c * e * (Y₁ + Y₂)| := by
    rw [eq_neg_of_add_eq_zero_left hRe, abs_neg]
  have hL1 : 7 / 10 * (7 / 10) ≤ |(c ^ 2 - e ^ 2) * (X₁ - X₂)| := by
    rw [abs_mul]
    exact mul_le_mul hC2 hXa (by norm_num) (abs_nonneg _)
  have hL2 : |2 * c * e * (Y₁ + Y₂)| ≤ 1 * (6 / 1000) := abs_mul_le hS2 hY
  linarith

/-- The case of two nearby points: if the plane equations hold with `e² ≤ 1/10000` (so `κ` is
near `1`), then `e = 0` and the two band coordinates agree. The plane equations are linear and
homogeneous in `(e, β₂ - β₁)`, with a determinant `18 Q² + 8 (2 + P)²` up to small terms.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem plane_eq_near {c e P Q C3 S3 β₁ β₂ X₁ X₂ Y₁ Y₂ : ℝ} (hce : c ^ 2 + e ^ 2 = 1)
    (hc : 0 ≤ c) (he : e ^ 2 ≤ 1 / 10000) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hC3 : C3 = c ^ 3 - 3 * c * e ^ 2) (hS3 : S3 = 3 * c ^ 2 * e - e ^ 3)
    (hβ₁ : |β₁| ≤ 1 / 1000) (hβ₂ : |β₂| ≤ 1 / 1000)
    (hX₁ : X₁ = (2 + (P * C3 + Q * S3)) * (1 - 2 * β₁))
    (hX₂ : X₂ = (2 + (P * C3 - Q * S3)) * (1 - 2 * β₂))
    (hY₁ : Y₁ = -3 * β₁ * (Q * C3 - P * S3)) (hY₂ : Y₂ = -3 * β₂ * (Q * C3 + P * S3))
    (hRe : (c ^ 2 - e ^ 2) * (X₁ - X₂) + 2 * c * e * (Y₁ + Y₂) = 0)
    (hIm : (c ^ 2 - e ^ 2) * (Y₁ - Y₂) - 2 * c * e * (X₁ + X₂) = 0) :
    e = 0 ∧ β₁ = β₂ := by
  obtain ⟨hb1l, hb1u⟩ := abs_le.1 hβ₁
  obtain ⟨hb2l, hb2u⟩ := abs_le.1 hβ₂
  have hP : |P| ≤ 1 := abs_le_one_of_sq hPQ
  have hQ : |Q| ≤ 1 := abs_le_one_of_sq (by linear_combination hPQ : Q ^ 2 + P ^ 2 = 1)
  have he0 : 0 ≤ e ^ 2 := sq_nonneg e
  have hc1 : c ≤ 1 := (abs_le.1 (abs_le_one_of_sq hce)).2
  have hcc : c ^ 2 ≤ c := by
    have := mul_le_mul_of_nonneg_left hc1 hc
    rw [sq]; linarith
  have hc99 : 99 / 100 ≤ c := by linarith
  have hC2l : 9998 / 10000 ≤ c ^ 2 - e ^ 2 := by linarith
  have hC2u : c ^ 2 - e ^ 2 ≤ 1 := by linarith
  have hTl : 29996 / 10000 ≤ 3 * c ^ 2 - e ^ 2 := by linarith
  have hTu : 3 * c ^ 2 - e ^ 2 ≤ 3 := by linarith
  have hC3' : C3 = c * (c ^ 2 - 3 * e ^ 2) := by rw [hC3]; ring
  have hC3l : 98 / 100 ≤ C3 := by
    rw [hC3']
    have := mul_le_mul hc99 (show 9996 / 10000 ≤ c ^ 2 - 3 * e ^ 2 by linarith)
      (by norm_num) hc
    linarith
  have hC3u : |C3| ≤ 1 := by
    rw [hC3']
    have := abs_mul_le (show |c| ≤ 1 by rw [abs_of_nonneg hc]; exact hc1)
      (show |c ^ 2 - 3 * e ^ 2| ≤ 1 by rw [abs_le]; constructor <;> linarith)
    linarith
  have hPC : |P * C3| ≤ 1 * 1 := abs_mul_le hP hC3u
  have hPC' := abs_le.1 hPC
  have hS : |β₁ + β₂| ≤ 2 / 1000 := by rw [abs_le]; constructor <;> linarith
  have hT' : |3 * c ^ 2 - e ^ 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have hC2' : |c ^ 2 - e ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc' : |c| ≤ 1 := by rw [abs_of_nonneg hc]; exact hc1
  have he' : |e ^ 2| ≤ 1 / 10000 := by rw [abs_of_nonneg he0]; exact he
  set S := β₁ + β₂ with hSdef
  set D := β₂ - β₁ with hDdef
  set C2 := c ^ 2 - e ^ 2 with hC2def
  set T := 3 * c ^ 2 - e ^ 2 with hTdef
  set α₁ := 2 * C2 * T * (1 - S) - 6 * c * S * C3 with hα₁
  set α₂ := 3 * C2 * C3 - 4 * c * e ^ 2 * T with hα₂
  set A₂ := 3 * C2 * S * P * T - 4 * c * (2 + P * C3) * (1 - S) with hA₂
  set B₁ := 2 * C2 * (2 + P * C3) - 6 * c * e ^ 2 * P * T with hB₁
  have e1 : e * (Q * α₁) + D * B₁ = 0 := by
    rw [hX₁, hX₂, hY₁, hY₂, hS3] at hRe
    linear_combination hRe
  have e2 : e * A₂ + D * (Q * α₂) = 0 := by
    rw [hX₁, hX₂, hY₁, hY₂, hS3] at hIm
    linear_combination hIm
  have hα₁p : 0 < α₁ := by
    have h1 : 9998 / 10000 * (29996 / 10000) ≤ C2 * T :=
      mul_le_mul hC2l hTl (by norm_num) (by linarith)
    have h2 : 9998 / 10000 * (29996 / 10000) * (998 / 1000) ≤ C2 * T * (1 - S) :=
      mul_le_mul h1 (by rw [abs_le] at hS; linarith) (by norm_num) (by linarith)
    have h3 : |c * S * C3| ≤ 1 * (2 / 1000) * 1 := abs_mul_le (abs_mul_le hc' hS) hC3u
    have h3' := abs_le.1 h3
    rw [hα₁]
    linarith
  have hα₂p : 0 < α₂ := by
    have h1 : 9998 / 10000 * (98 / 100) ≤ C2 * C3 :=
      mul_le_mul hC2l hC3l (by norm_num) (by linarith)
    have h3 : |c * e ^ 2 * T| ≤ 1 * (1 / 10000) * 3 := abs_mul_le (abs_mul_le hc' he') hT'
    have h3' := abs_le.1 h3
    rw [hα₂]
    linarith
  have hA₂n : A₂ < 0 := by
    have h1 : 99 / 100 * 1 ≤ c * (2 + P * C3) :=
      mul_le_mul hc99 (by linarith) (by norm_num) hc
    have h2 : 99 / 100 * 1 * (998 / 1000) ≤ c * (2 + P * C3) * (1 - S) :=
      mul_le_mul h1 (by rw [abs_le] at hS; linarith) (by norm_num) (by linarith)
    have h3 : |C2 * S * P * T| ≤ 1 * (2 / 1000) * 1 * 3 :=
      abs_mul_le (abs_mul_le (abs_mul_le hC2' hS) hP) hT'
    have h3' := abs_le.1 h3
    rw [hA₂]
    linarith
  have hB₁p : 0 < B₁ := by
    have h1 : 9998 / 10000 * 1 ≤ C2 * (2 + P * C3) :=
      mul_le_mul hC2l (by linarith) (by norm_num) (by linarith)
    have h3 : |c * e ^ 2 * P * T| ≤ 1 * (1 / 10000) * 1 * 3 :=
      abs_mul_le (abs_mul_le (abs_mul_le hc' he') hP) hT'
    have h3' := abs_le.1 h3
    rw [hB₁]
    linarith
  have hdet : 0 < Q * α₁ * (Q * α₂) - A₂ * B₁ := by
    have h1 : 0 ≤ Q * α₁ * (Q * α₂) := by
      have : Q * α₁ * (Q * α₂) = Q ^ 2 * (α₁ * α₂) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg Q) (mul_pos hα₁p hα₂p).le
    have h2 : 0 < -A₂ * B₁ := mul_pos (by linarith) hB₁p
    linarith
  have hedet : e * (Q * α₁ * (Q * α₂) - A₂ * B₁) = 0 := by
    linear_combination (Q * α₂) * e1 - B₁ * e2
  have hDdet : D * (Q * α₁ * (Q * α₂) - A₂ * B₁) = 0 := by
    linear_combination (-A₂) * e1 + (Q * α₁) * e2
  refine ⟨(mul_eq_zero.1 hedet).resolve_right hdet.ne', ?_⟩
  have := (mul_eq_zero.1 hDdet).resolve_right hdet.ne'
  linarith

/-- The injectivity of the band in real variables: two points `θ₁ = μκ̄`, `θ₂ = μκ` (`κ = c + ie`,
`c ≥ 0`; `μ³ = P + iQ`; `κ³ = C3 + iS3`) with band coordinates `β₁, β₂` and vertical offsets
`l₁, l₂`, whose images in the plane (`κ̄² W₁ = κ² W₂`, `W = X + iY`) and heights agree, have
`e = 0` (so `κ = 1`) and `β₁ = β₂`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem key {c e P Q C3 S3 β₁ β₂ l₁ l₂ h X₁ X₂ Y₁ Y₂ : ℝ} (hce : c ^ 2 + e ^ 2 = 1)
    (hc : 0 ≤ c) (hPQ : P ^ 2 + Q ^ 2 = 1)
    (hC3 : C3 = c ^ 3 - 3 * c * e ^ 2) (hS3 : S3 = 3 * c ^ 2 * e - e ^ 3)
    (hβ₁ : |β₁| ≤ 1 / 1000) (hβ₂ : |β₂| ≤ 1 / 1000) (hl : |l₂ - l₁| ≤ 1 / 10) (hh : h ^ 2 = 1)
    (hX₁ : X₁ = (2 + (P * C3 + Q * S3)) * (1 - 2 * β₁))
    (hX₂ : X₂ = (2 + (P * C3 - Q * S3)) * (1 - 2 * β₂))
    (hY₁ : Y₁ = -3 * β₁ * (Q * C3 - P * S3)) (hY₂ : Y₂ = -3 * β₂ * (Q * C3 + P * S3))
    (hRe : (c ^ 2 - e ^ 2) * (X₁ - X₂) + 2 * c * e * (Y₁ + Y₂) = 0)
    (hIm : (c ^ 2 - e ^ 2) * (Y₁ - Y₂) - 2 * c * e * (X₁ + X₂) = 0)
    (hz : h * (Q * C3 - P * S3) + l₁ = h * (Q * C3 + P * S3) + l₂) :
    e = 0 ∧ β₁ = β₂ := by
  obtain ⟨hb1l, hb1u⟩ := abs_le.1 hβ₁
  obtain ⟨hb2l, hb2u⟩ := abs_le.1 hβ₂
  have hCS : C3 ^ 2 + S3 ^ 2 = 1 := by
    rw [hC3, hS3]
    linear_combination ((c ^ 2 + e ^ 2) ^ 2 + (c ^ 2 + e ^ 2) + 1) * hce
  have hC3a : |C3| ≤ 1 := abs_le_one_of_sq hCS
  have n1 : (P * C3 + Q * S3) ^ 2 + (Q * C3 - P * S3) ^ 2 = 1 := by
    linear_combination (C3 ^ 2 + S3 ^ 2) * hPQ + hCS
  have n2 : (P * C3 - Q * S3) ^ 2 + (Q * C3 + P * S3) ^ 2 = 1 := by
    linear_combination (C3 ^ 2 + S3 ^ 2) * hPQ + hCS
  have hR1 := abs_le.1 (abs_le_one_of_sq n1)
  have hR2 := abs_le.1 (abs_le_one_of_sq n2)
  have hI1 := abs_le_one_of_sq (by linear_combination n1 :
    (Q * C3 - P * S3) ^ 2 + (P * C3 + Q * S3) ^ 2 = 1)
  have hI2 := abs_le_one_of_sq (by linear_combination n2 :
    (Q * C3 + P * S3) ^ 2 + (P * C3 - Q * S3) ^ 2 = 1)
  have h3 : |(-3 : ℝ)| ≤ 3 := by norm_num
  have hY₁a : |Y₁| ≤ 3 * (1 / 1000) * 1 := by rw [hY₁]; exact abs_mul_le (abs_mul_le h3 hβ₁) hI1
  have hY₂a : |Y₂| ≤ 3 * (1 / 1000) * 1 := by rw [hY₂]; exact abs_mul_le (abs_mul_le h3 hβ₂) hI2
  have hX₁l : 1 * (998 / 1000) ≤ X₁ := by
    rw [hX₁]; exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hX₂l : 1 * (998 / 1000) ≤ X₂ := by
    rw [hX₂]; exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hX₁u : |X₁| ≤ 3 * (1002 / 1000) := by
    rw [hX₁]
    exact abs_mul_le (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
  have hX₂u : |X₂| ≤ 3 * (1002 / 1000) := by
    rw [hX₂]
    exact abs_mul_le (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
  set C2 := c ^ 2 - e ^ 2 with hC2
  set S2 := 2 * c * e with hS2
  have hn : C2 ^ 2 + S2 ^ 2 = 1 := by
    rw [hC2, hS2]; linear_combination (c ^ 2 + e ^ 2 + 1) * hce
  have hXX : X₁ = (C2 ^ 2 - S2 ^ 2) * X₂ - 2 * C2 * S2 * Y₂ := by
    linear_combination C2 * hRe - S2 * hIm - X₁ * hn
  have hYY : Y₁ = 2 * C2 * S2 * X₂ + (C2 ^ 2 - S2 ^ 2) * Y₂ := by
    linear_combination S2 * hRe + C2 * hIm - Y₁ * hn
  have hdot : X₁ * X₂ + Y₁ * Y₂ = (C2 ^ 2 - S2 ^ 2) * (X₂ ^ 2 + Y₂ ^ 2) := by
    rw [hXX, hYY]; ring
  have hcross : Y₁ * X₂ - X₁ * Y₂ = 2 * C2 * S2 * (X₂ ^ 2 + Y₂ ^ 2) := by
    rw [hXX, hYY]; ring
  have hN : (998 / 1000) ^ 2 ≤ X₂ ^ 2 + Y₂ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (show 998 / 1000 ≤ X₂ by linarith) 2
    linarith [sq_nonneg Y₂]
  have hC4 : 0 < C2 ^ 2 - S2 ^ 2 := by
    have h1 : 998 / 1000 * (998 / 1000) ≤ X₁ * X₂ :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h2 := abs_le.1 (abs_mul_le hY₁a hY₂a)
    have h4 : 0 < (C2 ^ 2 - S2 ^ 2) * (X₂ ^ 2 + Y₂ ^ 2) := by rw [← hdot]; linarith
    exact lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h4)
      (show 0 ≤ X₂ ^ 2 + Y₂ ^ 2 by positivity)
  have hC4c : C2 ^ 2 - S2 ^ 2 = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [hC2, hS2]; linear_combination (e ^ 2 + 1 - 7 * c ^ 2) * hce
  rw [hC4c] at hC4
  rcases le_or_gt (1 / 2) (c ^ 2) with hnear | hfar
  ·
    have hcn : 17 / 20 ≤ c ^ 2 := by
      by_contra hlt0
      have hlt := not_le.1 hlt0
      have hp := mul_nonneg (sub_nonneg.2 hnear) (sub_nonneg.2 hlt.le)
      have hp' : (c ^ 2 - 1 / 2) * (17 / 20 - c ^ 2) = -c ^ 4 + 27 / 20 * c ^ 2 - 17 / 40 := by
        ring
      linarith
    have hk : |Y₁ * X₂ - X₁ * Y₂| ≤ 2 * (3 * (1 / 1000) * 1 * (3 * (1002 / 1000))) := by
      have a1 := abs_le.1 (abs_mul_le hY₁a hX₂u)
      have a2 := abs_le.1 (abs_mul_le hX₁u hY₂a)
      rw [abs_le]; constructor <;> linarith
    rw [hcross] at hk
    have hk2 := sq_le_sq' (abs_le.1 hk).1 (abs_le.1 hk).2
    have hN2 : (998 / 1000) ^ 2 * (998 / 1000) ^ 2 ≤ (X₂ ^ 2 + Y₂ ^ 2) ^ 2 := by
      rw [sq (X₂ ^ 2 + Y₂ ^ 2)]
      exact mul_le_mul hN hN (by norm_num) (by linarith)
    have hS4 : (2 * C2 * S2) ^ 2 * ((998 / 1000) ^ 2 * (998 / 1000) ^ 2) ≤
        (2 * (3 * (1 / 1000) * 1 * (3 * (1002 / 1000)))) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN2 (sq_nonneg (2 * C2 * S2))
      rw [mul_pow] at hk2
      linarith
    have hC2l : 7 / 10 ≤ C2 := by rw [hC2]; linarith
    have hC2sq : (7 / 10) ^ 2 ≤ C2 ^ 2 := pow_le_pow_left₀ (by norm_num) hC2l 2
    have hK : 17 / 20 * (7 / 10) ^ 2 ≤ c ^ 2 * C2 ^ 2 :=
      mul_le_mul hcn hC2sq (by norm_num) (sq_nonneg c)
    have hS4e : (2 * C2 * S2) ^ 2 = 16 * e ^ 2 * (c ^ 2 * C2 ^ 2) := by rw [hS2]; ring
    have hK' := mul_le_mul_of_nonneg_left hK (sq_nonneg e)
    have he : e ^ 2 ≤ 1 / 10000 := by
      rw [hS4e] at hS4
      linarith
    exact plane_eq_near hce hc he hPQ hC3 hS3 hβ₁ hβ₂ hX₁ hX₂ hY₁ hY₂ hRe hIm
  ·
    have hc2 : c ^ 2 ≤ 3 / 20 := by
      by_contra hlt0
      have hlt := not_le.1 hlt0
      have hp := mul_nonneg (sub_nonneg.2 hfar.le) (sub_nonneg.2 hlt.le)
      have hp' : (1 / 2 - c ^ 2) * (c ^ 2 - 3 / 20) = -c ^ 4 + 13 / 20 * c ^ 2 - 3 / 40 := by
        ring
      linarith
    have hY : |Y₁ + Y₂| ≤ 6 / 1000 := by
      have a1 := abs_le.1 hY₁a
      have a2 := abs_le.1 hY₂a
      rw [abs_le]; constructor <;> linarith
    exact (heights_far hce hc2 hPQ hC3a hS3 hβ₁ hβ₂ hl hh hX₁ hX₂ hY hRe hz).elim

/-- The band coordinate: `s ↦ (s - 1/2)/1000`, in `[-1/2000, 1/2000]`; `0` on the core.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def width (s : I) : ℝ := ((s : ℝ) - 1 / 2) / 1000

/-- The vertical offset of the thickening: `u ↦ (u - 1/2)/20`, in `[-1/40, 1/40]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def lift (u : I) : ℝ := ((u : ℝ) - 1 / 2) / 20

/-- The real part `(2 + Re z³)(1 - 2β)` of the factor `W` of the band at `z` and band coordinate
`β`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def fX (z : ℂ) (β : ℝ) : ℝ := (2 + (z ^ 3).re) * (1 - 2 * β)

/-- The imaginary part `-3β Im z³` of the factor `W` of the band at `z` and band coordinate `β`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def fY (z : ℂ) (β : ℝ) : ℝ := -3 * β * (z ^ 3).im

/-- The thickened band about the `(2,3)` torus curve with height sign `h`: `(θ, s, u)` goes to the
point `θ² W` of the plane, `W = fX + i fY` at `β = width s`, at height `h Im θ³ + lift u`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def bandPoint (h : ℝ) (x : Circle × I × I) : ℝ × ℝ × ℝ :=
  (fX x.1 (width x.2.1) * ((x.1 : ℂ) ^ 2).re - fY x.1 (width x.2.1) * ((x.1 : ℂ) ^ 2).im,
    fX x.1 (width x.2.1) * ((x.1 : ℂ) ^ 2).im + fY x.1 (width x.2.1) * ((x.1 : ℂ) ^ 2).re,
    h * ((x.1 : ℂ) ^ 3).im + lift x.2.2)

/-- Two points of the circle are `μκ̄` and `μκ` for some `μ, κ` with `Re κ ≥ 0` (`κ` half their
quotient).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem exists_mid (θ₁ θ₂ : Circle) :
    ∃ μ κ : Circle, θ₁ = μ * κ⁻¹ ∧ θ₂ = μ * κ ∧ 0 ≤ (κ : ℂ).re := by
  obtain ⟨s₁, rfl⟩ := Circle.exp_surjective θ₁
  obtain ⟨s₂, rfl⟩ := Circle.exp_surjective θ₂
  rcases le_or_gt 0 ((Circle.exp ((s₂ - s₁) / 2) : ℂ).re) with hk | hk
  · refine ⟨Circle.exp ((s₁ + s₂) / 2), Circle.exp ((s₂ - s₁) / 2), ?_, ?_, hk⟩
    · rw [eq_mul_inv_iff_mul_eq, ← Circle.exp_add]
      congr 1; ring
    · rw [← Circle.exp_add]
      congr 1; ring
  · refine ⟨Circle.exp ((s₁ + s₂) / 2 + Real.pi), Circle.exp ((s₂ - s₁) / 2 + Real.pi), ?_, ?_,
      ?_⟩
    · rw [eq_mul_inv_iff_mul_eq, ← Circle.exp_add]
      congr 1; ring
    · rw [← Circle.exp_add, show (s₁ + s₂) / 2 + Real.pi + ((s₂ - s₁) / 2 + Real.pi) =
        s₂ + 2 * Real.pi by ring, Circle.exp_add_two_pi]
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hk ⊢
      rw [Real.cos_add_pi]
      linarith

/-- The real part of `x ȳ`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem re_mul_conj (x y : ℂ) : (x * conj y).re = x.re * y.re + x.im * y.im := by
  simp [Complex.mul_re]

/-- The imaginary part of `x ȳ`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem im_mul_conj (x y : ℂ) : (x * conj y).im = x.im * y.re - x.re * y.im := by
  simp [Complex.mul_im]; ring

/-- A point of the circle has `Re² + Im² = 1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem re_sq_add_im_sq (z : ℂ) (hz : Complex.normSq z = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [Complex.normSq_apply] at hz
  linear_combination hz

/-- The band coordinate lies in `[-1/1000, 1/1000]`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem abs_width (s : I) : |width s| ≤ 1 / 1000 := by
  have := s.2.1
  have := s.2.2
  unfold width
  rw [abs_le]; constructor <;> linarith

/-- Two vertical offsets differ by at most `1/10`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem abs_lift_sub (u v : I) : |lift v - lift u| ≤ 1 / 10 := by
  have := u.2.1
  have := u.2.2
  have := v.2.1
  have := v.2.2
  unfold lift
  rw [abs_le]; constructor <;> linarith

/-- The band coordinate determines `s`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem width_injective : Function.Injective width := fun s s' h =>
  Subtype.ext (by unfold width at h; linarith)

/-- The vertical offset determines `u`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem lift_injective : Function.Injective lift := fun u u' h =>
  Subtype.ext (by unfold lift at h; linarith)

/-- The thickened band is injective for either height sign `h = ±1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem bandPoint_injective (h : ℝ) (hh : h ^ 2 = 1) : Function.Injective (bandPoint h) := by
  rintro ⟨θ₁, s₁, u₁⟩ ⟨θ₂, s₂, u₂⟩ heq
  obtain ⟨μ, κ, rfl, rfl, hκ⟩ := exists_mid θ₁ θ₂
  simp only [bandPoint, Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  have e1 : ((μ * κ⁻¹ : Circle) : ℂ) = (μ : ℂ) * conj (κ : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  have e2 : ((μ * κ : Circle) : ℂ) = (μ : ℂ) * (κ : ℂ) := Circle.coe_mul _ _
  simp only [e1, e2] at h1 h2 h3
  unfold fX fY at h1 h2
  set m : ℂ := (μ : ℂ) with hm
  set k : ℂ := (κ : ℂ) with hk
  have hmn : Complex.normSq m = 1 := Circle.normSq_coe μ
  have hkn : Complex.normSq k = 1 := Circle.normSq_coe κ
  have hce := re_sq_add_im_sq k hkn
  have hPQ := re_sq_add_im_sq (m ^ 3) (by rw [map_pow, hmn, one_pow])
  have hab := re_sq_add_im_sq (m ^ 2) (by rw [map_pow, hmn, one_pow])
  have hC3 : (k ^ 3).re = k.re ^ 3 - 3 * k.re * k.im ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have hS3 : (k ^ 3).im = 3 * k.re ^ 2 * k.im - k.im ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have hC2 : (k ^ 2).re = k.re ^ 2 - k.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have hS2 : (k ^ 2).im = 2 * k.re * k.im := by
    rw [sq, Complex.mul_im]; ring
  have p3 : (m * conj k) ^ 3 = m ^ 3 * conj (k ^ 3) := by rw [mul_pow, map_pow]
  have p2 : (m * conj k) ^ 2 = m ^ 2 * conj (k ^ 2) := by rw [mul_pow, map_pow]
  rw [p3, p2, re_mul_conj, im_mul_conj, re_mul_conj, im_mul_conj] at h1 h2
  rw [p3, im_mul_conj] at h3
  rw [mul_pow, mul_pow, Complex.mul_re, Complex.mul_im, Complex.mul_re, Complex.mul_im] at h1 h2
  rw [mul_pow, Complex.mul_im] at h3
  rw [hC2, hS2] at h1 h2
  set a := (m ^ 2).re
  set b := (m ^ 2).im
  set P := (m ^ 3).re
  set Q := (m ^ 3).im
  set C3 := (k ^ 3).re
  set S3 := (k ^ 3).im
  set c := k.re
  set e := k.im
  set β₁ := width s₁
  set β₂ := width s₂
  set X₁ := (2 + (P * C3 + Q * S3)) * (1 - 2 * β₁) with hX₁
  set X₂ := (2 + (P * C3 - Q * S3)) * (1 - 2 * β₂) with hX₂
  set Y₁ := -3 * β₁ * (Q * C3 - P * S3) with hY₁
  set Y₂ := -3 * β₂ * (Q * C3 + P * S3) with hY₂
  have hRe : (c ^ 2 - e ^ 2) * (X₁ - X₂) + 2 * c * e * (Y₁ + Y₂) = 0 := by
    linear_combination a * h1 + b * h2 -
      ((c ^ 2 - e ^ 2) * (X₁ - X₂) + 2 * c * e * (Y₁ + Y₂)) * hab
  have hIm : (c ^ 2 - e ^ 2) * (Y₁ - Y₂) - 2 * c * e * (X₁ + X₂) = 0 := by
    linear_combination (-b) * h1 + a * h2 -
      ((c ^ 2 - e ^ 2) * (Y₁ - Y₂) - 2 * c * e * (X₁ + X₂)) * hab
  have hz : h * (Q * C3 - P * S3) + lift u₁ = h * (Q * C3 + P * S3) + lift u₂ := by
    linear_combination h3
  obtain ⟨he0, hβ⟩ := key hce hκ hPQ hC3 hS3 (abs_width s₁) (abs_width s₂)
    (abs_lift_sub u₁ u₂) hh hX₁ hX₂ hY₁ hY₂ hRe hIm hz
  have hc1 : c = 1 := by
    rw [he0] at hce
    have h0 : (c - 1) * (c + 1) = 0 := by linear_combination hce
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  have hκ1 : κ = 1 := Circle.ext (Complex.ext (by simpa using hc1) (by simpa using he0))
  have hs : s₁ = s₂ := width_injective hβ
  subst hκ1 hs
  have hu : lift u₁ = lift u₂ := by
    simp only [he0, hc1] at hS3
    rw [hS3] at hz
    linarith
  rw [lift_injective hu, inv_one]

/-- The `n`-th power of `exp (x i)`: its real part is `cos (n x)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem exp_pow_re (x : ℝ) (n : ℕ) : ((Circle.exp x : ℂ) ^ n).re = Real.cos (n * x) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show (n : ℂ) * (↑x * Complex.I) = ↑((n : ℝ) * x) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The `n`-th power of `exp (x i)`: its imaginary part is `sin (n x)`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem exp_pow_im (x : ℝ) (n : ℕ) : ((Circle.exp x : ℂ) ^ n).im = Real.sin (n * x) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show (n : ℂ) * (↑x * Complex.I) = ↑((n : ℝ) * x) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- The band at the angle `2πt`, in the angles `4πt` and `6πt` of the torus curve: the point
`((2 + cos 6πt)(1 - 2β) cos 4πt + 3β sin 6πt sin 4πt,
(2 + cos 6πt)(1 - 2β) sin 4πt - 3β sin 6πt cos 4πt, h sin 6πt + lift u)`, `β = width s`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem bandPoint_exp (h t : ℝ) (s u : I) :
    bandPoint h (Circle.exp (2 * Real.pi * t), s, u) =
      ((2 + Real.cos (6 * Real.pi * t)) * (1 - 2 * width s) * Real.cos (4 * Real.pi * t) +
          3 * width s * Real.sin (6 * Real.pi * t) * Real.sin (4 * Real.pi * t),
        (2 + Real.cos (6 * Real.pi * t)) * (1 - 2 * width s) * Real.sin (4 * Real.pi * t) -
          3 * width s * Real.sin (6 * Real.pi * t) * Real.cos (4 * Real.pi * t),
        h * Real.sin (6 * Real.pi * t) + lift u) := by
  have e2 : ((2 : ℕ) : ℝ) * (2 * Real.pi * t) = 4 * Real.pi * t := by push_cast; ring
  have e3 : ((3 : ℕ) : ℝ) * (2 * Real.pi * t) = 6 * Real.pi * t := by push_cast; ring
  simp only [bandPoint, fX, fY, exp_pow_re, exp_pow_im, e2, e3]
  ext <;> simp only <;> ring

/-- The framed link of `ℝ³` with one component, the thickened band `bandPoint h` about the `(2,3)`
torus curve with height sign `h = ±1`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def bandLink (h : ℝ) (hh : h ^ 2 = 1) : FramedLink (ℝ × ℝ × ℝ) where
  ι := Fin 1
  toFun _ := ⟨bandPoint h, by unfold bandPoint fX fY width lift; fun_prop⟩
  injective := by
    rintro ⟨k, x⟩ ⟨k', x'⟩ hx
    obtain rfl : k = k' := Subsingleton.elim _ _
    simp only [ContinuousMap.coe_mk] at hx
    rw [bandPoint_injective h hh hx]

/-- The framed trefoil: the thickened flat band about the `(2,3)` torus curve at height
`-sin 3s` (the heights of the standing right-handed trefoil diagram).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def trefoilBand : FramedLink (ℝ × ℝ × ℝ) := bandLink (-1) (by norm_num)

/-- A variant of the framed trefoil: the same flat band about the same plane curve, at height
`+sin 3s` instead of `-sin 3s` (every crossing switched: the left-handed trefoil).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def trefoilBandMirror : FramedLink (ℝ × ℝ × ℝ) := bandLink 1 (by norm_num)

end TrefoilBandModel
