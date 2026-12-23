import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Models.KinkedUnknot

noncomputable section

namespace KinkedUnknotModel

open Set Real unitInterval

/-- Three linear equations with nonzero determinant have only the zero solution.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem lin3_eq_zero {a b c d e f g h i x y z : ℝ}
    (hdet : a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) ≠ 0)
    (E1 : a * x + b * y + c * z = 0) (E2 : d * x + e * y + f * z = 0)
    (E3 : g * x + h * y + i * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have : (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) * x = 0 := by
      linear_combination (e * i - f * h) * E1 - (b * i - c * h) * E2 + (b * f - c * e) * E3
    exact (mul_eq_zero.1 this).resolve_left hdet
  · have : (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) * y = 0 := by
      linear_combination -(d * i - f * g) * E1 + (a * i - c * g) * E2 - (a * f - c * d) * E3
    exact (mul_eq_zero.1 this).resolve_left hdet
  · have : (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) * z = 0 := by
      linear_combination (d * h - e * g) * E1 - (a * h - b * g) * E2 + (a * e - b * d) * E3
    exact (mul_eq_zero.1 this).resolve_left hdet

/-- `|x y| ≤ a b` from `|x| ≤ a`, `|y| ≤ b`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem abs_mul_le_of {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The local algebra of the band: two points of the thickened band with nearby parameters
(`|C - C'|, |S - S'| ≤ 1/100`, `|m|, |m'| ≤ 1/200`) and the same first two coordinates have the
same parameters.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem band_local {C S C' S' m m' : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (hCS' : C' ^ 2 + S' ^ 2 = 1)
    (hp : |C - C'| ≤ 1 / 100) (hq : |S - S'| ≤ 1 / 100) (hm' : |m'| ≤ 1 / 200)
    (hx : C * (S - m) = C' * (S' - m'))
    (hy : S + m * (C ^ 2 - S ^ 2) = S' + m' * (C' ^ 2 - S' ^ 2)) :
    C = C' ∧ S = S' ∧ m = m' := by
  obtain ⟨p, hpd⟩ : ∃ p, p = C - C' := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = S - S' := ⟨_, rfl⟩
  rw [← hpd] at hp
  rw [← hqd] at hq
  have hC : |C| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg S]
  have hS : |S| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg C]
  have hD : |C ^ 2 - S ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg C, sq_nonneg S]
  have b1 := abs_mul_le_of hC hp
  have b2 := abs_mul_le_of hS hq
  have b3 := abs_mul_le_of hq hq
  have b4 := abs_mul_le_of hS hm'
  have b5 := abs_mul_le_of hq hm'
  set e1 := -(C * p) + 3 * (S * q) - q * q + 2 * (S * m') - q * m' with he1
  set e2 := -4 * (S * m') + 2 * (q * m') with he2
  have he1b : |e1| ≤ 1 / 10 := by
    rw [abs_le] at b1 b2 b3 b4 b5 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]
  have he2b : |e2| ≤ 1 / 40 := by
    rw [abs_le] at b4 b5 ⊢
    constructor <;> linarith [b4.1, b4.2, b5.1, b5.2]
  have hT1 := abs_mul_le_of hD he1b
  have hC2 : |2 * C ^ 2 - C * p| ≤ 2 + 1 / 100 := by
    rw [abs_le] at b1 ⊢
    constructor <;> nlinarith [sq_nonneg C, b1.1, b1.2]
  have hT2 := abs_mul_le_of hC2 he2b
  have hmain : 7 / 8 ≤ 2 * (C ^ 2 - S ^ 2) ^ 2 + 2 * C ^ 2 := by
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
    rw [hS2]
    nlinarith [sq_nonneg (C ^ 2 - 3 / 8)]
  have hdet : (S' - m') * ((1 - m' * (S + S')) * 0 - (C ^ 2 - S ^ 2) * (S + S')) -
      C * (m' * (C + C') * 0 - (C ^ 2 - S ^ 2) * (C + C')) +
      -C * (m' * (C + C') * (S + S') - (1 - m' * (S + S')) * (C + C')) ≠ 0 := by
    have hexp : (S' - m') * ((1 - m' * (S + S')) * 0 - (C ^ 2 - S ^ 2) * (S + S')) -
        C * (m' * (C + C') * 0 - (C ^ 2 - S ^ 2) * (C + C')) +
        -C * (m' * (C + C') * (S + S') - (1 - m' * (S + S')) * (C + C')) =
        2 * (C ^ 2 - S ^ 2) ^ 2 + 2 * C ^ 2 + (C ^ 2 - S ^ 2) * e1 - C * p +
          (2 * C ^ 2 - C * p) * e2 := by
      rw [he1, he2]
      have hC' : C' = C - p := by linarith
      have hS' : S' = S - q := by linarith
      rw [hC', hS']
      ring
    rw [hexp]
    rw [abs_le] at hT1 hT2 b1
    intro h0
    linarith [hT1.1, hT2.1, b1.2]
  have E1 : (S' - m') * (C - C') + C * (S - S') + -C * (m - m') = 0 := by
    linear_combination hx
  have E2 : m' * (C + C') * (C - C') + (1 - m' * (S + S')) * (S - S') +
      (C ^ 2 - S ^ 2) * (m - m') = 0 := by
    linear_combination hy
  have E3 : (C + C') * (C - C') + (S + S') * (S - S') + 0 * (m - m') = 0 := by
    linear_combination hCS - hCS'
  obtain ⟨h1, h2, h3⟩ := lin3_eq_zero hdet E1 E2 E3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The band of the kink at height factor `c ≠ 0`: one thickened annulus
`(θ, s, u) ↦ (C (S - m), S + m (C² - S²), c C + τ)`, `θ = C + iS`, `m = (s - 1/2)/100`,
`τ = c (u - 1/2)/100`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def kinkBand (c : ℝ) (hc : c ≠ 0) : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := ⟨fun x => ((x.1 : ℂ).re * ((x.1 : ℂ).im - ((x.2.1 : ℝ) - 1 / 2) / 100),
    (x.1 : ℂ).im + ((x.2.1 : ℝ) - 1 / 2) / 100 * ((x.1 : ℂ).re ^ 2 - (x.1 : ℂ).im ^ 2),
    c * (x.1 : ℂ).re + c * ((x.2.2 : ℝ) - 1 / 2) / 100), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hn : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
      have := Circle.normSq_coe w
      rw [Complex.normSq_apply] at this
      nlinarith [this]
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hs0' := s'.2.1
    have hs1' := s'.2.2
    have hu0 := u.2.1
    have hu1 := u.2.2
    have hu0' := u'.2.1
    have hu1' := u'.2.2
    have hC : (θ : ℂ).re - (θ' : ℂ).re = ((u' : ℝ) - u) / 100 := by
      have : c * ((θ : ℂ).re - (θ' : ℂ).re - ((u' : ℝ) - u) / 100) = 0 := by
        linear_combination h3
      have := (mul_eq_zero.1 this).resolve_left hc
      linarith
    have hp : |(θ : ℂ).re - (θ' : ℂ).re| ≤ 1 / 100 := by
      rw [hC, abs_le]
      constructor <;> linarith
    have hD : ∀ w : Circle, |(w : ℂ).re ^ 2 - (w : ℂ).im ^ 2| ≤ 1 := fun w => by
      have := hn w
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (w : ℂ).re, sq_nonneg (w : ℂ).im]
    have hm : |((s : ℝ) - 1 / 2) / 100| ≤ 1 / 200 := by
      rw [abs_le]
      constructor <;> linarith
    have hm' : |((s' : ℝ) - 1 / 2) / 100| ≤ 1 / 200 := by
      rw [abs_le]
      constructor <;> linarith
    have hq : |(θ : ℂ).im - (θ' : ℂ).im| ≤ 1 / 100 := by
      have e : (θ : ℂ).im - (θ' : ℂ).im =
          ((s' : ℝ) - 1 / 2) / 100 * ((θ' : ℂ).re ^ 2 - (θ' : ℂ).im ^ 2) -
            ((s : ℝ) - 1 / 2) / 100 * ((θ : ℂ).re ^ 2 - (θ : ℂ).im ^ 2) := by
        linear_combination h2
      have k1 := abs_mul_le_of hm' (hD θ')
      have k2 := abs_mul_le_of hm (hD θ)
      rw [e, abs_le]
      rw [abs_le] at k1 k2
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    obtain ⟨e1, e2, e3⟩ := band_local (hn θ) (hn θ') hp hq hm' h1 h2
    have hθ : θ = θ' := Circle.ext (Complex.ext e1 e2)
    subst hθ
    have hs : s = s' := Subtype.ext (by linarith)
    have hu : u = u' := Subtype.ext (by linarith)
    subst hs
    subst hu
    rfl

/-- The band of the positive kink (height factor `-1`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def posKinkBand : FramedLink (ℝ × ℝ × ℝ) := kinkBand (-1) (by norm_num)

/-- The band of the negative kink (height factor `1`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
def negKinkBand : FramedLink (ℝ × ℝ × ℝ) := kinkBand 1 one_ne_zero

end KinkedUnknotModel
