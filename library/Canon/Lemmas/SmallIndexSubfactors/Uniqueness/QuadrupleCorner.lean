import Mathlib.Analysis.Complex.Basic

/-!
# The corner of size four of the square of the quadruple point `2221`

After a gauge the renormalised corner of the square of `2221` is fixed by a matrix of size three
with diagonal phases `e₀, e₁, e₂` and off-diagonal phases scaled by the modulus `d`, whose rows and
columns have the sum `-g / d`, with `g = d ^ 2 - 1`.  The unitarity relations make it circulant and
leave two possible values for the sum of the two off-diagonal phases, complex conjugate to each
other.

## Main results

* `SmallIndexSubfactors.quadruple_corner`: the classification.
* `SmallIndexSubfactors.eq_or_eq_swap_of_add_eq`: two numbers of absolute value one are fixed, up
  to order, by their sum when it is not zero.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- A number of absolute value one times its conjugate. -/
private theorem mul_conj_of_norm {p : ℂ} (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj', hp]
  norm_num

/-- Two numbers of absolute value one are fixed up to order by their sum when it is not zero. -/
theorem eq_or_eq_swap_of_add_eq {p q r s : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hs : ‖s‖ = 1) (h : p + q = r + s) (h0 : p + q ≠ 0) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have h' : conj p + conj q = conj r + conj s := by rw [← map_add, ← map_add, h]
  have := mul_conj_of_norm hp
  have := mul_conj_of_norm hq
  have := mul_conj_of_norm hr
  have := mul_conj_of_norm hs
  have hn : conj p + conj q ≠ 0 := fun hh => h0 ((map_eq_zero conj).1 (by rw [map_add]; exact hh))
  have hpq : p * q = r * s := by
    apply mul_right_cancel₀ hn
    linear_combination q * mul_conj_of_norm hp + p * mul_conj_of_norm hq -
      s * mul_conj_of_norm hr - r * mul_conj_of_norm hs + h + r * s * (-h')
  rcases mul_eq_zero.1 (show (p - r) * (p - s) = 0 by linear_combination p * h - hpq) with h1 | h1
  · exact .inl ⟨sub_eq_zero.1 h1, by linear_combination h - h1⟩
  · exact .inr ⟨sub_eq_zero.1 h1, by linear_combination h - h1⟩

/-- In the circulant case the two relations on the off-diagonal phases fix their sum up to
conjugation. -/
private theorem circulant_sum {a b : ℂ} {d g : ℝ} (hd : 0 < d) (hg : g = d ^ 2 - 1)
    (hd4 : 4 < d ^ 2) (hD : d ^ 4 - 5 * d ^ 2 + 1 = 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hR : g * (a.re + b.re) + d ^ 2 * (a.re * b.re + a.im * b.im) = -d ^ 2 - 1)
    (hI : g * (a.im - b.im) + 3 * d ^ 2 * (a.im * b.re - a.re * b.im) = 0) :
    (a + b).re = -3 / (2 * g) ∧ (a + b).im ^ 2 = 1 / (4 * d ^ 2) := by
  have na : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  have nb : b.re * b.re + b.im * b.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
  have hg0 : 0 < g := by linarith
  have hne : a.im - b.im ≠ 0 := fun h0 => by
    rw [sub_eq_zero] at h0
    rw [← h0] at hR nb
    rcases mul_eq_zero.1 (show (a.re - b.re) * (a.re + b.re) = 0 by linear_combination na - nb)
      with h1 | h1
    · rw [← sub_eq_zero.1 h1] at hR
      nlinarith [mul_self_nonneg (a.re + 1), mul_self_nonneg a.im]
    · rw [show b.re = -a.re by linarith] at hR
      nlinarith [mul_self_nonneg a.im]
  have key : (a.im - b.im) * (g * (a.re + b.re) + 3 / 2 * d ^ 2 *
      ((a.re + b.re) ^ 2 + (a.im + b.im) ^ 2)) = 0 := by
    linear_combination (a.re + b.re) * hI + 3 / 2 * d ^ 2 * (a.im + b.im) * (na - nb)
  have h2 := (mul_eq_zero.1 key).resolve_left hne
  have hm : d ^ 2 * ((a.re + b.re) ^ 2 + (a.im + b.im) ^ 2) = 1 := by
    linear_combination h2 - hR - d ^ 2 / 2 * na - d ^ 2 / 2 * nb
  have hS : a.re + b.re = -3 / (2 * g) := by
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * h2 - 3 * hm
  refine ⟨by simpa using hS, ?_⟩
  simp only [Complex.add_im]
  rw [hS] at hm
  field_simp at hm ⊢
  rw [hg] at hm hg0
  nlinarith [hm, hD]

/-- In the symmetric case two phases agree. -/
private theorem eq_or_eq_or_eq_of_im {a b h : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hh : ‖h‖ = 1)
    (hI : b * conj h - b * conj a - a * conj h =
      conj b * h - conj b * a - conj a * h) : a = b ∨ b = h ∨ h = a := by
  have h0 : (a - b) * ((b - h) * (h - a)) = 0 := by
    linear_combination a * b * h * hI -
      (b ^ 2 * a) * mul_conj_of_norm hh + (b ^ 2 * h) * mul_conj_of_norm ha +
      (a ^ 2 * b) * mul_conj_of_norm hh + (a * h ^ 2) * mul_conj_of_norm hb -
      (a ^ 2 * h) * mul_conj_of_norm hb - (b * h ^ 2) * mul_conj_of_norm ha
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact .inl (sub_eq_zero.1 h1)
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact .inr (.inl (sub_eq_zero.1 h2))
    · exact .inr (.inr (sub_eq_zero.1 h2))

/-- The equation of one row: the two off-diagonal phases and the real part of their product. -/
private theorem re_of_row {e a b : ℂ} {d g : ℝ} (hg : g = d ^ 2 - 1)
    (hD : d ^ 4 - 5 * d ^ 2 + 1 = 0) (hd : 0 < d) (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : (d : ℂ) * e + d ^ 2 * (a + b) + g = 0) :
    g * (a.re + b.re) + d ^ 2 * (a.re * b.re + a.im * b.im) = -d ^ 2 - 1 := by
  have hre : d * e.re + d ^ 2 * (a.re + b.re) + g = 0 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re h
  have him : d * e.im + d ^ 2 * (a.im + b.im) = 0 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.im h
  have ne' : e.re * e.re + e.im * e.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, he, one_pow]
  have na : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  have nb : b.re * b.re + b.im * b.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
  apply mul_left_cancel₀ (show (2 * d ^ 2 : ℝ) ≠ 0 by positivity)
  linear_combination (d ^ 2 * (a.re + b.re) + g - d * e.re) * hre +
    (d ^ 2 * (a.im + b.im) - d * e.im) * him + d ^ 2 * ne' - d ^ 4 * na - d ^ 4 * nb -
    (g + d ^ 2 - 1) * hg - hD

/-- **The classification of the corner.**  With the six off-diagonal phases `a, b, c, h, k, l` in
the rows `(e₀, d a, d b)`, `(d c, e₁, d h)`, `(d k, d l, e₂)`, all rows and columns of sum
`-g / d` and the first two rows orthogonal after the correction `g`, the matrix is circulant and
the sum `a + b` has one of two conjugate values. -/
theorem quadruple_corner {e₀ e₁ e₂ a b c h k l : ℂ} {d g : ℝ} (hd : 0 < d) (hg : g = d ^ 2 - 1)
    (hd4 : 4 < d ^ 2) (hD : d ^ 4 - 5 * d ^ 2 + 1 = 0) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hh : ‖h‖ = 1) (hk : ‖k‖ = 1)
    (hl : ‖l‖ = 1)
    (r₀ : (d : ℂ) * e₀ + d ^ 2 * (a + b) + g = 0) (c₀ : (d : ℂ) * e₀ + d ^ 2 * (c + k) + g = 0)
    (r₁ : (d : ℂ) * e₁ + d ^ 2 * (c + h) + g = 0) (c₁ : (d : ℂ) * e₁ + d ^ 2 * (a + l) + g = 0)
    (r₂ : (d : ℂ) * e₂ + d ^ 2 * (k + l) + g = 0) (c₂ : (d : ℂ) * e₂ + d ^ 2 * (b + h) + g = 0)
    (ho : (d : ℂ) * (e₀ * conj c + a * conj e₁) + d ^ 2 * (b * conj h) + g = 0) :
    (h = a ∧ k = a ∧ c = b ∧ l = b ∧ e₁ = e₀ ∧ e₂ = e₀) ∧
      (a + b).re = -3 / (2 * g) ∧ (a + b).im ^ 2 = 1 / (4 * d ^ 2) := by
  have hdc : ((d : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hd.ne')
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hsum : a + b = c + k := mul_left_cancel₀ hdc (by linear_combination r₀ - c₀)
  have hsum₁ : c + h = a + l := mul_left_cancel₀ hdc (by linear_combination r₁ - c₁)
  have hsum₂ : k + l = b + h := mul_left_cancel₀ hdc (by linear_combination r₂ - c₂)
  have hne : ∀ {e p q : ℂ}, ‖e‖ = 1 → (d : ℂ) * e + d ^ 2 * (p + q) + g = 0 → p + q ≠ 0 := by
    intro e p q he hh h0
    rw [h0, mul_zero, add_zero] at hh
    have hg0 : 0 < g := by linarith
    have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hh)
    simp [he, abs_of_pos hd, abs_of_pos hg0] at this
    nlinarith
  have hR := re_of_row hg hD hd he₀ ha hb r₀
  have ho' : (d : ℂ) * (conj e₀ * c + conj a * e₁) + d ^ 2 * (conj b * h) + g = 0 := by
    simpa using congrArg conj ho
  rcases eq_or_eq_swap_of_add_eq ha hb hc hk hsum (hne he₀ r₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : h = l := by linear_combination hsum₁
    have e0 : conj ((d : ℂ) * e₀ + d ^ 2 * (a + b) + g) = 0 := by rw [r₀, map_zero]
    have e1 : conj ((d : ℂ) * e₁ + d ^ 2 * (a + h) + g) = 0 := by rw [r₁, map_zero]
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal] at e0 e1
    have hI : b * conj h - b * conj a - a * conj h =
        conj b * h - conj b * a - conj a * h := by
      apply mul_left_cancel₀ hdc
      linear_combination ho - ho' - conj a * r₀ - a * e1 + a * e0 + conj a * r₁
    rcases eq_or_eq_or_eq_of_im ha hb hh hI with rfl | rfl | rfl
    · exfalso
      have na : a.re * a.re + a.im * a.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
      nlinarith [mul_self_nonneg (a.re + 1), mul_self_nonneg a.im]
    · exfalso
      have hR' := re_of_row hg hD hd he₂ hb hb r₂
      have nb : b.re * b.re + b.im * b.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
      nlinarith [mul_self_nonneg (b.re + 1), mul_self_nonneg b.im]
    · exfalso
      have hR' := re_of_row hg hD hd he₁ ha ha r₁
      have na : h.re * h.re + h.im * h.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
      nlinarith [mul_self_nonneg (h.re + 1), mul_self_nonneg h.im]
  · rcases eq_or_eq_swap_of_add_eq hb hh ha hl (by linear_combination hsum₁)
      (hne he₁ r₁) with ⟨hba, hhl⟩ | ⟨hbl, hha⟩
    · exfalso
      rw [← hba] at hR
      have nb : b.re * b.re + b.im * b.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hb, one_pow]
      nlinarith [mul_self_nonneg (b.re + 1), mul_self_nonneg b.im]
    · subst l h
      have he1 : e₁ = e₀ := mul_left_cancel₀ hd0 (by linear_combination r₁ - r₀)
      have he2 : e₂ = e₀ := mul_left_cancel₀ hd0 (by linear_combination r₂ - r₀)
      refine ⟨⟨rfl, rfl, rfl, rfl, he1, he2⟩, circulant_sum hd hg hd4 hD ha hb hR ?_⟩
      have e0 : conj ((d : ℂ) * e₀ + d ^ 2 * (a + b) + g) = 0 := by rw [r₀, map_zero]
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal] at e0
      rw [he1] at ho
      have hz : (d : ℂ) ^ 2 * (b * conj a - 2 * (a * conj b) - 2) - (g : ℂ) * (a + conj b) + g =
          0 := by
        linear_combination ho - conj b * r₀ - a * e0 + (d : ℂ) ^ 2 * mul_conj_of_norm ha +
          (d : ℂ) ^ 2 * mul_conj_of_norm hb
      have := congrArg Complex.im hz
      simp [← Complex.ofReal_pow] at this
      linarith

end SmallIndexSubfactors
