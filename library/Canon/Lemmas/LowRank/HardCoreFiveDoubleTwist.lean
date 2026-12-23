import Canon.Lemmas.LowRank.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Modular data of rank five: the double transposition, by the twists

Let `N, S, d, θ` be modular data with Galois symmetry on five self-dual labels `one, x, a, b, z`
whose `S`-matrix has the shape that a Galois permutation `(one x)(a b)` forces:

```
  1      d x      d a      d b      d z
  d x    1        k d b    k d a    l d z
  d a    k d b    p        q        ρ d z
  d b    k d a    q        p        k l ρ d z
  d z    l d z    ρ d z    k l ρ d z    ω d z
```

with signs `k`, `l` and integers `ρ`, `ω`, and suppose that the numbers `(d a + k l d b) / d z`,
`(p + k l q) / d z`, `(d a - k l d b) / (1 - l d x)` are rational, that `d z ^ 2 / (l d x)` is an
integer and that a field automorphism inverts `d x`.  Such data do not exist:
`ModularData.IsCongruenceData.false_of_double_transposition_normal_form`.

Write `e = l d x`, `A = d a + k l d b`, `B = d a - k l d b`, `P = p + k l q`.  Orthogonality of
the rows gives `(ρ A - P) ^ 2 = D ^ 2 = (2 + 2 ρ ^ 2 + ω ^ 2) d z ^ 2`, so `ρ A - P = c d z` for
an integer `c` with `c ^ 2 = 2 + 2 ρ ^ 2 + ω ^ 2`; then `K = c (c + ω)` is `4` or at least `8`,
`(c + ω) (1 + e) = (2 - K) d z`, and `B ≠ 0`.  The relations of the modular group then exclude
both values of the twist of `x`:

* if `θ x ≠ 1`, the entries `(one, one)`, `(x, x)`, `(one, z)`, `(x, z)` combine to
  `(1 - e) - W q (1 + e) = g ξ (1 + ξ)` with `q = 2 / (K - 2)` and roots of unity `W`, `g`,
  `ξ ≠ 1`, so that `| |1 - e| - q |1 + e| | < 2`, and the same for `1 / e` by the automorphism;
  this fails for `q = 1`, and for `q ≤ 1 / 3` because then `9 |e| ≤ (1 + e) ^ 2`;
* if `θ x = 1`, the entries `(one, z)`, `(x, z)` give `θ a = θ b`, and the entries `(one, a)`,
  `(x, a)`, `(one, z)`, `(a, z)`, `(z, z)` give `θ z ^ 2 = -θ a`, then `θ z = ± 1` and
  `B ^ 2 = 3 (1 - e) ^ 2`, against the rationality of `B / (1 - e)`.
-/

namespace ModularData.IsCongruenceData

open Finset
open scoped ComplexConjugate

/-- The integers of the double transposition: for integers with `c ^ 2 = 2 + 2 ρ ^ 2 + ω ^ 2` the
number `c * (c + ω)` is at least four, and is four or at least eight. -/
private theorem arith {c ω ρ : ℤ} (hc : c ^ 2 = 2 + 2 * ρ ^ 2 + ω ^ 2) :
    c + ω ≠ 0 ∧ 4 ≤ c * (c + ω) ∧ ρ ≠ 0 ∧
      (c * (c + ω) = 4 ∨ (8 ≤ c * (c + ω) ∧ 9 * (c + ω) ^ 2 ≤ (c * (c + ω) - 2) ^ 2)) := by
  have hprod : (c - ω) * (c + ω) = 2 * (1 + ρ ^ 2) := by linear_combination hc
  have heven : Even ((c - ω) * (c + ω)) := ⟨1 + ρ ^ 2, by rw [hprod]; ring⟩
  have hiff : Even (c - ω) ↔ Even (c + ω) := by rw [Int.even_sub, Int.even_add]
  have hb : Even (c + ω) := by
    rcases Int.even_mul.mp heven with h | h
    · exact hiff.mp h
    · exact h
  obtain ⟨a, ha⟩ := hiff.mpr hb
  obtain ⟨b, hb⟩ := hb
  have hab : 2 * (a * b) = 1 + ρ ^ 2 := by
    have h1 : (a + a) * (b + b) = 2 * (1 + ρ ^ 2) := by rw [← ha, ← hb]; exact hprod
    have h2 : (a + a) * (b + b) = 4 * (a * b) := by ring
    linarith
  have hcab : c = a + b := by omega
  have hK : c * (c + ω) = 2 * b ^ 2 + 2 * (a * b) := by rw [hb, hcab]; ring
  have hn : 1 ≤ a * b := by nlinarith [sq_nonneg ρ]
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hn
  have hbsq : 1 ≤ b ^ 2 := by
    have := sq_nonneg b
    have h2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    omega
  have hρ : ρ ≠ 0 := by
    rintro rfl
    omega
  refine ⟨by rw [hb]; omega, by rw [hK]; omega, hρ, ?_⟩
  rw [hK, hb]
  obtain h1 | h2 | h3 : a * b = 1 ∨ a * b = 2 ∨ 3 ≤ a * b := by omega
  · left
    have hb1 : b = 1 ∨ b = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h1)
    rcases hb1 with rfl | rfl <;> omega
  · exfalso
    have h3 : ρ ^ 2 = 3 := by omega
    have h4 : -2 < ρ := by nlinarith
    have h5 : ρ < 2 := by nlinarith
    interval_cases ρ <;> omega
  · right
    have hb' : b ≤ -2 ∨ b = -1 ∨ b = 1 ∨ 2 ≤ b := by omega
    have hb4 : b ^ 2 = 1 ∨ 4 ≤ b ^ 2 := by
      rcases hb' with h | rfl | rfl | h
      · right; nlinarith
      · left; norm_num
      · left; norm_num
      · right; nlinarith
    constructor
    · omega
    · rcases hb4 with h | h
      · nlinarith
      · nlinarith

/-- A complex number of norm one other than `1` has `‖1 + ξ‖ < 2`. -/
private theorem norm_one_add_lt_two {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hξ1 : ξ ≠ 1) : ‖1 + ξ‖ < 2 := by
  by_contra hcon
  replace hcon := not_lt.mp hcon
  have h2 : ξ.re * ξ.re + ξ.im * ξ.im = 1 := by
    have := Complex.sq_norm ξ
    rw [hξ, Complex.normSq_apply] at this
    linarith
  have h1 : ‖1 + ξ‖ ^ 2 = 2 + 2 * ξ.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  have h3 : 1 ≤ ξ.re := by nlinarith
  have h5 : ξ.re = 1 := by nlinarith [mul_self_nonneg ξ.im]
  have h6 : ξ.im = 0 := by
    have : ξ.im * ξ.im = 0 := by nlinarith
    exact mul_self_eq_zero.mp this
  exact hξ1 (Complex.ext (by simp [h5]) (by simp [h6]))

/-- The inequality of a twist other than one. -/
private theorem abs_sub_lt_two {e q : ℝ} (hq : 0 ≤ q) {W g ξ : ℂ} (hW : ‖W‖ = 1) (hg : ‖g‖ = 1)
    (hξ : ‖ξ‖ = 1) (hξ1 : ξ ≠ 1)
    (hkey : ((1 - e : ℝ) : ℂ) - W * (q : ℂ) * ((1 + e : ℝ) : ℂ) = g * ξ * (1 + ξ)) :
    |abs (1 - e) - q * abs (1 + e)| < 2 := by
  have h1 : ‖g * ξ * (1 + ξ)‖ < 2 := by
    rw [norm_mul, norm_mul, hg, hξ, one_mul, one_mul]
    exact norm_one_add_lt_two hξ hξ1
  rw [← hkey] at h1
  have h2 := abs_norm_sub_norm_le ((1 - e : ℝ) : ℂ) (W * (q : ℂ) * ((1 + e : ℝ) : ℂ))
  rw [norm_mul, norm_mul, hW, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq] at h2
  exact lt_of_le_of_lt h2 h1

/-- The inequality of a twist other than one fails for a number of absolute value at least
one. -/
private theorem false_of_abs_sub_lt_aux {e q : ℝ} (he : 1 ≤ |e|)
    (h1 : |abs (1 - e) - q * abs (1 + e)| < 2)
    (hq : q = 1 ∨ (0 ≤ q ∧ q ≤ 1 / 3 ∧ 9 * |e| ≤ (1 + e) ^ 2)) : False := by
  rcases le_abs'.mp he with he' | he'
  · -- `e ≤ -1`
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e),
      abs_of_nonpos (by linarith : 1 + e ≤ (0 : ℝ))] at h1
    have h2 := (abs_lt.mp h1).2
    rcases hq with rfl | ⟨hq0, hq1, -⟩
    · linarith
    · nlinarith
  · -- `1 ≤ e`
    rw [abs_of_nonpos (by linarith : 1 - e ≤ (0 : ℝ)),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + e)] at h1
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    rcases hq with rfl | ⟨hq0, hq1, hq2⟩
    · linarith
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ e)] at hq2
      have h5 : 5 ≤ e := by
        by_contra hcon
        replace hcon := not_le.mp hcon
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - 1) (by linarith : (0 : ℝ) ≤ 5 - e)]
      nlinarith

/-- The inequalities of a twist other than one, for a number and its inverse, are
contradictory. -/
private theorem false_of_abs_sub_lt {e q : ℝ} (he : e ≠ 0)
    (h1 : |abs (1 - e) - q * abs (1 + e)| < 2) (h2 : |abs (1 - e⁻¹) - q * abs (1 + e⁻¹)| < 2)
    (hq : q = 1 ∨ (0 ≤ q ∧ q ≤ 1 / 3 ∧ 9 * |e| ≤ (1 + e) ^ 2)) : False := by
  by_cases hle : 1 ≤ |e|
  · exact false_of_abs_sub_lt_aux hle h1 hq
  · replace hle := not_le.mp hle
    have hpos : 0 < |e| := abs_pos.mpr he
    have hinv : 1 ≤ |e⁻¹| := by
      rw [abs_inv]
      exact (one_le_inv₀ hpos).mpr hle.le
    refine false_of_abs_sub_lt_aux hinv h2 ?_
    rcases hq with rfl | ⟨hq0, hq1, hq2⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hq0, hq1, ?_⟩
      have h3 : (1 + e⁻¹) ^ 2 = (1 + e) ^ 2 * (|e|⁻¹) ^ 2 := by
        rw [inv_pow, sq_abs]
        field_simp
        ring
      have h4 : 9 * |e⁻¹| = 9 * |e| * (|e|⁻¹) ^ 2 := by
        rw [abs_inv]
        field_simp
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)

/-- The two labels exchanged by the permutation do not have the same dimension up to the
sign: the numbers of the double transposition with `(1 - e) ^ 2 = c ^ 2 * d₄ ^ 2` do not
exist. -/
private theorem false_of_sq_eq {e d₄ : ℂ} (he : e ≠ 0) {c ω n : ℤ}
    (hK : 4 ≤ c * (c + ω))
    (hR : ((c + ω : ℤ) : ℂ) * (1 + e) = (2 - ((c * (c + ω) : ℤ) : ℂ)) * d₄)
    (hn : d₄ ^ 2 = n * e) (hv : (1 - e) ^ 2 = (c : ℂ) ^ 2 * d₄ ^ 2) : False := by
  have h1 : (((c + ω) ^ 2 : ℤ) : ℂ) = (((1 - c * (c + ω)) * n : ℤ) : ℂ) := by
    have h2 : (((c + ω) ^ 2 : ℤ) : ℂ) * (4 * e) = (((1 - c * (c + ω)) * n : ℤ) : ℂ) * (4 * e) := by
      push_cast at hR ⊢
      linear_combination ((c + ω : ℂ) * (1 + e) + (2 - c * (c + ω)) * d₄) * hR
        + ((2 - (c : ℂ) * (c + ω)) ^ 2 - ((c : ℂ) * (c + ω)) ^ 2) * hn - (c + ω : ℂ) ^ 2 * hv
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) he) h2
  have h3 : (c + ω) ^ 2 = (1 - c * (c + ω)) * n := by exact_mod_cast h1
  have hcop : IsCoprime (1 - c * (c + ω)) (c + ω) := ⟨1, c, by ring⟩
  have hdvd : (1 - c * (c + ω)) ∣ (c + ω) * (c + ω) := ⟨n, by rw [← h3]; ring⟩
  have hdvd1 : (1 - c * (c + ω)) ∣ 1 * (c + ω) := by
    rw [one_mul]
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hunit : IsUnit (1 - c * (c + ω)) := isUnit_of_dvd_one (hcop.dvd_of_dvd_mul_right hdvd1)
  rcases Int.isUnit_iff.mp hunit with h4 | h4 <;> omega

/-- A root of unity has norm one, and so has its image under a field automorphism. -/
private theorem norm_map_eq_one (σ : ℂ ≃+* ℂ) {t : ℂ} (ht : ∃ m : ℕ, 0 < m ∧ t ^ m = 1) :
    ‖σ t‖ = 1 := by
  obtain ⟨m, hm, ht⟩ := ht
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, ht, map_one]) hm.ne'

/-- The first twist is one: otherwise the relations `(one, one)`, `(x, x)`, `(one, z)` and
`(x, z)` of the modular group give an inequality for `e` and for its inverse that the integers
of the double transposition do not allow. -/
private theorem false_of_twist_ne_one {e : ℝ} (he : e ≠ 0) {d₄ : ℂ} (hd₄ : d₄ ≠ 0) {c ω n : ℤ}
    (hl : c + ω ≠ 0) (hK4 : 4 ≤ c * (c + ω))
    (hK : c * (c + ω) = 4 ∨ (8 ≤ c * (c + ω) ∧ 9 * (c + ω) ^ 2 ≤ (c * (c + ω) - 2) ^ 2))
    (hR : ((c + ω : ℤ) : ℂ) * (1 + e) = (2 - ((c * (c + ω) : ℤ) : ℂ)) * d₄)
    (hn : d₄ ^ 2 = n * e)
    {g ξ ζ : ℂ} (hg : ∃ m : ℕ, 0 < m ∧ g ^ m = 1) (hξ : ∃ m : ℕ, 0 < m ∧ ξ ^ m = 1)
    (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) (hξ1 : ξ ≠ 1)
    (hT : (1 - (e : ℂ)) * ((c + ω : ℤ) : ℂ)
      = g * ξ * (1 + ξ) * ((c + ω : ℤ) : ℂ) - 2 * g * ξ * ζ * d₄)
    {σ : ℂ ≃+* ℂ} (hσ : σ e = (e : ℂ)⁻¹) : False := by
  set K : ℤ := c * (c + ω) with hKdef
  have hlC : ((c + ω : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
  have hK2 : ((K : ℤ) : ℂ) - 2 ≠ 0 := by
    have : ((K - 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa using this
  -- the rational number `q`
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = 2 / ((K : ℚ) - 2) := ⟨_, rfl⟩
  have hqC : (q : ℂ) = 2 / ((K : ℂ) - 2) := by rw [hq]; push_cast; rfl
  have hkey : ((1 - e : ℝ) : ℂ) - g * ξ * ζ * ((q : ℝ) : ℂ) * ((1 + e : ℝ) : ℂ)
      = g * ξ * (1 + ξ) := by
    have h1 : (((q : ℝ)) : ℂ) = (q : ℂ) := by push_cast; rfl
    rw [h1, hqC]
    refine mul_left_cancel₀ hlC ?_
    push_cast
    field_simp
    push_cast at hT hR
    linear_combination ((K : ℂ) - 2) * hT - 2 * g * ξ * ζ * hR
  have hσq : σ ((q : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    have h1 : (((q : ℝ)) : ℂ) = (q : ℂ) := by push_cast; rfl
    rw [h1, map_ratCast]
  have hkey' : ((1 - e⁻¹ : ℝ) : ℂ) - σ g * σ ξ * σ ζ * ((q : ℝ) : ℂ) * ((1 + e⁻¹ : ℝ) : ℂ)
      = σ g * σ ξ * (1 + σ ξ) := by
    have := congrArg σ hkey
    simp only [map_sub, map_mul, map_add, map_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, hσ, hσq] at this
    push_cast
    exact this
  have hq0 : (0 : ℝ) ≤ q := by
    rw [hq]
    push_cast
    have : (2 : ℝ) ≤ (K : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
      linarith
    positivity
  have ng : ‖g‖ = 1 := by simpa using norm_map_eq_one (RingEquiv.refl ℂ) hg
  have nξ : ‖ξ‖ = 1 := by simpa using norm_map_eq_one (RingEquiv.refl ℂ) hξ
  have nζ : ‖ζ‖ = 1 := by simpa using norm_map_eq_one (RingEquiv.refl ℂ) hζ
  have nW : ‖g * ξ * ζ‖ = 1 := by rw [norm_mul, norm_mul, ng, nξ, nζ]; norm_num
  have nW' : ‖σ g * σ ξ * σ ζ‖ = 1 := by
    rw [norm_mul, norm_mul, norm_map_eq_one σ hg, norm_map_eq_one σ hξ, norm_map_eq_one σ hζ]
    norm_num
  have I1 := abs_sub_lt_two hq0 nW ng nξ hξ1 hkey
  have I2 := abs_sub_lt_two hq0 nW' (norm_map_eq_one σ hg) (norm_map_eq_one σ hξ)
    (fun h1 => hξ1 (σ.injective (h1.trans (map_one σ).symm))) hkey'
  refine false_of_abs_sub_lt he I1 I2 ?_
  rcases hK with h4 | ⟨h8, h9⟩
  · left
    rw [hq, h4]
    norm_num
  · right
    refine ⟨hq0, ?_, ?_⟩
    · rw [hq]
      push_cast
      have : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h8
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · -- `(c + ω) ^ 2 * (1 + e) ^ 2 = (K - 2) ^ 2 * n * e`
      have h1 : (((c + ω : ℤ) : ℝ)) ^ 2 * (1 + e) ^ 2 = ((K : ℝ) - 2) ^ 2 * (n * e) := by
        have h2 : ((((c + ω : ℤ) : ℝ) ^ 2 * (1 + e) ^ 2 : ℝ) : ℂ)
            = ((((K : ℝ) - 2) ^ 2 * (n * e) : ℝ) : ℂ) := by
          push_cast
          push_cast at hR
          linear_combination ((c + ω : ℂ) * (1 + e) + (2 - (K : ℂ)) * d₄) * hR
            + (2 - (K : ℂ)) ^ 2 * hn
        exact_mod_cast h2
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hn
        exact hd₄ hn
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        exact_mod_cast this
      have h9' : 9 * ((c + ω : ℤ) : ℝ) ^ 2 ≤ ((K : ℝ) - 2) ^ 2 := by exact_mod_cast h9
      have hl2 : (0 : ℝ) < ((c + ω : ℤ) : ℝ) ^ 2 := by
        have : ((c + ω : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
        positivity
      have h3 : ((c + ω : ℤ) : ℝ) ^ 2 * (1 + e) ^ 2 = ((K : ℝ) - 2) ^ 2 * (|(n : ℝ)| * |e|) := by
        have h4 : 0 ≤ ((K : ℝ) - 2) ^ 2 * (n * e) := by rw [← h1]; positivity
        rw [h1, ← abs_mul, abs_of_nonneg]
        by_contra hneg
        replace hneg := not_le.mp hneg
        have h5 : 0 < ((K : ℝ) - 2) ^ 2 := by
          have : (2 : ℝ) ≤ (K : ℝ) - 2 := by
            have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
            linarith
          positivity
        nlinarith
      have h6 : 9 * ((c + ω : ℤ) : ℝ) ^ 2 * |e| ≤ ((c + ω : ℤ) : ℝ) ^ 2 * (1 + e) ^ 2 := by
        rw [h3]
        have habs : 0 ≤ |e| := abs_nonneg e
        nlinarith [mul_le_mul_of_nonneg_right hn1' habs, mul_nonneg (sq_nonneg ((K : ℝ) - 2)) habs]
      nlinarith

/-- The first twist is not one: otherwise the relations `(one, a)`, `(x, a)`, `(one, z)`,
`(a, z)` and `(z, z)` of the modular group force the twists `-1` at `a` and `±1` at `z`, and
then `(b * v) ^ 2 = 3 * v ^ 2` for a rational number `b`. -/
private theorem false_of_twist_eq_one {v C : ℝ} {d₄ p y z : ℂ} {b : ℚ} {c ω ρ : ℤ}
    (hd₄ : d₄ ≠ 0) (hp : p ≠ 0) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hC : (C : ℂ) = c * d₄)
    (h3 : (v : ℂ) * (1 - y) = p * y⁻¹)
    (h45 : (C : ℂ) * (y - 1) = p * z⁻¹ * y⁻¹ * (y - 1))
    (h6 : d₄ * (2 + 2 * (ρ : ℂ) ^ 2 * y + (ω : ℂ) ^ 2 * z) = p * ω * z⁻¹ ^ 2)
    (hD : C ^ 2 = v ^ 2 + (b * v) ^ 2) : False := by
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hy1 : y ≠ 1 := by
    rintro rfl
    rw [sub_self, mul_zero, inv_one, mul_one] at h3
    exact hp h3.symm
  have hv : v ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, zero_mul] at h3
    exact mul_ne_zero hp (inv_ne_zero hy0) h3.symm
  have hy1' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  -- `p = C * y * z`
  have hpC : p = C * y * z := by
    have h1 := mul_right_cancel₀ hy1' h45
    rw [h1]
    field_simp
  -- `C * z = v * (1 - y)`
  have hCz : (C : ℂ) * z = v * (1 - y) := by
    rw [h3, hpC]
    field_simp
  have hC0 : (C : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hCz
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) (sub_ne_zero.mpr (Ne.symm hy1)) hCz.symm
  -- the conjugate relation
  have hCz' : (C : ℂ) * z⁻¹ = v * (1 - y⁻¹) := by
    have := congrArg conj hCz
    rw [map_mul, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.inv_eq_conj hy, ← Complex.inv_eq_conj hz] at this
    exact this
  -- `z ^ 2 = -y`
  have hzy : z ^ 2 = -y := by
    have h1 : (C : ℂ) * v * ((y - 1) * (z ^ 2 + y)) = 0 := by
      have h2 : (C : ℂ) * z * (v * (1 - y⁻¹)) = v * (1 - y) * (C * z⁻¹) := by rw [hCz, hCz']
      field_simp at h2
      linear_combination (C : ℂ) * h2
    have h3 := (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero hC0 (Complex.ofReal_ne_zero.mpr hv))
    have h4 := (mul_eq_zero.mp h3).resolve_left hy1'
    linear_combination h4
  -- the quadratic equation of `z`
  have hquad : 2 * (ρ : ℂ) ^ 2 * z - ω * (ω + c) - 2 * z⁻¹ = 0 := by
    have hzz : z⁻¹ ^ 2 * z ^ 2 = 1 := by field_simp
    have h1 : d₄ * z * ((2 + 2 * (ρ : ℂ) ^ 2 * y + (ω : ℂ) ^ 2 * z) * z - c * ω * y) = 0 := by
      linear_combination z ^ 2 * h6 + p * ω * hzz + (ω : ℂ) * hpC + (ω : ℂ) * y * z * hC
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hd₄ hz0)
    have hy' : y = -z ^ 2 := by rw [hzy, neg_neg]
    rw [hy'] at h2
    have h4 : z * (2 * (ρ : ℂ) ^ 2 * z ^ 2 - ω * (ω + c) * z - 2) = 0 := by
      linear_combination -h2
    have h5 := (mul_eq_zero.mp h4).resolve_left hz0
    field_simp
    linear_combination h5
  -- `z` is real
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im hquad
    rw [Complex.inv_eq_conj hz] at h1
    have h2 : (2 * (ρ : ℂ) ^ 2 * z - ω * (ω + c) - 2 * conj z).im
        = (2 * (ρ : ℝ) ^ 2 + 2) * z.im := by
      have e1 : (2 * (ρ : ℂ) ^ 2 * z) = ((2 * (ρ : ℝ) ^ 2 : ℝ) : ℂ) * z := by push_cast; ring
      have e2 : ((ω : ℂ) * (ω + c)) = (((ω : ℝ) * (ω + c) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re]
      ring
    rw [h2, Complex.zero_im] at h1
    have h3 : (0 : ℝ) < 2 * (ρ : ℝ) ^ 2 + 2 := by positivity
    exact (mul_eq_zero.mp h1).resolve_left h3.ne'
  have hzsq : z ^ 2 = 1 := by
    have h1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    rw [him] at h2
    rw [h1, ← Complex.ofReal_pow]
    have : z.re ^ 2 = 1 := by nlinarith
    rw [this, Complex.ofReal_one]
  have hy2 : y = -1 := by rw [hzsq] at hzy; linear_combination hzy
  -- `C ^ 2 = 4 * v ^ 2`
  have hC2 : C ^ 2 = 4 * v ^ 2 := by
    have h1 : ((C ^ 2 : ℝ) : ℂ) = ((4 * v ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [hy2] at hCz
      linear_combination ((C : ℂ) * z + v * (1 - -1)) * hCz - (C : ℂ) ^ 2 * hzsq
    exact_mod_cast h1
  -- `b ^ 2 = 3`
  have hb : (b : ℝ) ^ 2 = 3 := by
    have h1 : v ^ 2 * ((b : ℝ) ^ 2 - 3) = 0 := by linear_combination hC2 - hD
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hv)
    linarith
  have hirr : Irrational (Real.sqrt (3 : ℕ)) := Nat.Prime.irrational_sqrt Nat.prime_three
  refine hirr ⟨|b|, ?_⟩
  have h1 : Real.sqrt (3 : ℕ) = |(b : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, hb]
    norm_num
  rw [h1]
  push_cast
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The relation `s t s = t⁻¹ s t⁻¹ C` of the modular group without denominators. -/
private theorem theta_mul_theta_mul_sum (h : IsCongruenceData N dual one S d θ D γ) (u y : I) :
    θ u * θ y * ∑ v, S u v * θ v * S v y = γ ^ 3 * D * S u (dual y) := by
  have key := h.sum_s_mul_t_mul_s u y
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  have hu := h.pre.hθ0 u
  have hy := h.pre.hθ0 y
  have h1 : ∑ v, S u v / D * (θ v / γ) * (S v y / D)
      = (∑ v, S u v * θ v * S v y) / (D ^ 2 * γ) := by
    rw [sum_div]
    exact sum_congr rfl fun v _ => by field_simp
  rw [h1] at key
  field_simp at key
  linear_combination key

/-- A rational number whose square is an integer is an integer. -/
private theorem exists_int_of_sq_eq {q : ℚ} {m : ℤ} (hq : q ^ 2 = m) : ∃ c : ℤ, q = c := by
  have h1 : (q ^ 2).den = 1 := by rw [hq]; exact Rat.den_intCast m
  rw [Rat.den_pow] at h1
  have h2 : q.den = 1 := (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one h2).symm⟩

/-- Modular data with Galois symmetry on five self-dual labels `one, x, a, b, z` do not have
the `S`-matrix of a Galois permutation `(one x)(a b)`: rows `(1, d x, d a, d b, d z)`,
`(d x, 1, k d b, k d a, l d z)`, `(d a, k d b, p, q, ρ d z)`, `(d b, k d a, q, p, k l ρ d z)`,
`(d z, l d z, ρ d z, k l ρ d z, ω d z)` with signs `k`, `l` and integers `ρ`, `ω`, together
with the rationality of `(d a + k l d b) / d z`, `(p + k l q) / d z` and
`(d a - k l d b) / (1 - l d x)`, the integrality of `d z ^ 2 / (l d x)` and a field automorphism
that inverts `d x`. -/
theorem false_of_double_transposition_normal_form (h : IsCongruenceData N dual one S d θ D γ)
    {x a b z : I} (hx : x ≠ one) (ha1 : a ≠ one) (hax : a ≠ x) (hb1 : b ≠ one) (hbx : b ≠ x)
    (hab : a ≠ b) (hz1 : z ≠ one) (hzx : z ≠ x) (hza : z ≠ a) (hzb : z ≠ b)
    (hmem : ∀ y, y = one ∨ y = x ∨ y = a ∨ y = b ∨ y = z) (hsd : ∀ y, dual y = y)
    {k l : ℂ} (hk : k = 1 ∨ k = -1) (hl : l = 1 ∨ l = -1)
    (hxx : S x x = 1) (hxa : S x a = k * d b) (hxb : S x b = k * d a) (hxz : S x z = l * d z)
    (hbb : S b b = S a a) (hbz : S b z = k * l * S a z)
    {ρ ω : ℤ} (hρ : S a z = ρ * d z) (hω : S z z = ω * d z)
    (hA : ∃ q : ℚ, d a + k * l * d b = q * d z)
    (hP : ∃ q : ℚ, S a a + k * l * S a b = q * d z)
    (hn : ∃ n : ℤ, d z ^ 2 = n * (l * d x))
    (hB : ∃ q : ℚ, (d a - k * l * d b) / (1 - l * d x) = q)
    {σ : ℂ ≃+* ℂ} (hσ : σ (d x) = (d x)⁻¹) : False := by
  have hp := h.pre
  have hD := h.D_ne_zero
  have hγ := h.gamma_ne_zero
  obtain ⟨qA, hA⟩ := hA
  obtain ⟨qP, hP⟩ := hP
  obtain ⟨n, hn⟩ := hn
  obtain ⟨qB, hB⟩ := hB
  have hk2 : k ^ 2 = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hl2 : l ^ 2 = 1 := by rcases hl with rfl | rfl <;> norm_num
  have hdx := hp.hd x
  have hdz := hp.hd z
  -- sums over the five labels
  have hsum : ∀ f : I → ℂ, ∑ y, f y = f one + f x + f a + f b + f z := by
    intro f
    have huniv : (univ : Finset I) = {one, x, a, b, z} := by
      ext y
      simpa using hmem y
    rw [huniv, sum_insert (by simp [hx.symm, ha1.symm, hb1.symm, hz1.symm]),
      sum_insert (by simp [hax.symm, hbx.symm, hzx.symm]),
      sum_insert (by simp [hab, hza.symm]), sum_insert (by simp [hzb.symm]), sum_singleton]
    ring
  -- the entries of the `S`-matrix
  have hS1 : ∀ y, S one y = d y := fun y => by rw [hp.hsymm, hp.hone]
  have eax : S a x = k * d b := by rw [hp.hsymm, hxa]
  have ebx : S b x = k * d a := by rw [hp.hsymm, hxb]
  have ezx : S z x = l * d z := by rw [hp.hsymm, hxz]
  have eba : S b a = S a b := hp.hsymm b a
  have eza : S z a = ρ * d z := by rw [hp.hsymm, hρ]
  have ebz : S b z = k * l * (ρ * d z) := by rw [hbz, hρ]
  have ezb : S z b = k * l * (ρ * d z) := by rw [hp.hsymm, ebz]
  -- orthogonality and the relations of the modular group, entry by entry
  have o1z := h.sum_S_mul_S one z
  rw [hsum, hsd, if_neg hz1.symm] at o1z
  have oaz := h.sum_S_mul_S a z
  rw [hsum, hsd, if_neg hza.symm] at oaz
  have ozz := h.sum_S_mul_S z z
  rw [hsum, hsd, if_pos rfl] at ozz
  have oaa := h.sum_S_mul_S a a
  rw [hsum, hsd, if_pos rfl] at oaa
  have oab := h.sum_S_mul_S a b
  rw [hsum, hsd, if_neg hab] at oab
  have o11 := h.sum_S_mul_S one one
  rw [hsum, hsd, if_pos rfl] at o11
  have o1x := h.sum_S_mul_S one x
  rw [hsum, hsd, if_neg hx.symm] at o1x
  have o1a := h.sum_S_mul_S one a
  rw [hsum, hsd, if_neg ha1.symm] at o1a
  have o1b := h.sum_S_mul_S one b
  rw [hsum, hsd, if_neg hb1.symm] at o1b
  have t11 := h.theta_mul_theta_mul_sum one one
  rw [hsum, hsd] at t11
  have txx := h.theta_mul_theta_mul_sum x x
  rw [hsum, hsd] at txx
  have t1z := h.theta_mul_theta_mul_sum one z
  rw [hsum, hsd] at t1z
  have txz := h.theta_mul_theta_mul_sum x z
  rw [hsum, hsd] at txz
  have t1a := h.theta_mul_theta_mul_sum one a
  rw [hsum, hsd] at t1a
  have txa := h.theta_mul_theta_mul_sum x a
  rw [hsum, hsd] at txa
  have taz := h.theta_mul_theta_mul_sum a z
  rw [hsum, hsd] at taz
  have tzz := h.theta_mul_theta_mul_sum z z
  rw [hsum, hsd] at tzz
  simp only [hS1, hp.hone, hp.hd1, hp.hθ1, hxx, hxa, hxb, hxz, eax, ebx, ezx, eba, hbb, hρ, eza,
    ebz, ezb, hω] at o1z oaz ozz oaa oab o11 o1x o1a o1b t11 txx t1z txz t1a txa taz tzz
  -- the relations between the rows
  have I1 : 1 + l * d x + ρ * (d a + k * l * d b) + ω * d z = 0 := by
    refine mul_left_cancel₀ hdz ?_
    linear_combination o1z
  have I2 : d a + k * l * d b + ρ * (S a a + k * l * S a b) + ρ * ω * d z = 0 := by
    refine mul_left_cancel₀ hdz ?_
    linear_combination oaz
  have I4 : D ^ 2 = (2 + 2 * (ρ : ℂ) ^ 2 + (ω : ℂ) ^ 2) * d z ^ 2 := by
    linear_combination (-1) * ozz + (d z ^ 2 * l ^ 2 * (ρ : ℂ) ^ 2) * hk2
      + (d z ^ 2 + d z ^ 2 * (ρ : ℂ) ^ 2) * hl2
  have I5 : (d a + k * l * d b) ^ 2 + (S a a + k * l * S a b) ^ 2 + 2 * (ρ : ℂ) ^ 2 * d z ^ 2
      = D ^ 2 := by
    linear_combination oaa + k * l * oab
      + (-d a * d b * k * l - d b ^ 2 + d b ^ 2 * l ^ 2 - d z ^ 2 * l ^ 2 * (ρ : ℂ) ^ 2
        + l ^ 2 * S a b ^ 2) * hk2
      + (d b ^ 2 - d z ^ 2 * (ρ : ℂ) ^ 2 + S a b ^ 2) * hl2
  have I3a : (d a - k * l * d b) * (1 - l * d x + (S a a - k * l * S a b)) = 0 := by
    linear_combination o1a + (-k * l) * o1b
      + (d a * d x * l + d b * l ^ 2 * S a b + d z ^ 2 * l ^ 2 * (ρ : ℂ)) * hk2
      + (d b * d x * k + d b * S a b + d z ^ 2 * (ρ : ℂ)) * hl2
  have I3b : (1 - l * d x) ^ 2 + (d a - k * l * d b) ^ 2 = D ^ 2 := by
    linear_combination o11 + (-l) * o1x + (d b ^ 2 * l ^ 2) * hk2
      + (d b ^ 2 + d x ^ 2 + d z ^ 2) * hl2
  -- the integer `c`
  have hDsq : (ρ * (d a + k * l * d b) - (S a a + k * l * S a b)) ^ 2 = D ^ 2 := by
    linear_combination (ρ : ℂ) ^ 2 * I4 + (1 + (ρ : ℂ) ^ 2) * I5
      - ((d a + k * l * d b) + ρ * (S a a + k * l * S a b) - ρ * ω * d z) * I2
  have hq2 : (ρ * qA - qP) ^ 2 = ((2 + 2 * ρ ^ 2 + ω ^ 2 : ℤ) : ℚ) := by
    have h1 : (((ρ * qA - qP) ^ 2 : ℚ) : ℂ) = (((2 + 2 * ρ ^ 2 + ω ^ 2 : ℤ) : ℚ) : ℂ) := by
      refine mul_right_cancel₀ (pow_ne_zero 2 hdz) ?_
      push_cast
      rw [hA, hP] at hDsq
      linear_combination hDsq + I4
    exact_mod_cast h1
  obtain ⟨c, hc⟩ := exists_int_of_sq_eq hq2
  have hc2 : c ^ 2 = 2 + 2 * ρ ^ 2 + ω ^ 2 := by
    rw [hc] at hq2
    exact_mod_cast hq2
  have hcd : ρ * (d a + k * l * d b) - (S a a + k * l * S a b) = c * d z := by
    have h1 : (((ρ * qA - qP : ℚ)) : ℂ) = (c : ℂ) := by rw [hc]; push_cast; rfl
    push_cast at h1
    rw [hA, hP]
    linear_combination d z * h1
  obtain ⟨hlam, hK4, hρ0, hK⟩ := arith hc2
  have hρC : (ρ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hρ0
  have hc2C : (c : ℂ) ^ 2 = 2 + 2 * (ρ : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by exact_mod_cast hc2
  have hstar : (1 + (ρ : ℂ) ^ 2) * (d a + k * l * d b) = ρ * (c - ω) * d z := by
    linear_combination I2 + (ρ : ℂ) * hcd
  have hlamA : ((c : ℂ) + ω) * (d a + k * l * d b) = 2 * ρ * d z := by
    have h1 : (1 + (ρ : ℂ) ^ 2) ≠ 0 := by
      have h2 : (0 : ℝ) < 1 + (ρ : ℝ) ^ 2 := by positivity
      have h3 : ((1 + (ρ : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2.ne'
      push_cast at h3
      exact h3
    refine mul_left_cancel₀ h1 ?_
    linear_combination ((c : ℂ) + ω) * hstar + (ρ : ℂ) * d z * hc2C
  have hR : ((c : ℂ) + ω) * (1 + l * d x) = (2 - c * (c + ω)) * d z := by
    linear_combination ((c : ℂ) + ω) * I1 - (ρ : ℂ) * hlamA + d z * hc2C
  have hru : ρ * (1 + l * d x) - (d a + k * l * d b) + ρ * c * d z = 0 := by
    linear_combination (ρ : ℂ) * I1 - hstar
  have hDc : D ^ 2 = (c : ℂ) ^ 2 * d z ^ 2 := by
    linear_combination I4 - d z ^ 2 * hc2C
  -- real numbers
  obtain ⟨er, her⟩ : ∃ r : ℝ, l * d x = r := Complex.conj_eq_iff_real.mp (by
    rw [map_mul, h.conj_dim]
    rcases hl with rfl | rfl <;> simp)
  obtain ⟨zr, hzr⟩ : ∃ r : ℝ, d z = r := Complex.conj_eq_iff_real.mp (h.conj_dim z)
  have her0 : er ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero] at her
    rcases mul_eq_zero.mp her with h1 | h1
    · rcases hl with rfl | rfl <;> simp at h1
    · exact hdx h1
  -- the two labels exchanged by the permutation
  have hB0 : d a - k * l * d b ≠ 0 := by
    intro hB0
    refine false_of_sq_eq (e := l * d x) (d₄ := d z) (c := c) (ω := ω) (n := n) ?_ hK4 ?_ hn ?_
    · rw [her]
      exact Complex.ofReal_ne_zero.mpr her0
    · push_cast
      linear_combination hR
    · rw [hB0] at I3b
      linear_combination I3b + hDc
  have hQ : 1 - l * d x + (S a a - k * l * S a b) = 0 := (mul_eq_zero.mp I3a).resolve_left hB0
  -- the relations of the modular group
  have T2 : θ x * θ z * ((1 - l * d x) * (1 - θ x) + ρ * (d a - k * l * d b) * (θ a - θ b))
      = γ ^ 3 * D * (θ x - 1) := by
    refine mul_left_cancel₀ hdz ?_
    linear_combination θ x * t1z + (-l) * txz
      + (θ x * θ b * θ z * d a * d z * l ^ 2 * (ρ : ℂ)) * hk2
      + (-D * γ ^ 3 * d z + θ x * θ b * θ z * d a * d z * (ρ : ℂ)
        + θ x * θ z ^ 2 * d z ^ 2 * (ω : ℂ) + θ x ^ 2 * θ z * d z) * hl2
  by_cases hX : θ x = 1
  · -- the twist of `x` is one
    have hY : θ b = θ a := by
      rw [hX] at T2
      have h1 : θ z * ρ * (d a - k * l * d b) * (θ a - θ b) = 0 := by linear_combination T2
      have h2 := (mul_eq_zero.mp h1).resolve_left
        (mul_ne_zero (mul_ne_zero (hp.hθ0 z) hρC) hB0)
      exact (sub_eq_zero.mp h2).symm
    rw [hX, hY] at t1a txa t1z taz tzz
    have T3 : θ a * ((d a - k * l * d b) * (1 - l * d x)
        + θ a * (d a - k * l * d b) * (S a a - k * l * S a b))
        = γ ^ 3 * D * (d a - k * l * d b) := by
      linear_combination t1a + (-l) * txa + (θ a ^ 2 * d b * l ^ 2 * S a b) * hk2
        + (θ a * θ z * d z ^ 2 * (ρ : ℂ) + θ a * d b * d x * k + θ a ^ 2 * d b * S a b) * hl2
    have T4 : θ z * (1 + l * d x + ρ * θ a * (d a + k * l * d b) + ω * θ z * d z)
        = γ ^ 3 * D := by
      refine mul_left_cancel₀ hdz ?_
      linear_combination t1z
    have T5 : θ a * θ z * ((d a + k * l * d b) + ρ * θ a * (S a a + k * l * S a b)
        + ρ * ω * θ z * d z) = γ ^ 3 * D * ρ := by
      refine mul_left_cancel₀ hdz ?_
      linear_combination taz
    have T6 : θ z ^ 2 * d z * (2 + 2 * (ρ : ℂ) ^ 2 * θ a + (ω : ℂ) ^ 2 * θ z)
        = γ ^ 3 * D * ω := by
      refine mul_left_cancel₀ hdz ?_
      linear_combination tzz + (-θ a * θ z ^ 2 * d z ^ 2 * l ^ 2 * (ρ : ℂ) ^ 2) * hk2
        + (-θ a * θ z ^ 2 * d z ^ 2 * (ρ : ℂ) ^ 2 - θ z ^ 2 * d z ^ 2) * hl2
    have G3 : θ a * (1 - l * d x) * (1 - θ a) = γ ^ 3 * D := by
      refine mul_left_cancel₀ hB0 ?_
      linear_combination T3 - θ a ^ 2 * (d a - k * l * d b) * hQ
    have E1 : θ z * (ρ * (d a + k * l * d b) * (θ a - 1) + ω * d z * (θ z - 1))
        = γ ^ 3 * D := by
      linear_combination T4 - θ z * I1
    have E2 : θ a * θ z * (ρ * (S a a + k * l * S a b) * (θ a - 1) + ρ * ω * d z * (θ z - 1))
        = γ ^ 3 * D * ρ := by
      linear_combination T5 - θ a * θ z * I2
    have G45 : θ a * θ z * c * d z * (θ a - 1) = γ ^ 3 * D * (θ a - 1) := by
      refine mul_left_cancel₀ hρC ?_
      linear_combination (ρ : ℂ) * θ a * E1 - E2 - (ρ : ℂ) * θ a * θ z * (θ a - 1) * hcd
    have hv0 : 1 - l * d x ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at G3
      exact mul_ne_zero (pow_ne_zero 3 hγ) hD G3.symm
    have hB' : d a - k * l * d b = qB * (1 - l * d x) := by
      rw [← hB, div_mul_cancel₀ _ hv0]
    have hya := hp.hθ0 a
    have hza' := hp.hθ0 z
    refine false_of_twist_eq_one (v := 1 - er) (C := c * zr) (d₄ := d z) (p := γ ^ 3 * D)
      (y := θ a) (z := θ z) (b := qB) (c := c) (ω := ω) (ρ := ρ) hdz
      (mul_ne_zero (pow_ne_zero 3 hγ) hD) (h.norm_theta a) (h.norm_theta z) ?_ ?_ ?_ ?_ ?_
    · push_cast
      rw [hzr]
    · push_cast
      rw [← her]
      field_simp
      linear_combination G3
    · push_cast
      rw [← hzr]
      field_simp
      linear_combination G45
    · field_simp
      linear_combination T6
    · have h1 : (((c * zr) ^ 2 : ℝ) : ℂ)
          = (((1 - er) ^ 2 + (qB * (1 - er)) ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [← hzr, ← her]
        linear_combination -hDc - I3b + ((d a - k * l * d b) + qB * (1 - l * d x)) * hB'
      exact_mod_cast h1
  · -- the twist of `x` is not one
    have T1 : θ x ^ 2 * ((1 - (l * d x) ^ 2) * (1 - θ x)
        + (d a + k * l * d b) * (d a - k * l * d b) * (θ a - θ b))
        = γ ^ 3 * D * (θ x ^ 2 - 1) := by
      linear_combination θ x ^ 2 * t11 + (-1) * txx
        + (θ x ^ 2 * θ a * d b ^ 2 - θ x ^ 2 * θ a * d b ^ 2 * l ^ 2 + θ x ^ 2 * θ b * d a ^ 2
          + θ x ^ 2 * θ b * d b ^ 2 * l ^ 2) * hk2
        + (-θ x ^ 2 * θ a * d b ^ 2 + θ x ^ 2 * θ b * d b ^ 2 + θ x ^ 2 * θ z * d z ^ 2
          - θ x ^ 2 * d x ^ 2 + θ x ^ 3 * d x ^ 2) * hl2
    have hX1 : θ x - 1 ≠ 0 := sub_ne_zero.mpr hX
    have F1 : θ x ^ 2 * θ z * (1 - l * d x) * ρ * c * d z
        = γ ^ 3 * D * (ρ * θ z * (θ x + 1) - (d a + k * l * d b) * θ x) := by
      refine mul_left_cancel₀ hX1 ?_
      linear_combination (ρ : ℂ) * θ z * T1 - (d a + k * l * d b) * θ x * T2
        - θ x ^ 2 * θ z * (1 - θ x) * (1 - l * d x) * hru
    have F2 : θ x ^ 2 * θ z * (1 - l * d x) * c * d z * (c + ω)
        = γ ^ 3 * D * (θ z * (c + ω) * (θ x + 1) - 2 * d z * θ x) := by
      refine mul_left_cancel₀ hρC ?_
      linear_combination ((c : ℂ) + ω) * F1 - γ ^ 3 * D * θ x * hlamA
    have hcC : (c : ℂ) ≠ 0 := by
      refine Int.cast_ne_zero.mpr ?_
      rintro rfl
      simp at hK4
    obtain ⟨g, hg⟩ : ∃ g : ℂ, g = γ ^ 3 * D / (c * d z) := ⟨_, rfl⟩
    have hg2 : g ^ 2 = γ ^ 6 := by
      rw [hg, div_pow, mul_pow, mul_pow, hDc]
      field_simp
    have hgroot : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
      obtain ⟨m, hm, hγm⟩ := h.gamma_pow_eq_one
      refine ⟨2 * m, by omega, ?_⟩
      rw [pow_mul, hg2, ← pow_mul, mul_comm, pow_mul, hγm, one_pow]
    have hξ : ∃ m : ℕ, 0 < m ∧ ((θ x)⁻¹) ^ m = 1 := by
      obtain ⟨m, hm, hθm⟩ := h.twist x
      exact ⟨m, hm, by rw [inv_pow, hθm, inv_one]⟩
    have hζ : ∃ m : ℕ, 0 < m ∧ ((θ z)⁻¹) ^ m = 1 := by
      obtain ⟨m, hm, hθm⟩ := h.twist z
      exact ⟨m, hm, by rw [inv_pow, hθm, inv_one]⟩
    have hξ1 : (θ x)⁻¹ ≠ 1 := fun h1 => hX (inv_eq_one.mp h1)
    have hσ' : σ (er : ℂ) = (er : ℂ)⁻¹ := by
      rw [← her, map_mul, hσ, mul_inv]
      rcases hl with rfl | rfl <;> simp
    have hxθ := hp.hθ0 x
    have hzθ := hp.hθ0 z
    refine false_of_twist_ne_one (e := er) her0 hdz hlam hK4 hK ?_ (by rw [← her]; exact hn)
      hgroot hξ hζ hξ1 ?_ hσ'
    · push_cast
      rw [← her]
      linear_combination hR
    · push_cast
      rw [← her, hg]
      field_simp
      linear_combination F2

end ModularData.IsCongruenceData
