/-
Finite sums of cosines and of squares of sines at equally spaced angles.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sums of cosines and sines at the multiples of `π / n`

The sum of `cos (2 π j c / n)` over `j < n` vanishes unless `n` divides `c`; hence the sum of
`sin (π j / n) ^ 2` over `j < n` is `n / 2` for `n ≥ 2`, and the sum of
`sin (π a j / n) * sin (π b j / n)` is `n / 2` for `a = b` and `0` otherwise, for `0 < a, b < n`.
These are the orthogonality relations behind the `S`-matrix of `sl₂` at level `n - 2`.  The
identity `sin (2 x) * sin ((n + 1) x) = sin x * (sin (n x) + sin ((n + 2) x))` is the fusion rule
of its characters.
-/

open Finset

namespace Verlinde

/-- The sum of `cos (2 π j c / n)` over `j < n` vanishes when `n` does not divide `c`. -/
theorem sum_cos_two_pi_mul_div (n : ℕ) (c : ℤ) (hc : ¬ (n : ℤ) ∣ c) :
    ∑ j ∈ range n, Real.cos (2 * Real.pi * j * c / n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * c / n) with hz
  have hzn : z ^ n = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨c, ?_⟩
    field_simp
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    apply hc
    refine ⟨m, ?_⟩
    have h2 : (c : ℂ) = n * m := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      field_simp at hm
      linear_combination hm
    exact_mod_cast h2
  have hsum : ∑ j ∈ range n, z ^ j = 0 := by
    have := mul_geom_sum z n
    rw [hzn, sub_self] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hz1
    · exact h
  have hre : ∀ j : ℕ, (z ^ j).re = Real.cos (2 * Real.pi * j * c / n) := by
    intro j
    rw [hz, ← Complex.exp_nat_mul]
    have : (j : ℂ) * (2 * Real.pi * Complex.I * c / n) =
        ((2 * Real.pi * j * c / n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have := congrArg Complex.re hsum
  rw [Complex.re_sum] at this
  simpa [hre] using this

/-- The sum of `sin (π j / n) ^ 2` over `j < n` is `n / 2`, for `n ≥ 2`. -/
theorem sum_sin_sq_pi_div (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ range n, Real.sin (Real.pi * j / n) ^ 2 = n / 2 := by
  have h1 : ∀ j : ℕ, Real.sin (Real.pi * j / n) ^ 2 =
      1 / 2 - Real.cos (2 * Real.pi * j * (1 : ℤ) / n) / 2 := by
    intro j
    rw [Real.sin_sq_eq_half_sub]
    congr 2
    push_cast
    ring_nf
  simp_rw [h1]
  rw [sum_sub_distrib, sum_const, card_range, ← sum_div, sum_cos_two_pi_mul_div n 1 (by
    intro h
    have := Int.le_of_dvd one_pos h
    omega)]
  simp
  ring

/-- The summand `θ * (θ⁻¹) ^ g` of a Verlinde number, for `θ = s ^ 2 / c`, is
`c ^ (g - 1) * s ^ (2 - 2 g)`. -/
theorem mul_inv_pow_eq_zpow (c s : ℝ) (hc : c ≠ 0) (hs : s ≠ 0) (g : ℕ) :
    s ^ 2 / c * ((s ^ 2 / c)⁻¹) ^ g = c ^ ((g : ℤ) - 1) * s ^ (2 - 2 * (g : ℤ)) := by
  rw [zpow_sub₀ hc, zpow_sub₀ hs, zpow_natCast, zpow_one, zpow_mul, zpow_ofNat, zpow_natCast,
    inv_pow, div_pow]
  field_simp

/-- `sin (π j / n)` is positive for `0 < j < n`. -/
theorem sin_pi_mul_div_pos (j n : ℕ) (h0 : 0 < j) (hj : j < n) :
    0 < Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (h0.trans hj)
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have h0' : (0 : ℝ) < j := by exact_mod_cast h0
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hj' Real.pi_pos

/-- Orthogonality of sines: for `0 < a, b < n` the sum of `sin (π a j / n) * sin (π b j / n)`
over `j < n` is `n / 2` if `a = b` and `0` otherwise. -/
theorem sum_sin_mul_sin_pi_div (n a b : ℕ) (ha : 0 < a) (ha' : a < n) (hb : 0 < b)
    (hb' : b < n) :
    ∑ j ∈ range n, Real.sin (Real.pi * a * j / n) * Real.sin (Real.pi * b * j / n) =
      if a = b then (n : ℝ) / 2 else 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast ha.trans ha'
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  set f : ℕ → ℝ := fun j =>
    Real.sin (Real.pi * a * j / n) * Real.sin (Real.pi * b * j / n) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hfn : f n = 0 := by
    simp only [hf]
    have : Real.pi * a * n / n = a * Real.pi := by field_simp
    rw [this, Real.sin_nat_mul_pi, zero_mul]
  have hrefl : ∀ j, j < n → f (n + j) = f (n - 1 - j + 1) := by
    intro j hj
    have h1 : (n - 1 - j + 1 : ℕ) = n - j := by omega
    rw [h1]
    simp only [hf]
    have hx : ∀ c : ℕ, Real.sin (Real.pi * c * ((n + j : ℕ) : ℝ) / n) =
        - Real.sin (Real.pi * c * ((n - j : ℕ) : ℝ) / n) := by
      intro c
      have e1 : Real.pi * c * ((n + j : ℕ) : ℝ) / n = Real.pi * c * j / n + c * Real.pi := by
        push_cast
        field_simp
        ring
      have e2 : Real.pi * c * ((n - j : ℕ) : ℝ) / n = c * Real.pi - Real.pi * c * j / n := by
        rw [Nat.cast_sub hj.le]
        field_simp
      rw [e1, e2, Real.sin_add_nat_mul_pi, Real.sin_nat_mul_pi_sub, neg_neg]
    rw [hx a, hx b]
    ring
  have hdouble : ∑ j ∈ range (n + n), f j = 2 * ∑ j ∈ range n, f j := by
    rw [sum_range_add]
    have : ∑ x ∈ range n, f (n + x) = ∑ x ∈ range n, f x := by
      rw [sum_congr rfl fun j hj => hrefl j (mem_range.1 hj),
        sum_range_reflect (fun i => f (i + 1)) n]
      have h2 := sum_range_succ' f n
      have h3 := sum_range_succ f n
      rw [hf0] at h2
      rw [hfn] at h3
      linarith
    rw [this]
    ring
  have hprod : ∀ j : ℕ, f j =
      (Real.cos (2 * Real.pi * j * (((a : ℤ) - b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ)) -
        Real.cos (2 * Real.pi * j * (((a : ℤ) + b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ))) / 2 := by
    intro j
    simp only [hf]
    have e1 : 2 * Real.pi * j * (((a : ℤ) - b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ) =
        Real.pi * a * j / n - Real.pi * b * j / n := by
      push_cast
      field_simp
      ring
    have e2 : 2 * Real.pi * j * (((a : ℤ) + b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ) =
        Real.pi * a * j / n + Real.pi * b * j / n := by
      push_cast
      field_simp
      ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  have hsum2 : ∑ j ∈ range (n + n),
      Real.cos (2 * Real.pi * j * (((a : ℤ) + b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ)) = 0 := by
    apply sum_cos_two_pi_mul_div
    intro h
    have h1 := Int.le_of_dvd (by omega) h
    push_cast at h1
    omega
  have hsum1 : ∑ j ∈ range (n + n),
      Real.cos (2 * Real.pi * j * (((a : ℤ) - b : ℤ) : ℝ) / ((n + n : ℕ) : ℝ)) =
        if a = b then 2 * (n : ℝ) else 0 := by
    split_ifs with hab
    · subst hab
      simp
      ring
    · apply sum_cos_two_pi_mul_div
      intro h
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h' : ((n + n : ℕ) : ℤ) ∣ (b : ℤ) - a := by
          have := dvd_neg.2 h
          rwa [neg_sub] at this
        have h1 := Int.le_of_dvd (by omega) h'
        push_cast at h1
        omega
      · have h1 := Int.le_of_dvd (by omega) h
        push_cast at h1
        omega
  have htot : ∑ j ∈ range (n + n), f j = if a = b then (n : ℝ) else 0 := by
    rw [sum_congr rfl fun j _ => hprod j, ← sum_div, sum_sub_distrib, hsum1, hsum2]
    split_ifs <;> ring
  rw [hdouble] at htot
  split_ifs at htot ⊢ with hab
  · linarith
  · linarith

/-- The product of `sin (2 x)` and `sin ((n + 1) x)` is `sin x * (sin (n x) + sin ((n + 2) x))`:
the rule `V₁ V_n = V_{n - 1} + V_{n + 1}` for the characters of `sl₂`. -/
theorem sin_two_mul_sin_succ (x : ℝ) (n : ℕ) :
    Real.sin (2 * x) * Real.sin (((n : ℝ) + 1) * x) =
      Real.sin x * (Real.sin ((n : ℝ) * x) + Real.sin (((n : ℝ) + 2) * x)) := by
  have e1 : (n : ℝ) * x = ((n : ℝ) + 1) * x - x := by ring
  have e2 : ((n : ℝ) + 2) * x = ((n : ℝ) + 1) * x + x := by ring
  rw [e1, e2, Real.sin_sub, Real.sin_add, Real.sin_two_mul]
  ring

/-- The Clebsch–Gordan rule for the characters of `sl₂`: the product of `sin ((m + 1) x)` and
`sin ((n + 1) x)` is `sin x` times the sum of the `sin ((m + n - 2 l + 1) x)` for
`0 ≤ l ≤ min m n`. -/
theorem sin_succ_mul_sin_succ (x : ℝ) (m n : ℕ) :
    Real.sin (((m : ℝ) + 1) * x) * Real.sin (((n : ℝ) + 1) * x) =
      Real.sin x * ∑ l ∈ range (min m n + 1),
        Real.sin ((((m + n - 2 * l : ℕ) : ℝ) + 1) * x) := by
  have hterm : ∀ l ∈ range (min m n + 1),
      Real.sin x * Real.sin ((((m + n - 2 * l : ℕ) : ℝ) + 1) * x) =
        (Real.cos (((m : ℝ) + n + 2 - 2 * ((l + 1 : ℕ) : ℝ)) * x) -
          Real.cos (((m : ℝ) + n + 2 - 2 * (l : ℝ)) * x)) / 2 := by
    intro l hl
    have hl' : 2 * l ≤ m + n := by
      have := mem_range.1 hl
      omega
    have h1 : ((m : ℝ) + n + 2 - 2 * ((l + 1 : ℕ) : ℝ)) * x =
        (((m + n - 2 * l : ℕ) : ℝ) + 1) * x - x := by
      rw [Nat.cast_sub hl']
      push_cast
      ring
    have h2 : ((m : ℝ) + n + 2 - 2 * (l : ℝ)) * x =
        (((m + n - 2 * l : ℕ) : ℝ) + 1) * x + x := by
      rw [Nat.cast_sub hl']
      push_cast
      ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  rw [mul_sum, sum_congr rfl hterm, ← sum_div,
    sum_range_sub fun l : ℕ => Real.cos (((m : ℝ) + n + 2 - 2 * (l : ℝ)) * x)]
  have hmin : Real.cos (((m : ℝ) + n + 2 - 2 * ((min m n + 1 : ℕ) : ℝ)) * x) =
      Real.cos (((m : ℝ) + 1) * x - ((n : ℝ) + 1) * x) := by
    rcases le_total m n with h | h
    · rw [min_eq_left h, ← Real.cos_neg]
      congr 1
      push_cast
      ring
    · rw [min_eq_right h]
      congr 1
      push_cast
      ring
  have h0 : ((m : ℝ) + n + 2 - 2 * ((0 : ℕ) : ℝ)) * x = ((m : ℝ) + 1) * x + ((n : ℝ) + 1) * x := by
    push_cast
    ring
  rw [hmin, h0, Real.cos_sub, Real.cos_add]
  ring

end Verlinde
