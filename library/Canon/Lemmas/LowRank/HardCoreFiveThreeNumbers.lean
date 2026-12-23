import Canon.Lemmas.LowRank.Data
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity

/-!
# The numbers of modular data of rank five with a Galois permutation of order three

Let a Galois permutation of modular data on five labels move the unit in a cycle of length
three and fix the two other labels, which are dual to each other.  This file holds the part of
the classification of such data that is an argument about numbers alone; the file
`Canon.Lemmas.LowRank.HardCoreFiveThreeDual` applies it to the entries of the `S`-matrix, and
`Canon.Lemmas.LowRank.HardCoreFiveThreeRule` reads the fusion rule off the characters.

* `ModularData.psu3FourRule_character_of_cubic`, `ModularData.psu3FourRule_character_of_quadratic`:
  the five characters of the fusion rule of `SU(3)` at level `4` modulo its centre, from a root of
  `X ^ 3 - 2 X ^ 2 - X + 1` and the two roots of `X ^ 2 + X + 2`.
* `ModularData.dualPair_numbers`: the dimensions of the labels are `1`, `c ^ 2 - c`, `c ^ 2 - 1`,
  `c`, `c` for a root `c` of `X ^ 3 - 2 X ^ 2 - X + 1`.  The values `x`, `x'` of a character of
  the pair at the pair have an integer sum `m`; the twists bound it, `m ^ 2 (m ^ 2 + 3) ≤ 18`
  (`ModularData.dualPair_trace`), and the integrality of three multiplicities leaves `m = -1`
  (`ModularData.dualPair_sq`).
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

/-- A root `c` of `X ^ 3 - 2 X ^ 2 - X + 1` gives a character of the fusion rule of `SU(3)` at
level `4` modulo its centre, with the values `1`, `c ^ 2 - 1`, `c`, `c`, `c ^ 2 - c`. -/
theorem psu3FourRule_character_of_cubic {c : ℂ} (hc : c ^ 3 = 2 * c ^ 2 + c - 1) (a b : Fin 5) :
    (![1, c ^ 2 - 1, c, c, c ^ 2 - c] : Fin 5 → ℂ) a * ![1, c ^ 2 - 1, c, c, c ^ 2 - c] b
      = ∑ k, (psu3FourRule a b k : ℂ) * ![1, c ^ 2 - 1, c, c, c ^ 2 - c] k := by
  fin_cases a <;> fin_cases b <;> simp [psu3FourRule, Fin.sum_univ_five] <;>
    first
      | ring1
      | linear_combination hc
      | linear_combination c * hc
      | linear_combination (c + 1) * hc
      | linear_combination (c + 2) * hc

/-- A root `x` of `X ^ 2 + X + 2`, with the other root `x'`, gives a character of the fusion
rule of `SU(3)` at level `4` modulo its centre, with the values `1`, `1`, `x`, `x'`, `-1`. -/
theorem psu3FourRule_character_of_quadratic {x x' : ℂ} (h1 : x + x' = -1) (h2 : x * x' = 2)
    (a b : Fin 5) :
    (![1, 1, x, x', -1] : Fin 5 → ℂ) a * ![1, 1, x, x', -1] b
      = ∑ k, (psu3FourRule a b k : ℂ) * ![1, 1, x, x', -1] k := by
  obtain rfl : x' = -1 - x := by linear_combination h1
  fin_cases a <;> fin_cases b <;> simp [psu3FourRule, Fin.sum_univ_five] <;>
    first
      | ring1
      | linear_combination h2
      | linear_combination (-1 : ℂ) * h2

/-- The trace `m` of the dual pair is `1` or `-1`, and its norm is `2`: the bound comes from the
twists. -/
theorem dualPair_trace {c : ℝ} {x x' D t T : ℂ} {m : ℤ} {α β g : ℕ} (hc : c ≠ 0)
    (hconj : x' = conj x) (hm : x + x' = m) (hsq : x ^ 2 + x' ^ 2 = -3)
    (hchar : x * x' = 1 - α + β + g * (x + x')) (ht : ‖t‖ = 1) (hT : ‖T‖ ≤ 3)
    (hUU : c * (T - 3 * t) = D * x' * t⁻¹ ^ 2)
    (hUV : c * (T + 2 * (x * x') * t) = D * x * t⁻¹ ^ 2) :
    (m = -1 ∨ m = 1) ∧ x * x' = 2 ∧ (β : ℤ) = 1 + α - g * m := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hP : 2 * (x * x') = (m : ℂ) ^ 2 + 3 := by linear_combination (x + x' + m) * hm - hsq
  have hne : x - x' ≠ 0 := by
    intro h
    have h' : x' = x := by linear_combination -h
    rw [h'] at hm hsq
    have h2 : (m : ℂ) ^ 2 = -6 := by linear_combination (-(x + x + m)) * hm + 2 * hsq
    have h3 : m ^ 2 = -6 := by exact_mod_cast h2
    nlinarith [sq_nonneg m]
  have key0 : m * x * (x - x') + 3 * x + ((m : ℂ) ^ 2 + 3) * x' = 0 := by
    linear_combination (x * m + m ^ 2 + 3) * hm + (-(m : ℂ)) * hP
  have hT' : T = -(m * x * t) := by
    have h2 : (c : ℂ) * ((x - x') * (T + m * x * t)) = 0 := by
      linear_combination x * hUU - x' * hUV + c * t * x' * hP + c * t * key0
    have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc0)).resolve_left hne
    linear_combination h3
  have hnx : 2 * ‖x‖ ^ 2 = (m : ℝ) ^ 2 + 3 := by
    have h2 : ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) = ((m : ℝ) ^ 2 + 3 : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]
      push_cast
      rw [← Complex.mul_conj, ← hconj]
      exact hP
    exact_mod_cast h2
  have hnT : ‖T‖ = |(m : ℝ)| * ‖x‖ := by
    rw [hT', norm_neg, norm_mul, norm_mul, ht, mul_one, Complex.norm_intCast]
  have hmR : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 3) ≤ 18 := by
    have h2 : ‖T‖ ^ 2 = (m : ℝ) ^ 2 * ‖x‖ ^ 2 := by rw [hnT, mul_pow, sq_abs]
    have h3 : ‖T‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg T]
    nlinarith
  have hmZ : m ^ 2 * (m ^ 2 + 3) ≤ 18 := by exact_mod_cast hmR
  have hm1 : -1 ≤ m := by
    by_contra h
    have h2 : m ≤ -2 := by omega
    have h3 : 4 ≤ m ^ 2 := by nlinarith [mul_self_nonneg (m + 2)]
    nlinarith [mul_self_nonneg (m ^ 2 - 4)]
  have hm2 : m ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ m := by omega
    have h3 : 4 ≤ m ^ 2 := by nlinarith [mul_self_nonneg (m - 2)]
    nlinarith [mul_self_nonneg (m ^ 2 - 4)]
  have hint : 2 * (1 - (α : ℤ) + β + g * m) = m ^ 2 + 3 := by
    have h2 : 2 * (1 - (α : ℂ) + β + g * m) = (m : ℂ) ^ 2 + 3 := by rw [← hP, hchar, hm]
    exact_mod_cast h2
  have hm' : m = -1 ∨ m = 1 := by
    have h3 : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · rw [h3] at hint
      omega
    · exact Or.inr h3
  have hmsq : m ^ 2 = 1 := by rcases hm' with h3 | h3 <;> rw [h3] <;> norm_num
  have hμC : (m : ℂ) ^ 2 = 1 := by exact_mod_cast hmsq
  exact ⟨hm', by linear_combination hP / 2 + hμC / 2, by linarith⟩

/-- The polynomial relations between the dimensions and the multiplicities of the dual pair. -/
theorem dualPair_sq {a b c μ G A : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hμ : μ ^ 2 = 1)
    (h0 : 1 - a + b + μ * c = 0) (h1 : 2 * c ^ 2 = a * b + a - b)
    (hg : 7 * c ^ 2 * G * (a * b) = c ^ 3 * (a * b - b + a) + 2 * μ * c ^ 2 * (a * b))
    (hα : 7 * c ^ 2 * A * (a * b) = c ^ 2 * (a ^ 2 * b + b ^ 2 - a) - 4 * c ^ 2 * (a * b)) :
    7 * G * (a * b) = 2 * c ^ 3 + 2 * μ * (a * b) ∧ (a + b) ^ 2 = 9 * c ^ 2 - 2 * μ * c - 3 ∧
      (2 * A + 1 - G * μ) ^ 2 = 9 * G ^ 2 - 8 * G * μ + 1 := by
  obtain rfl : a = b + 1 + μ * c := by linarith
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have Eg : 7 * G * ((b + 1 + μ * c) * b)
      = c * ((b + 1 + μ * c) * b - b + (b + 1 + μ * c)) + 2 * μ * ((b + 1 + μ * c) * b) :=
    mul_left_cancel₀ hc2 (by linear_combination hg)
  have Ea : 7 * A * ((b + 1 + μ * c) * b)
      = (b + 1 + μ * c) ^ 2 * b + b ^ 2 - (b + 1 + μ * c) - 4 * ((b + 1 + μ * c) * b) :=
    mul_left_cancel₀ hc2 (by linear_combination hα)
  have K1 : 7 * G * ((b + 1 + μ * c) * b) = 2 * c ^ 3 + 2 * μ * ((b + 1 + μ * c) * b) := by
    linear_combination (-c) * h1 + Eg
  have K2 : 7 * (2 * A + 1 - G * μ) * ((b + 1 + μ * c) * b)
      = ((b + 1 + μ * c) + b) * (2 * c ^ 2 - 2 * μ * c - 3) := by
    linear_combination (-2 * b - c * μ + 2 * μ ^ 2 - 3) * h1 + (-μ) * Eg + 2 * Ea
      + (-4 * c ^ 2 + 2 * c * μ + 2) * hμ
  have K3 : ((b + 1 + μ * c) + b) ^ 2 = 9 * c ^ 2 - 2 * μ * c - 3 := by
    linear_combination (-4) * h1 + c ^ 2 * hμ
  have K5 : (9 * c ^ 2 - 2 * μ * c - 3) * (2 * c ^ 2 - 2 * μ * c - 3) ^ 2
      = 36 * c ^ 6 - 40 * μ * c ^ 3 * ((b + 1 + μ * c) * b)
        - 27 * ((b + 1 + μ * c) * b) ^ 2 := by
    linear_combination (-27 * b ^ 2 - 27 * b * c * μ - 27 * b - 40 * c ^ 3 * μ - 54 * c ^ 2
      + 27 * c * μ + 27) * h1 + (12 * c ^ 4 - 8 * c ^ 3 * μ - 9 * c ^ 2) * hμ
  have K6 : 36 * c ^ 6 - 40 * μ * c ^ 3 * ((b + 1 + μ * c) * b)
        - 27 * ((b + 1 + μ * c) * b) ^ 2
      = 49 * (9 * G ^ 2 - 8 * G * μ + 1) * ((b + 1 + μ * c) * b) ^ 2 := by
    linear_combination (-(9 * (2 * c ^ 3 + (7 * G - 2 * μ) * ((b + 1 + μ * c) * b))
      - 20 * μ * ((b + 1 + μ * c) * b))) * K1 + 76 * ((b + 1 + μ * c) * b) ^ 2 * hμ
  refine ⟨K1, K3, ?_⟩
  have h2 : ((2 * A + 1 - G * μ) ^ 2 - (9 * G ^ 2 - 8 * G * μ + 1))
      * (49 * ((b + 1 + μ * c) * b) ^ 2) = 0 := by
    linear_combination (7 * (2 * A + 1 - G * μ) * ((b + 1 + μ * c) * b)
      + ((b + 1 + μ * c) + b) * (2 * c ^ 2 - 2 * μ * c - 3)) * K2
      + (2 * c ^ 2 - 2 * μ * c - 3) ^ 2 * K3 + K5 + K6
  have hA : 0 < (b + 1 + μ * c) * b := mul_pos (by linarith) (by linarith)
  have h3 : (49 * ((b + 1 + μ * c) * b) ^ 2) ≠ 0 := by positivity
  linear_combination (mul_eq_zero.mp h2).resolve_right h3

/-- The numbers of the dual pair: the dimensions are `c ^ 2 - c`, `c ^ 2 - 1`, `c`, `c` for a
root `c` of `X ^ 3 - 2 X ^ 2 - X + 1`, and the two values of the characters of the pair are the
roots of `X ^ 2 + X + 2`. -/
theorem dualPair_numbers {a b c : ℝ} {x x' D t T : ℂ} {m : ℤ} {α β g : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hconj : x' = conj x) (hm : x + x' = m) (hsq : x ^ 2 + x' ^ 2 = -3)
    (h0 : 1 - a + b + m * c = 0) (h1 : 2 * c ^ 2 = a * b + a - b)
    (hD : D ^ 2 = (3 + 2 * (x * x')) * (c : ℂ) ^ 2)
    (hchar : x * x' = 1 - α + β + g * (x + x'))
    (hg : D ^ 2 * g * (a * b)
      = (c : ℂ) ^ 3 * (a * b - b + a) + x * x' * (x + x') * c ^ 2 * (a * b))
    (hα : D ^ 2 * α * (a * b)
      = (c : ℂ) ^ 2 * (a ^ 2 * b + b ^ 2 - a) - 2 * (x * x') * c ^ 2 * (a * b))
    (ht : ‖t‖ = 1) (hT : ‖T‖ ≤ 3)
    (hUU : c * (T - 3 * t) = D * x' * t⁻¹ ^ 2)
    (hUV : c * (T + 2 * (x * x') * t) = D * x * t⁻¹ ^ 2) :
    a = c ^ 2 - c ∧ b = c ^ 2 - 1 ∧ c ^ 3 = 2 * c ^ 2 + c - 1 ∧ x + x' = -1 ∧ x * x' = 2 := by
  obtain ⟨hm', hP2, hβ⟩ := dualPair_trace (by linarith) hconj hm hsq hchar ht hT hUU hUV
  have hμ : (m : ℝ) ^ 2 = 1 := by rcases hm' with h3 | h3 <;> rw [h3] <;> norm_num
  have hD7 : D ^ 2 = 7 * (c : ℂ) ^ 2 := by rw [hD, hP2]; ring
  have hgR : 7 * c ^ 2 * g * (a * b) = c ^ 3 * (a * b - b + a) + 2 * m * c ^ 2 * (a * b) := by
    have h2 : 7 * (c : ℂ) ^ 2 * g * (a * b)
        = (c : ℂ) ^ 3 * (a * b - b + a) + 2 * m * c ^ 2 * (a * b) := by
      rw [← hD7, hg, hP2, hm]
    exact_mod_cast h2
  have hαR : 7 * c ^ 2 * α * (a * b) = c ^ 2 * (a ^ 2 * b + b ^ 2 - a) - 4 * c ^ 2 * (a * b) := by
    have h2 : 7 * (c : ℂ) ^ 2 * α * (a * b)
        = (c : ℂ) ^ 2 * (a ^ 2 * b + b ^ 2 - a) - 4 * c ^ 2 * (a * b) := by
      rw [← hD7, hα, hP2]
      ring
    exact_mod_cast h2
  obtain ⟨K1, K3, K7⟩ := dualPair_sq ha hb hc hμ h0 h1 hgR hαR
  have hs : (2 * (α : ℤ) + 1 - g * m) ^ 2 = 9 * (g : ℤ) ^ 2 - 8 * g * m + 1 := by
    exact_mod_cast K7
  have hs0 : 0 ≤ 2 * (α : ℤ) + 1 - g * m := by
    have := Int.natCast_nonneg β
    linarith
  have hab : 0 < a * b := mul_pos (by linarith) (by linarith)
  have hc3 : 0 < c ^ 3 := pow_pos (by linarith) 3
  rcases hm' with rfl | rfl
  · -- the trace is `-1`
    have hg : g = 0 := by
      by_contra hne
      have hg1 : (1 : ℤ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      rcases le_or_gt (2 * (α : ℤ) + 1 - g * (-1)) (3 * g + 1) with h2 | h2
      · nlinarith
      · nlinarith
    subst hg
    simp only [Int.cast_neg, Int.cast_one, Nat.cast_zero] at K1 K3 h0 hm
    have hcub : c ^ 3 = 2 * c ^ 2 + c - 1 := by linear_combination (-1 / 2 : ℝ) * K1 - h1 + h0
    have h4 : 0 ≤ 2 * c ^ 2 - c - 1 := by nlinarith
    have hsum : a + b = 2 * c ^ 2 - c - 1 := by
      have h2 : (a + b - (2 * c ^ 2 - c - 1)) * (a + b + (2 * c ^ 2 - c - 1)) = 0 := by
        linear_combination K3 - 4 * (c + 1) * hcub
      have h3 : a + b + (2 * c ^ 2 - c - 1) ≠ 0 := by linarith
      linear_combination (mul_eq_zero.mp h2).resolve_right h3
    exact ⟨by linarith, by linarith, hcub, hm, hP2⟩
  · -- the trace is `1`
    exfalso
    have hg : g = 0 := by
      by_contra hne
      have hg1 : (1 : ℤ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      rcases le_or_gt (2 * (α : ℤ) + 1 - g * 1) (3 * g - 2) with h2 | h2
      · nlinarith
      · nlinarith
    subst hg
    simp only [Int.cast_one, Nat.cast_zero] at K1
    linarith

end ModularData
