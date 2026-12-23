/-
Habiro's sum for the coloured Jones polynomials of the Borromean rings at `exp (4πi/r)`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Habiro's sum for the Borromean rings

With `{k} = q^(k/2) - q^(-k/2)` the coloured Jones polynomial of the Borromean rings for the
representations of dimensions `n₀, n₁, n₂`, not divided by the unknot, is
`∑_j (-1)^j ∏_i ({n_i - j} ⋯ {n_i + j}) / (({j + 1} ⋯ {2j + 1})² {1})`. At `q = exp (4πi/r)` the
brace `{k}` is `2i sin (2πk/r)`, so every summand is real.

## Main definitions

* `VolumeConjecture.borromeanTerm`, `VolumeConjecture.borromeanSum`

## Main results

* `VolumeConjecture.borromeanTerm_eq_zero`: the summands with `j ≥ n_i` vanish.
* `VolumeConjecture.borromeanSum_eq_sum_range`: so the sum may be taken over any longer range.
* `VolumeConjecture.borromeanTerm_zero`: the first summand is the product of the quantum integers.
-/

noncomputable section

open Real Finset

namespace VolumeConjecture

/-- The `j`-th summand of Habiro's sum for the Borromean rings in the dimensions `n` at
`q = exp (4πi/r)`. -/
def borromeanTerm (r : ℕ) (n : Fin 3 → ℕ) (j : ℕ) : ℝ :=
  (-16) ^ j * (∏ i, ∏ l ∈ Icc (n i - j) (n i + j), sin (l * (2 * π / r))) /
    ((∏ l ∈ Icc (j + 1) (2 * j + 1), sin (l * (2 * π / r))) ^ 2 * sin (2 * π / r))

/-- The coloured Jones value of the Borromean rings in the dimensions `n` at `q = exp (4πi/r)`, not
divided by the unknot. -/
def borromeanSum (r : ℕ) (n : Fin 3 → ℕ) : ℝ :=
  ∑ j ∈ range (n 0), borromeanTerm r n j

/-- A summand with `j` not below one of the dimensions vanishes: the sine of zero is a factor. -/
theorem borromeanTerm_eq_zero {r : ℕ} {n : Fin 3 → ℕ} {i : Fin 3} {j : ℕ} (h : n i ≤ j) :
    borromeanTerm r n j = 0 := by
  have h0 : ∏ l ∈ Icc (n i - j) (n i + j), sin (l * (2 * π / r)) = 0 :=
    prod_eq_zero (mem_Icc.2 ⟨(Nat.sub_eq_zero_of_le h).le, Nat.zero_le _⟩) (by simp)
  rw [borromeanTerm, prod_eq_zero (mem_univ i) h0, mul_zero, zero_div]

/-- The sum over any range that covers one of the dimensions. -/
theorem borromeanSum_eq_sum_range {r : ℕ} {n : Fin 3 → ℕ} {N : ℕ} (h : ∃ i, n i ≤ N) :
    borromeanSum r n = ∑ j ∈ range N, borromeanTerm r n j := by
  obtain ⟨i, hi⟩ := h
  have key : ∀ a b : ℕ, a ≤ b → (∃ i, n i ≤ a) →
      ∑ j ∈ range a, borromeanTerm r n j = ∑ j ∈ range b, borromeanTerm r n j :=
    fun a b hab ⟨i, hi⟩ => sum_subset (range_mono hab) fun j _ hj =>
      borromeanTerm_eq_zero (hi.trans (not_lt.1 fun hlt => hj (mem_range.2 hlt)))
  rcases le_total (n 0) N with h0 | h0
  · exact key _ _ h0 ⟨0, le_rfl⟩
  · exact (key _ _ h0 ⟨i, hi⟩).symm

/-- The first summand is the product of the three quantum integers. -/
theorem borromeanTerm_zero (r : ℕ) (n : Fin 3 → ℕ) :
    borromeanTerm r n 0 = ∏ i, (sin (n i * (2 * π / r)) / sin (2 * π / r)) := by
  simp [borromeanTerm, prod_div_distrib, pow_succ]

end VolumeConjecture
