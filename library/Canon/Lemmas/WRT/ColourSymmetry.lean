/-
The symmetry of the colours `e_i` and `e_(r-2-i)` at `A = exp(π i / r)` for odd `r`.
-/
import Canon.Lemmas.GaussSum.Lickorish

/-!
# The symmetry of the colours at `A = exp(π i / r)`, `r` odd

At the root of unity `A = exp(π i / r)` with `r ≥ 3` odd, the colours `e_i` and `e_(r-2-i)`,
`0 ≤ i ≤ r - 2`, have the same value `⟨e_i⟩ = S_i(-A² - A⁻²)` on the unknot and the same twist
factor `t_i = (-1)^i A^(i(i+2))`.  Since `r - 2` is odd, the reflection `i ↦ r - 2 - i` exchanges
the even and the odd colours, so a sum over all the colours of a quantity with this symmetry is
twice the sum over the even colours.  This relates the Kirby colour `ω_r` with all the colours to
the Kirby colour `ω'_r` with the even colours only.

## Main results

* `WRT.eval_chebyshevS_reflect`: `⟨e_(r-2-i)⟩ = ⟨e_i⟩`.
* `WRT.twist_reflect`: `t_(r-2-i) = t_i`.
* `WRT.sum_range_eq_two_mul_sum_even`: a sum over `0 ≤ i ≤ r - 2` of a function invariant under
  the reflection is twice the sum over the even `i`.
-/

namespace WRT

open Finset Complex Real Polynomial

/-- At `A = exp(π i / r)` with `r ≥ 3` odd, the colours `e_(r-2-i)` and `e_i` have the same value
on the unknot: `S_(r-2-i)(-A² - A⁻²) = S_i(-A² - A⁻²)` for `0 ≤ i ≤ r - 2`. -/
theorem eval_chebyshevS_reflect {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) {i : ℕ} (hi : i < r - 1) :
    (Chebyshev.S ℂ ((r - 2 - i : ℕ) : ℤ)).eval (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2)
      = (Chebyshev.S ℂ (i : ℤ)).eval (-cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2) := by
  rw [GaussBinomial.eval_chebyshevS_eq_sin hr h3, GaussBinomial.eval_chebyshevS_eq_sin hr h3]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hcast : ((r - 2 - i : ℕ) : ℝ) = r - 2 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  have hsin : Real.sin (2 * (((r - 2 - i : ℕ) : ℝ) + 1) * π / r)
      = -Real.sin (2 * ((i : ℝ) + 1) * π / r) := by
    have h : 2 * (((r - 2 - i : ℕ) : ℝ) + 1) * π / r = 2 * π - 2 * ((i : ℝ) + 1) * π / r := by
      rw [hcast]
      field_simp
      ring
    rw [h, Real.sin_two_pi_sub]
  have hsign : (-1 : ℂ) ^ (r - 2 - i) = -(-1) ^ i := by
    obtain ⟨N, rfl⟩ := hr
    have h : 2 * N + 1 - 2 - i + i = 2 * (N - 1) + 1 := by omega
    have h2 : (-1 : ℂ) ^ (2 * N + 1 - 2 - i) * (-1) ^ i = -1 := by
      rw [← pow_add, h, pow_succ, pow_mul]
      simp
    have h3 : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (-1 : ℂ) ^ i * h2 - (-1 : ℂ) ^ (2 * N + 1 - 2 - i) * h3
  rw [hsin, hsign]
  push_cast
  ring

/-- At `A = exp(π i / r)` with `r` odd, the colours `e_(r-2-i)` and `e_i` have the same twist
factor: `(-1)^j A^(j(j+2)) = (-1)^i A^(i(i+2))` for `j = r - 2 - i` and `0 ≤ i ≤ r - 2`. -/
theorem twist_reflect {r : ℕ} (hr : Odd r) {i : ℕ} (hi : i < r - 1) :
    (-1) ^ (r - 2 - i) * cexp (π * I / r) ^ ((r - 2 - i) * (r - 2 - i + 2))
      = (-1) ^ i * cexp (π * I / r) ^ (i * (i + 2)) := by
  have hr0 : (r : ℂ) ≠ 0 := by
    have : r ≠ 0 := by rintro rfl; simp at hr
    exact_mod_cast this
  have hAr : (-cexp (π * I / r)) ^ r = 1 := by
    rw [neg_pow, hr.neg_one_pow, ← Complex.exp_nat_mul]
    have : (r : ℂ) * (π * I / r) = π * I := by field_simp
    rw [this, Complex.exp_pi_mul_I]
    norm_num
  have key : ∀ n : ℕ, (-1 : ℂ) ^ n * cexp (π * I / r) ^ (n * (n + 2))
      = (-cexp (π * I / r)) ^ (n * (n + 2)) := fun n => by
    rw [neg_pow (cexp (π * I / r)), GaussBinomial.neg_one_pow_mul_add_two]
  rw [key, key]
  have hexp : (r - 2 - i) * (r - 2 - i + 2) + r * (2 * (i + 1)) = i * (i + 2) + r * r := by
    obtain ⟨j, hj⟩ : ∃ j, r = i + 2 + j := ⟨r - 2 - i, by omega⟩
    subst hj
    have : i + 2 + j - 2 - i = j := by omega
    rw [this]
    ring
  have h1 : (-cexp (π * I / r)) ^ ((r - 2 - i) * (r - 2 - i + 2) + r * (2 * (i + 1)))
      = (-cexp (π * I / r)) ^ ((r - 2 - i) * (r - 2 - i + 2)) := by
    rw [pow_add, pow_mul _ r, hAr, one_pow, mul_one]
  have h2 : (-cexp (π * I / r)) ^ (i * (i + 2) + r * r) = (-cexp (π * I / r)) ^ (i * (i + 2)) := by
    rw [pow_add, pow_mul _ r, hAr, one_pow, mul_one]
  rw [← h1, hexp, h2]

/-- For `r` odd, a sum over `0 ≤ i ≤ r - 2` of a function with `g (r - 2 - i) = g i` is twice the
sum over the even `i`: the reflection `i ↦ r - 2 - i` exchanges the even and the odd indices. -/
theorem sum_range_eq_two_mul_sum_even {M : Type*} [NonAssocSemiring M] {r : ℕ} (hr : Odd r)
    (g : ℕ → M) (hg : ∀ i, i < r - 1 → g (r - 2 - i) = g i) :
    ∑ i ∈ range (r - 1), g i = 2 * ∑ i ∈ (range (r - 1)).filter Even, g i := by
  rw [← sum_filter_add_sum_filter_not (range (r - 1)) Even, two_mul]
  congr 1
  refine sum_bij' (fun i _ => r - 2 - i) (fun i _ => r - 2 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    obtain ⟨N, rfl⟩ := hr
    refine ⟨by omega, ?_⟩
    rw [Nat.not_even_iff_odd] at hi
    obtain ⟨k, hk⟩ := hi.2
    exact ⟨N - 1 - k, by omega⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    obtain ⟨N, rfl⟩ := hr
    refine ⟨by omega, ?_⟩
    rw [Nat.not_even_iff_odd]
    obtain ⟨k, hk⟩ := hi.2
    exact ⟨N - 1 - k, by omega⟩
  · intro i hi
    rw [mem_filter, mem_range] at hi
    omega
  · intro i hi
    rw [mem_filter, mem_range] at hi
    omega
  · intro i hi
    rw [mem_filter, mem_range] at hi
    exact (hg i hi.1).symm

end WRT
