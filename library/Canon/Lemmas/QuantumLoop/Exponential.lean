/-
The recursion for exponentials of series with commuting coefficients.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Exponential series with commuting coefficients

If `G` has constant term `0` and pairwise commuting coefficients in an algebra over a field of
characteristic `0`, the coefficients `F s` of `exp G` satisfy
`s F s = ∑ (t + 1) G (t + 1) F (s - 1 - t)`, as do the `ψ±` of a quantum loop algebra for the
series of the `h r`.

## Main statement

* `QuantumLoop.natCast_smul_expCoeff`.
-/

namespace QuantumLoop

open PowerSeries Finset

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- The coefficient of `u^s` in `exp G`, for `G` with constant term `0`. -/
noncomputable def expCoeff (K : Type*) [Field K] [Algebra K A] (G : A⟦X⟧) (s : ℕ) : A :=
  ∑ n ∈ range (s + 1), ((n.factorial : ℕ) : K)⁻¹ • coeff s (G ^ n)

/-- The Euler derivative `u d/du` of a series. -/
noncomputable def euler (S : A⟦X⟧) : A⟦X⟧ :=
  .mk fun n => n • coeff n S

/-- The Leibniz rule for the Euler derivative. -/
theorem euler_mul (S T : A⟦X⟧) : euler (S * T) = euler S * T + S * euler T := by
  ext n
  simp only [euler, coeff_mk, map_add, coeff_mul, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← mem_antidiagonal.1 hx, add_smul, smul_mul_assoc, mul_smul_comm]

/-- The Euler derivative of a power of a series commuting with its derivative. -/
theorem euler_pow_succ {S : A⟦X⟧} (h : Commute S (euler S)) (n : ℕ) :
    euler (S ^ (n + 1)) = (n + 1) • (euler S * S ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', euler_mul, ih, mul_smul_comm, ← mul_assoc, h.eq, mul_assoc, ← pow_succ' S n,
      succ_nsmul' _ (n + 1)]

/-- The coefficients of a power of a series without constant term vanish below the exponent. -/
theorem coeff_pow_eq_zero_of_lt {S : A⟦X⟧} (h0 : coeff 0 S = 0) {j n : ℕ} (hj : j < n) :
    coeff j (S ^ n) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h1 | h1
    · rw [h1, h0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- **The exponential recursion.** -/
theorem natCast_smul_expCoeff [CharZero K] {G : A⟦X⟧} (h0 : coeff 0 G = 0)
    (hcomm : ∀ i j, Commute (coeff i G) (coeff j G)) (s : ℕ) :
    (s : K) • expCoeff K G s =
      ∑ t ∈ range s, ((t + 1 : ℕ) : K) • (coeff (t + 1) G * expCoeff K G (s - 1 - t)) := by
  have hG : Commute G (euler G) := by
    ext n
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun x _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap, euler, coeff_mk]
    exact ((hcomm _ _).smul_right _).eq
  rcases s with _ | s
  · simp
  have hL : ((s + 1 : ℕ) : K) • expCoeff K G (s + 1) =
      ∑ n ∈ range (s + 1), ((n.factorial : ℕ) : K)⁻¹ • coeff (s + 1) (euler G * G ^ n) := by
    rw [expCoeff, sum_range_succ', smul_add]
    have hz : coeff (s + 1) (G ^ 0) = 0 := by simp [coeff_one]
    rw [hz, smul_zero, smul_zero, add_zero, smul_sum]
    refine sum_congr rfl fun n _ => ?_
    have he := congrArg (coeff (s + 1)) (euler_pow_succ hG n)
    simp only [euler, coeff_mk, map_nsmul] at he
    have he' := congrArg ((((n + 1).factorial : ℕ) : K)⁻¹ • ·) he
    rw [Nat.cast_smul_eq_nsmul, smul_comm, he', ← Nat.cast_smul_eq_nsmul K, smul_smul, Nat.factorial_succ, Nat.cast_mul,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), mul_one]
    rfl
  rw [hL]
  calc ∑ n ∈ range (s + 1), ((n.factorial : ℕ) : K)⁻¹ • coeff (s + 1) (euler G * G ^ n)
      = ∑ n ∈ range (s + 1), ∑ t ∈ range (s + 1), ((n.factorial : ℕ) : K)⁻¹ •
          (((t + 1 : ℕ) : K) • (coeff (t + 1) G * coeff (s - t) (G ^ n))) := by
        refine sum_congr rfl fun n _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', smul_add,
          smul_sum]
        simp [euler, ← Nat.cast_smul_eq_nsmul K]
    _ = ∑ t ∈ range (s + 1), ∑ n ∈ range (s + 1), ((n.factorial : ℕ) : K)⁻¹ •
          (((t + 1 : ℕ) : K) • (coeff (t + 1) G * coeff (s - t) (G ^ n))) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun t ht => ?_
        rw [mem_range] at ht
        rw [expCoeff, mul_sum, smul_sum, show s + 1 - 1 - t = s - t by omega,
          ← sum_subset (range_subset_range.2 (show s - t + 1 ≤ s + 1 by omega))]
        · refine sum_congr rfl fun n _ => ?_
          rw [mul_smul_comm, smul_comm]
        · intro n _ hn
          rw [mem_range, not_lt] at hn
          rw [coeff_pow_eq_zero_of_lt h0 (by omega), mul_zero, smul_zero, smul_zero]

end QuantumLoop
