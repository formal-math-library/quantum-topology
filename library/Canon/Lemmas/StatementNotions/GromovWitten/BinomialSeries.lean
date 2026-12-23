/-
The powers of the generalised binomial series.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The powers of the generalised binomial series

The power series `w` with `w = 1 + q w ^ s` is the generalised binomial series.  The coefficients of
its powers `w ^ r` are polynomials in `r`, known in closed form since Lagrange.  They are sums of
products of the coefficients of the logarithm of `w`.

## Main definitions

* `StatementNotions.GromovWitten.powerCoeff`: the coefficients of the powers.
* `StatementNotions.GromovWitten.logCoeff`: the coefficients of the logarithm.

## Main results

* `StatementNotions.GromovWitten.coeff_log_pow`: the powers of the logarithm.
* `StatementNotions.GromovWitten.sum_coeff_log_pow`: the coefficient of `q ^ d` in `w ^ (d (1 - s))`.
-/

open Finset Polynomial
open scoped Nat

noncomputable section

namespace StatementNotions.GromovWitten

variable {K : Type*} [Field K]

/-- The coefficient of `q ^ d` in the power `w ^ r` of the series `w = 1 + q w ^ s`, as a polynomial
in `r`: it is `r (r + d s - 1) ⋯ (r + d s - d + 1) / d!`. -/
def powerCoeff (s : K) : ℕ → K[X]
  | 0 => 1
  | d + 1 => X * (C ((d + 1)! : K)⁻¹ * ∏ i ∈ range d, (X + C ((d + 1) * s - (i + 1))))

/-- The power `w ^ r` is the sum of `w ^ (r - 1)` and `q w ^ (r - 1 + s)`. -/
theorem powerCoeff_succ [CharZero K] (s : K) (d : ℕ) : powerCoeff s (d + 1) =
    (powerCoeff s (d + 1)).comp (X - 1) + (powerCoeff s d).comp (X + C (s - 1)) := by
  rcases d with - | d
  · simp [powerCoeff]
  have hf : C ((d + 1)! : K)⁻¹ = C ((d + 2)! : K)⁻¹ * C ((d + 2 : ℕ) : K) := by
    have h : (d : K) + 1 + 1 ≠ 0 := by exact_mod_cast (d + 1).succ_ne_zero
    rw [← C_mul, Nat.factorial_succ (d + 1)]
    congr 1
    push_cast
    rw [mul_inv, mul_right_comm, show (d : K) + 2 = d + 1 + 1 by ring, inv_mul_cancel₀ h, one_mul]
  have e1 (i : ℕ) : (X - 1 + C (((d + 1 : ℕ) + 1) * s - (i + 1)) : K[X]) =
      X + C (((d + 1 : ℕ) + 1) * s - ((i + 1 : ℕ) + 1)) := by
    simp only [map_sub, map_add, map_mul, map_one, Nat.cast_add, Nat.cast_one]
    ring
  have e2 (i : ℕ) : (X + C (s - 1) + C ((d + 1) * s - (i + 1)) : K[X]) =
      X + C (((d + 1 : ℕ) + 1) * s - ((i + 1 : ℕ) + 1)) := by
    simp only [map_sub, map_add, map_mul, map_one, Nat.cast_add, Nat.cast_one]
    ring
  simp only [powerCoeff, mul_comp, X_comp, C_comp, Polynomial.prod_comp, add_comp, e1, e2]
  rw [prod_range_succ', prod_range_succ, hf]
  generalize ∏ i ∈ range d, (X + C (((d + 1 : ℕ) + 1) * s - ((i + 1 : ℕ) + 1)) : K[X]) = M
  simp only [map_sub, map_add, map_mul, map_one, Nat.cast_add, Nat.cast_one, map_natCast,
    Nat.cast_zero, map_zero, Nat.cast_ofNat, map_ofNat]
  ring

/-- A polynomial with a period is constant. -/
theorem eq_C_of_comp_sub_one [CharZero K] {p : K[X]} (h : p.comp (X - 1) = p) :
    p = C (p.eval 0) := by
  have hn (n : ℕ) : p.eval (n : K) = p.eval 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [← ih, ← h, eval_comp, h]
      simp
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := K))).mono ?_)
  rintro _ ⟨n, rfl⟩
  simp [hn]

/-- The coefficients of the logarithm of `w`. -/
def logCoeff (s : K) (d : ℕ) : K := (powerCoeff s d).coeff 1

theorem eval_zero_powerCoeff (s : K) (d : ℕ) :
    (powerCoeff s d).eval 0 = if d = 0 then 1 else 0 := by
  rcases d with - | d <;> simp [powerCoeff]

/-- The derivative of `w ^ r` by `r` is the product of `w ^ r` and the logarithm of `w`. -/
theorem derivative_powerCoeff [CharZero K] (s : K) (d : ℕ) : derivative (powerCoeff s (d + 1)) =
    ∑ p ∈ antidiagonal d, C (logCoeff s (p.1 + 1)) * powerCoeff s p.2 := by
  induction d with
  | zero => simp [powerCoeff, logCoeff]
  | succ d ih =>
    have h0 : (derivative (powerCoeff s (d + 2)) - ∑ p ∈ antidiagonal (d + 1),
        C (logCoeff s (p.1 + 1)) * powerCoeff s p.2).eval 0 = 0 := by
      rw [Finset.Nat.sum_antidiagonal_succ', eval_sub, eval_add, eval_finsetSum,
        sum_eq_zero fun p _ => by simp [eval_zero_powerCoeff], eval_mul, eval_zero_powerCoeff,
        if_pos rfl, ← coeff_zero_eq_eval_zero, coeff_derivative]
      simp [logCoeff]
    refine sub_eq_zero.1 ((eq_C_of_comp_sub_one ?_).trans (by rw [h0, C_0]))
    have h1 := congrArg derivative (powerCoeff_succ s (d + 1))
    rw [derivative_add, derivative_comp, derivative_comp, ih] at h1
    have h2 : ∑ p ∈ antidiagonal (d + 1), C (logCoeff s (p.1 + 1)) * powerCoeff s p.2 =
        (∑ p ∈ antidiagonal (d + 1), C (logCoeff s (p.1 + 1)) * powerCoeff s p.2).comp (X - 1) +
        (∑ p ∈ antidiagonal d, C (logCoeff s (p.1 + 1)) * powerCoeff s p.2).comp
          (X + C (s - 1)) := by
      simp only [Polynomial.sum_comp, mul_comp, C_comp]
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ',
        sum_congr rfl fun p _ => congrArg (C (logCoeff s (p.1 + 1)) * ·) (powerCoeff_succ s p.2)]
      simp only [mul_add, sum_add_distrib, powerCoeff, one_comp, add_assoc]
    have h3 : derivative (X - 1 : K[X]) = 1 := by simp
    have h4 : derivative (X + C (s - 1)) = 1 := by simp
    rw [h3, h4, one_mul, one_mul] at h1
    rw [sub_comp]
    linear_combination h2 - h1

/-- **The powers of the logarithm of `w`** are the coefficients of the powers of `w`. -/
theorem coeff_log_pow [CharZero K] (s : K) (n d : ℕ) :
    PowerSeries.coeff d (PowerSeries.mk (logCoeff s) ^ n) = n ! * (powerCoeff s d).coeff n := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, coeff_zero_eq_eval_zero, eval_zero_powerCoeff]
    simp
  | succ n ih =>
    have h0 : logCoeff s 0 = 0 := by simp [logCoeff, powerCoeff, coeff_one]
    rw [pow_succ', PowerSeries.coeff_mul]
    simp only [ih, PowerSeries.coeff_mk]
    rcases d with - | d
    · simp [h0, powerCoeff, coeff_one]
    have h := congrArg (fun p => (n ! : K) * coeff p n) (derivative_powerCoeff s d)
    simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul, mul_sum] at h
    rw [Finset.Nat.sum_antidiagonal_succ, h0, zero_mul, zero_add, Nat.factorial_succ]
    push_cast
    rw [sum_congr rfl fun p _ => mul_left_comm _ _ _, ← h]
    ring

/-- The coefficients of the logarithm of `w`, written out. -/
theorem logCoeff_succ (s : K) (d : ℕ) :
    logCoeff s (d + 1) = ((d + 1)! : K)⁻¹ * ∏ i ∈ range d, ((d + 1) * s - (i + 1)) := by
  rw [logCoeff, powerCoeff, coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul, eval_C, eval_prod]
  simp

/-- **The coefficient of `q ^ d` in the power `w ^ (d (1 - s))`**, by the powers of the logarithm of
`w`. -/
theorem sum_coeff_log_pow [CharZero K] (s : K) {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ range d, ((1 - s) * d) ^ n / (n + 1)! *
      PowerSeries.coeff d (PowerSeries.mk (logCoeff s) ^ (n + 1)) = (d : K)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hf (n : ℕ) : (n ! : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hdeg : (C ((d + 1)! : K)⁻¹ * ∏ i ∈ range d, (X + C ((d + 1) * s - (i + 1)))).natDegree <
      d + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_))
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]
  have h (n : ℕ) : ((1 - s) * (d + 1 : ℕ)) ^ n / (n + 1)! *
      PowerSeries.coeff (d + 1) (PowerSeries.mk (logCoeff s) ^ (n + 1)) =
        (C ((d + 1)! : K)⁻¹ * ∏ i ∈ range d, (X + C ((d + 1) * s - (i + 1)))).coeff n *
          ((1 - s) * (d + 1 : ℕ)) ^ n := by
    have := hf (n + 1)
    rw [coeff_log_pow, powerCoeff, coeff_X_mul]
    field_simp
  have hp : ∏ i ∈ range d, ((d : K) - i) = d ! := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect, Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show d - 1 - i = d - (i + 1) by omega, Nat.cast_sub (by omega), sub_sub_cancel]
  rw [sum_congr rfl fun n _ => h n, ← eval_eq_sum_range' hdeg, eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [prod_congr (g := fun i : ℕ => (d : K) - i) rfl fun i _ => by push_cast; ring, hp,
    Nat.factorial_succ]
  have := hf d
  push_cast
  field_simp

/-- The coefficients of a power of the logarithm of `w` as sums of products. -/
theorem coeff_log_pow_eq_sum (s : K) {n d : ℕ} (h : n < d) :
    PowerSeries.coeff d (PowerSeries.mk (logCoeff s) ^ (n + 1)) =
      ∑ k ∈ finsuppAntidiag (univ : Finset (Fin (n + 1))) (d - (n + 1)),
        ∏ i, logCoeff s (k i + 1) := by
  have hX : PowerSeries.mk (logCoeff s) =
      PowerSeries.X * PowerSeries.mk fun d => logCoeff s (d + 1) := by
    ext d
    rcases d with - | d
    · simp [logCoeff, powerCoeff, coeff_one]
    · simp [PowerSeries.coeff_succ_X_mul]
  have hp (p : PowerSeries K) : p ^ (n + 1) = ∏ _i : Fin (n + 1), p := by simp
  rw [hX, mul_pow, PowerSeries.coeff_X_pow_mul', if_pos (Nat.succ_le_of_lt h), hp,
    PowerSeries.coeff_prod]
  simp

end StatementNotions.GromovWitten
