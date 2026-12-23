/-
The functional equations of the two q-exponential series.
-/
import Canon.Published3.QuantumGroup.QExponentialSeries
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

/-!
# The two `q`-exponential series

## Main results

* `Published3.geomSum_mul_coeff_qExpSeries`: the recursion of the coefficients.
* `Published3.qExpSeries_mul_secondQExpSeries`: `e_q(x) E_q(-x) = 1`.
* `Published3.coeff_qExpSeries_mul_qFactorial`: the coefficients at the base `v⁻²` in terms of the
  quantum factorials `[m]_v!`.
-/

namespace Published3

open Finset PowerSeries

variable {R : Type*} [CommRing R] {q : R}

/-- The coefficients are the inverses of the `q`-factorials. -/
theorem coeff_qExpSeries_mul (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) (m : ℕ) :
    coeff m (qExpSeries q) * ∏ j ∈ range m, ∑ l ∈ range (j + 1), q ^ l = 1 := by
  rw [qExpSeries, coeff_mk, Ring.inverse_mul_cancel]
  exact IsUnit.prod_iff.2 fun j _ => hq j

/-- The recursion of the coefficients. -/
theorem geomSum_mul_coeff_qExpSeries (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) (m : ℕ) :
    (∑ l ∈ range (m + 1), q ^ l) * coeff (m + 1) (qExpSeries q) = coeff m (qExpSeries q) := by
  have h0 := coeff_qExpSeries_mul hq m
  have h1 := coeff_qExpSeries_mul hq (m + 1)
  rw [prod_range_succ] at h1
  linear_combination coeff m (qExpSeries q) * h1 -
    (∑ l ∈ range (m + 1), q ^ l) * coeff (m + 1) (qExpSeries q) * h0

/-- The coefficients of `E_q(-x)`. -/
theorem coeff_evalNegHom_secondQExpSeries (m : ℕ) :
    coeff m (evalNegHom (secondQExpSeries q)) =
      (-1) ^ m * q ^ m.choose 2 * coeff m (qExpSeries q) := by
  rw [evalNegHom, coeff_rescale, secondQExpSeries, coeff_mk, mul_assoc]

/-- The recursion of the coefficients of `E_q(-x)`. -/
theorem geomSum_mul_coeff_secondQExpSeries (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) (m : ℕ) :
    (∑ l ∈ range (m + 1), q ^ l) * coeff (m + 1) (evalNegHom (secondQExpSeries q)) =
      -(q ^ m * coeff m (evalNegHom (secondQExpSeries q))) := by
  rw [coeff_evalNegHom_secondQExpSeries, coeff_evalNegHom_secondQExpSeries,
    ← geomSum_mul_coeff_qExpSeries hq m, Nat.choose_succ_succ' m 1, Nat.choose_one_right, pow_add,
    pow_succ]
  ring

/-- The `q`-exponential series `e_q(x)` and `E_q(-x)` are inverse to each other. -/
theorem qExpSeries_mul_secondQExpSeries (hq : ∀ j, IsUnit (∑ l ∈ range (j + 1), q ^ l)) :
    qExpSeries q * evalNegHom (secondQExpSeries q) = 1 := by
  set e := qExpSeries q
  set c := evalNegHom (secondQExpSeries q)
  have hrec : ∀ n, (∑ l ∈ range (n + 1), q ^ l) * coeff (n + 1) (e * c) =
      (1 - q ^ n) * coeff n (e * c) := fun n => by
    have hsplit : ∀ p ∈ antidiagonal (n + 1),
        (∑ l ∈ range (n + 1), q ^ l) * (coeff p.1 e * coeff p.2 c) =
          (∑ l ∈ range p.1, q ^ l) * coeff p.1 e * coeff p.2 c +
            q ^ p.1 * coeff p.1 e * ((∑ l ∈ range p.2, q ^ l) * coeff p.2 c) := fun p hp => by
      rw [← mem_antidiagonal.1 hp, sum_range_add]
      simp only [pow_add, ← mul_sum]
      ring
    rw [coeff_mul, mul_sum, sum_congr rfl hsplit, sum_add_distrib, Nat.sum_antidiagonal_succ,
      Nat.sum_antidiagonal_succ', coeff_mul, mul_sum]
    simp only [range_zero, sum_empty, zero_mul, mul_zero, zero_add]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [geomSum_mul_coeff_qExpSeries hq, geomSum_mul_coeff_secondQExpSeries hq,
      ← mem_antidiagonal.1 hp, pow_add]
    ring
  refine PowerSeries.ext fun n => ?_
  induction n with
  | zero =>
    have h0 : coeff 0 e = 1 := by simp [e, qExpSeries]
    have h1 : coeff 0 c = 1 := by simp [c, coeff_evalNegHom_secondQExpSeries, h0, e]
    simp [coeff_mul, h0, h1]
  | succ n ih =>
    refine (hq n).mul_left_cancel ?_
    rw [hrec, ih, coeff_one, coeff_one, if_neg n.succ_ne_zero, mul_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, sub_self, zero_mul]
    · rw [if_neg hn, mul_zero]

/-- The `q`-integer at the base `v⁻²` in terms of the balanced quantum integer. -/
theorem geomSum_inv_sq (v : Rˣ) (j : ℕ) :
    ∑ l ∈ range (j + 1), (((v ^ 2)⁻¹ : Rˣ) : R) ^ l =
      ((v ^ (-(j : ℤ)) : Rˣ) : R) * QuantumGroup.qInt v ((j : ℤ) + 1) := by
  have h : ((j : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have h' : ((j : ℤ) + 1).natAbs = j + 1 := by omega
  rw [QuantumGroup.qInt, h, h', Int.cast_one, one_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_add, inv_pow, ← pow_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_neg]
  congr 1
  push_cast
  ring

/-- The `q`-factorial at the base `v⁻²` in terms of the quantum factorial `[m]_v!`. -/
theorem prod_geomSum_inv_sq (v : Rˣ) (m : ℕ) :
    ∏ j ∈ range m, ∑ l ∈ range (j + 1), (((v ^ 2)⁻¹ : Rˣ) : R) ^ l =
      (((v ^ m.choose 2)⁻¹ : Rˣ) : R) * QuantumGroup.qFactorial v m := by
  induction m with
  | zero => simp [QuantumGroup.qFactorial]
  | succ m ih =>
    rw [prod_range_succ, ih, geomSum_inv_sq, QuantumGroup.qFactorial, QuantumGroup.qFactorial,
      prod_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, pow_add, mul_inv,
      zpow_neg, zpow_natCast, Units.val_mul]
    ring

/-- The coefficients at the base `v⁻²` in terms of the quantum factorials `[m]_v!`. -/
theorem coeff_qExpSeries_mul_qFactorial (v : Rˣ) (m : ℕ)
    (h : IsUnit (QuantumGroup.qFactorial v m)) :
    coeff m (qExpSeries (((v ^ 2)⁻¹ : Rˣ) : R)) * QuantumGroup.qFactorial v m =
      (v : R) ^ m.choose 2 := by
  have h1 : IsUnit ((((v ^ m.choose 2)⁻¹ : Rˣ) : R) * QuantumGroup.qFactorial v m) :=
    (Units.isUnit _).mul h
  have h2 := Ring.inverse_mul_cancel _ h1
  rw [qExpSeries, coeff_mk, prod_geomSum_inv_sq]
  have h3 : (v : R) ^ m.choose 2 * (((v ^ m.choose 2)⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
  linear_combination (v : R) ^ m.choose 2 * h2 - Ring.inverse
    ((((v ^ m.choose 2)⁻¹ : Rˣ) : R) * QuantumGroup.qFactorial v m) *
      QuantumGroup.qFactorial v m * h3

end Published3
