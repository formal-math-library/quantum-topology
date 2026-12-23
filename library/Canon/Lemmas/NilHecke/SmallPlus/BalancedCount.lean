import Canon.Lemmas.NilHecke.SmallPlus.RootArith
import Canon.Lemmas.NilHecke.Staircase
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The class of the balanced staircase

With variables of degree `2` the staircase monomials in `n` variables count to `q ^ (n choose 2)`
times `[n]!`. The quantum factorial is unchanged by `q ↦ q⁻¹`.
-/

open Finset LaurentPolynomial

namespace NilHecke.SmallPlus

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- `[m]` is symmetric in `q` and `q⁻¹`. -/
theorem symInt_inv (m : ℕ) : symInt q⁻¹ m = symInt q m := by
  rw [symInt, symInt, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [inv_zpow, ← zpow_neg, Nat.cast_sub (show i ≤ m - 1 by omega),
    Nat.cast_sub (show 1 ≤ m by omega)]
  congr 2
  push_cast
  ring

/-- `[n]!` is symmetric in `q` and `q⁻¹`. -/
theorem symFact_inv (n : ℕ) : symFact q⁻¹ n = symFact q n :=
  prod_congr rfl fun _ _ => symInt_inv _

/-- `1 + q² + ⋯ + q ^ (2 (m - 1)) = q ^ (m - 1) [m]`. -/
theorem geom_sum_sq_eq (m : ℕ) :
    ∑ i ∈ range m, ((q : R) ^ 2) ^ i = ((q ^ (m - 1) : Rˣ) : R) * symInt q m := by
  rw [← symInt_inv, symInt, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_zpow, ← zpow_neg,
    ← zpow_natCast, ← zpow_natCast, ← zpow_add, Nat.cast_sub (show 1 ≤ m by omega)]
  congr 2
  push_cast
  ring

/-- `(1) (1 + q²) ⋯ (1 + ⋯ + q ^ (2 (n - 1))) = q ^ (n choose 2) [n]!`. -/
theorem prod_geom_sum_sq (n : ℕ) :
    ∏ j ∈ range n, ∑ i ∈ range (j + 1), ((q : R) ^ 2) ^ i =
      ((q ^ n.choose 2 : Rˣ) : R) * symFact q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, geom_sum_sq_eq, symFact_succ, Nat.choose_succ_succ n 1,
      Nat.choose_one_right, pow_add, Units.val_mul, Nat.add_sub_cancel]
    ring

/-- The degree count of the staircase monomials in `n + 1` variables of degree `2`. -/
theorem sum_pow_degree_staircase (n : ℕ) :
    ∑ b, ((q : R) ^ 2) ^ (MvPolynomial.staircaseExponent n b).degree =
      ((q ^ (n + 1).choose 2 : Rˣ) : R) * symFact q (n + 1) := by
  rw [MvPolynomial.sum_pow_degree_staircase,
    Fin.prod_univ_eq_prod_range (fun k => ∑ j ∈ range (n + 1 - k), ((q : R) ^ 2) ^ j),
    ← prod_range_reflect, ← prod_geom_sum_sq]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n + 1 - (n + 1 - 1 - j) = j + 1 by omega]

variable (φ : ℤ[T;T⁻¹] →+* R) (hφ : φ (T 1) = q)

/-- The balancing shifts of the two blocks differ from that of all variables by `n m`. -/
theorem choose_two_add (n m : ℕ) : (n + m).choose 2 = n.choose 2 + m.choose 2 + n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.choose_succ_succ (n + m) 1, Nat.choose_succ_succ m 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

end NilHecke.SmallPlus
