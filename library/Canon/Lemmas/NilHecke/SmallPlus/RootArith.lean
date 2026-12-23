import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Quantum integers over a ring where `Φ_p (q²) = 0`

Let `R` be a commutative ring with a unit `q` such that `∑ i < p, q ^ (2 i) = 0`, as in the ring
`O_p = ℤ[q, q⁻¹] / (1 + q² + ⋯ + q ^ (2 (p - 1)))` of Khovanov and Qi. The ring need not be a
domain. Nevertheless `[m]` is a unit for `m` prime to `p`, and `[p]` is zero.
-/

namespace NilHecke.SmallPlus

open Finset

variable {R : Type*} [CommRing R]

section Geometric

variable {Q : R} {p : ℕ}

/-- A root of `1 + Q + ⋯ + Q ^ (p - 1)` has `p`-th power one. -/
theorem pow_eq_one_of_geom_sum (hQ : ∑ i ∈ range p, Q ^ i = 0) : Q ^ p = 1 := by
  have h := geom_sum_mul Q p
  rwa [hQ, zero_mul, eq_comm, sub_eq_zero] at h

/-- The geometric sums of such a root have period `p`. -/
theorem geom_sum_mod (hQ : ∑ i ∈ range p, Q ^ i = 0) (m : ℕ) :
    ∑ i ∈ range m, Q ^ i = ∑ i ∈ range (m % p), Q ^ i := by
  have key : ∀ k r : ℕ, ∑ i ∈ range (p * k + r), Q ^ i = ∑ i ∈ range r, Q ^ i := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show p * (k + 1) + r = p + (p * k + r) by ring, sum_range_add, hQ, zero_add, ← ih]
      simp [pow_add, pow_eq_one_of_geom_sum hQ]
  conv_lhs => rw [← Nat.div_add_mod m p]
  exact key _ _

/-- A geometric sum of `m n` terms factors. -/
theorem geom_sum_mul_range (Q : R) (m n : ℕ) :
    ∑ i ∈ range (m * n), Q ^ i = (∑ i ∈ range m, Q ^ i) * ∑ j ∈ range n, (Q ^ m) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, mul_add, ih, sum_mul _ _ ((Q ^ m) ^ n)]
    simp only [← pow_mul, pow_add, mul_comm (Q ^ (m * n))]

/-- The sum `1 + Q + ⋯ + Q ^ (m - 1)` is a unit for `m` prime to the prime `p`. -/
theorem isUnit_geom_sum (hp : p.Prime) (hQ : ∑ i ∈ range p, Q ^ i = 0) {m : ℕ}
    (hm : ¬ p ∣ m) : IsUnit (∑ i ∈ range m, Q ^ i) := by
  obtain ⟨n, -, hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)) hp.one_lt
  refine .of_mul_eq_one (∑ j ∈ range n, (Q ^ m) ^ j) ?_
  rw [← geom_sum_mul_range, geom_sum_mod hQ, hn, sum_range_one, pow_zero]

end Geometric

/-- The symmetric quantum integer `[m] = q^(m-1) + q^(m-3) + ⋯ + q^(1-m)`. -/
def symInt (q : Rˣ) (m : ℕ) : R :=
  ∑ i ∈ range m, ((q ^ ((m : ℤ) - 1 - 2 * i) : Rˣ) : R)

/-- The quantum factorial `[n]! = [1] ⋯ [n]`. -/
def symFact (q : Rˣ) (n : ℕ) : R :=
  ∏ j ∈ range n, symInt q (j + 1)

variable {q : Rˣ} {p : ℕ}

/-- `[0] = 0`. -/
@[simp] theorem symInt_zero : symInt q 0 = 0 := by simp [symInt]

/-- `[1] = 1`. -/
@[simp] theorem symInt_one : symInt q 1 = 1 := by simp [symInt]

/-- `[a + b] = q^b [a] + q^(-a) [b]`. -/
theorem symInt_add (a b : ℕ) : symInt q (a + b) =
    ((q ^ (b : ℤ) : Rˣ) : R) * symInt q a + ((q ^ (-(a : ℤ)) : Rˣ) : R) * symInt q b := by
  simp only [symInt, sum_range_add, mul_sum, ← Units.val_mul, ← zpow_add]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> congr 2 <;> push_cast <;> ring

/-- `[m]` is a power of `q` times `1 + q⁻² + ⋯ + q^(-2 (m - 1))`. -/
theorem symInt_eq_mul_geom_sum (m : ℕ) : symInt q m =
    ((q ^ ((m : ℤ) - 1) : Rˣ) : R) * ∑ i ∈ range m, (((q⁻¹ ^ 2 : Rˣ)) : R) ^ i := by
  rw [symInt, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  rfl

/-- If `q²` is a root of `1 + X + ⋯ + X ^ (p - 1)`, so is `q⁻²`. -/
theorem geom_sum_inv_sq_eq_zero (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) :
    ∑ i ∈ range p, (((q⁻¹ ^ 2 : Rˣ)) : R) ^ i = 0 := by
  rw [← sum_range_reflect]
  refine (Units.mul_right_eq_zero ((q ^ 2) ^ (p - 1))).1 ?_
  rw [mul_sum, ← hq]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul]
  congr 1
  rw [← Nat.sub_add_cancel (show i ≤ p - 1 by omega), pow_add, Nat.sub_add_cancel
    (show i ≤ p - 1 by omega), mul_right_comm, ← mul_pow, ← mul_pow, mul_inv_cancel, one_pow,
    one_pow, one_mul]

/-- `[p] = 0`. -/
theorem symInt_prime_eq_zero (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) : symInt q p = 0 := by
  rw [symInt_eq_mul_geom_sum, geom_sum_inv_sq_eq_zero hq, mul_zero]

/-- `[m]` is a unit for `m` prime to `p`. -/
theorem isUnit_symInt (hp : p.Prime) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) {m : ℕ}
    (hm : ¬ p ∣ m) : IsUnit (symInt q m) := by
  rw [symInt_eq_mul_geom_sum]
  exact (Units.isUnit _).mul (isUnit_geom_sum hp (geom_sum_inv_sq_eq_zero hq) hm)

/-- `[0]! = 1`. -/
@[simp] theorem symFact_zero : symFact q 0 = 1 := by simp [symFact]

/-- `[n + 1]! = [n]! [n + 1]`. -/
theorem symFact_succ (n : ℕ) : symFact q (n + 1) = symFact q n * symInt q (n + 1) :=
  prod_range_succ _ _

/-- `[n]!` is a unit for `n < p`. -/
theorem isUnit_symFact (hp : p.Prime) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) {n : ℕ}
    (hn : n < p) : IsUnit (symFact q n) :=
  IsUnit.prod_iff.2 fun j hj => isUnit_symInt hp hq
    (Nat.not_dvd_of_pos_of_lt j.succ_pos (by have := mem_range.1 hj; omega))

/-- `[n]! = 0` for `p ≤ n`. -/
theorem symFact_eq_zero (hp : 0 < p) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0) {n : ℕ}
    (hn : p ≤ n) : symFact q n = 0 :=
  prod_eq_zero (i := p - 1) (mem_range.2 (by omega))
    (by rw [Nat.sub_add_cancel hp]; exact symInt_prime_eq_zero hq)

/-- A number `c` with `c [a]! [b]! = [a + b]!` vanishes for `a, b < p ≤ a + b`. -/
theorem eq_zero_of_mul_symFact (hp : p.Prime) (hq : ∑ i ∈ range p, ((q : R) ^ 2) ^ i = 0)
    {a b : ℕ} (ha : a < p) (hb : b < p) (hab : p ≤ a + b) {c : R}
    (hc : c * symFact q a * symFact q b = symFact q (a + b)) : c = 0 := by
  rw [symFact_eq_zero hp.pos hq hab, (isUnit_symFact hp hq hb).mul_left_eq_zero,
    (isUnit_symFact hp hq ha).mul_left_eq_zero] at hc
  exact hc

end NilHecke.SmallPlus
