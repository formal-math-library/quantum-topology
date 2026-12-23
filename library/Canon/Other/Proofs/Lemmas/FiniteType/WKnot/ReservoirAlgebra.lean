import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Exponential reservoirs in an algebra

For elements `a`, `b`, `c` of a rational algebra with `[a, b] = 0` and `[a + b, c] = 0` the
products of the three exponential series are equal in the orders that the third move compares.
-/

namespace Canon.FiniteType.WKnot

open PowerSeries Finset Nat

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The series whose coefficient of degree `n` is `x ^ n / n!`. -/
noncomputable def expSeries (x : R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n ! : ℚ))⁻¹ • x ^ n

theorem coeff_expSeries (x : R) (n : ℕ) : coeff n (expSeries x) = ((n ! : ℚ))⁻¹ • x ^ n :=
  coeff_mk _ _

theorem expSeries_zero : expSeries (0 : R) = 1 := by
  ext n
  rw [coeff_expSeries, coeff_one]
  split_ifs with h
  · simp [h]
  · simp [zero_pow h]

theorem expSeries_add {x y : R} (h : Commute x y) :
    expSeries (x + y) = expSeries x * expSeries y := by
  ext n
  simp only [coeff_mul, coeff_expSeries, h.add_pow' n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [← hp, Nat.cast_add_choose ℚ]
  have h₁ : ((p.1 ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h₂ : ((p.2 ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have h₃ : (((p.1 + p.2) ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (p.1 + p.2).factorial_ne_zero
  field_simp

theorem expSeries_commute {x y : R} (h : Commute x y) :
    Commute (expSeries x) (expSeries y) := by
  show _ * _ = _ * _
  rw [← expSeries_add h, ← expSeries_add h.symm, add_comm]

variable {a b c : R}

/-- Both arrows at the bottom and middle precede, or both follow, the third one. -/
theorem expSeries_braid (hab : Commute a b) (habc : Commute (a + b) c) (s t : ℚ) :
    expSeries (s • a) * expSeries (s • b) * expSeries (t • c) =
      expSeries (t • c) * expSeries (s • a) * expSeries (s • b) := by
  rw [mul_assoc (expSeries (t • c)), ← expSeries_add ((hab.smul_left s).smul_right s), ← smul_add]
  exact (expSeries_commute ((habc.smul_left s).smul_right t)).eq

/-- One arrow precedes the third one and the other, of opposite sign, follows it. -/
theorem expSeries_cyclic (hab : Commute a b) (habc : Commute (a + b) c) (s : ℚ) :
    expSeries (s • a) * expSeries (s • c) * expSeries ((-s) • b) =
      expSeries ((-s) • b) * expSeries (s • c) * expSeries (s • a) := by
  have h : expSeries (s • b) * (expSeries (s • a) * expSeries (s • c)) =
      expSeries (s • c) * expSeries (s • a) * expSeries (s • b) := by
    rw [← expSeries_braid hab habc s s, ← mul_assoc,
      (expSeries_commute ((hab.smul_left s).smul_right s)).eq]
  have inv : expSeries ((-s) • b) * expSeries (s • b) = 1 := by
    rw [← expSeries_add (((Commute.refl b).smul_left (-s)).smul_right s), ← add_smul,
      neg_add_cancel, zero_smul, expSeries_zero]
  have inv' : expSeries (s • b) * expSeries ((-s) • b) = 1 := by
    rw [← expSeries_add (((Commute.refl b).smul_left s).smul_right (-s)), ← add_smul,
      add_neg_cancel, zero_smul, expSeries_zero]
  calc expSeries (s • a) * expSeries (s • c) * expSeries ((-s) • b)
      = expSeries ((-s) • b) * (expSeries (s • b) * (expSeries (s • a) * expSeries (s • c))) *
          expSeries ((-s) • b) := by rw [← mul_assoc (expSeries ((-s) • b)), inv, one_mul]
    _ = expSeries ((-s) • b) * expSeries (s • c) * expSeries (s • a) := by
        rw [h]; simp only [mul_assoc]; rw [inv', mul_one]

theorem coeff_expSeries_mul_three (s t u : ℚ) (x y z : R) (n : ℕ) :
    coeff n (expSeries (s • x) * expSeries (t • y) * expSeries (u • z)) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1,
        (s ^ q.1 / q.1 ! * (t ^ q.2 / q.2 !) * (u ^ p.2 / p.2 !)) •
          (x ^ q.1 * y ^ q.2 * z ^ p.2) := by
  simp only [coeff_mul, coeff_expSeries, Finset.sum_mul, smul_pow, smul_smul, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  ring

end Canon.FiniteType.WKnot
