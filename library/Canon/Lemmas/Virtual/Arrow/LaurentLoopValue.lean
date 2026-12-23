/-
The variable `A` of polynomials with Laurent coefficients, as a unit.
-/
import Canon.Lemmas.Virtual.Arrow.LocalState
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# `A` and `-A ^ 2 - A ^ (-2)` in polynomials with Laurent coefficients

* `Virtual.Arrow.laurentUnit`: `A` as a unit of `MvPolynomial σ ℤ[T;T⁻¹]`.
* `Virtual.Arrow.loopValue_laurentUnit`, `Virtual.Arrow.isLeftRegular_loopValue`: the value of a
  loop, which is not a zero divisor.
-/

open LaurentPolynomial

namespace Virtual.Arrow

variable {σ : Type*}

/-- `A` as a unit of the polynomials in `σ` with coefficients in `ℤ[A, A⁻¹]`. -/
noncomputable def laurentUnit : (MvPolynomial σ ℤ[T;T⁻¹])ˣ :=
  Units.map ((MvPolynomial.C : ℤ[T;T⁻¹] →+* MvPolynomial σ ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* _)
    (isUnit_T (R := ℤ) 1).unit

/-- The unit `T 1` to an integral power. -/
theorem isUnit_T_zpow (k : ℤ) :
    (((isUnit_T (R := ℤ) 1).unit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T k := by
  have key : ∀ m : ℕ, (((isUnit_T (R := ℤ) 1).unit ^ (m : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T m :=
    fun m => by rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_one]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact key m
  · rw [zpow_neg]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [key, ← T_add, add_neg_cancel, T_zero]

/-- An integral power of `A`. -/
theorem coe_laurentUnit_zpow (k : ℤ) :
    ((laurentUnit ^ k : (MvPolynomial σ ℤ[T;T⁻¹])ˣ) : MvPolynomial σ ℤ[T;T⁻¹]) =
      MvPolynomial.C (T k) := by
  rw [laurentUnit, ← map_zpow, Units.coe_map, isUnit_T_zpow]
  rfl

/-- The value of a loop at `A`. -/
theorem loopValue_laurentUnit :
    loopValue (laurentUnit (σ := σ)) = MvPolynomial.C (-T 2 - T (-2) : ℤ[T;T⁻¹]) := by
  rw [loopValue, coe_laurentUnit_zpow, coe_laurentUnit_zpow, map_sub, map_neg]

/-- `-A ^ 2 - A ^ (-2)` is not zero. -/
theorem loopValue_coeff_ne_zero : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 2) h
  simp at h2

/-- The value of a loop is not a zero divisor. -/
theorem isLeftRegular_loopValue :
    IsLeftRegular (loopValue (laurentUnit (σ := σ))) := by
  rw [loopValue_laurentUnit]
  exact (IsRegular.of_ne_zero fun h =>
    loopValue_coeff_ne_zero (MvPolynomial.C_eq_zero.1 h)).left

/-- The constant factor of a first move. -/
theorem neg_laurentUnit_zpow (k : ℤ) :
    -((laurentUnit ^ k : (MvPolynomial σ ℤ[T;T⁻¹])ˣ) : MvPolynomial σ ℤ[T;T⁻¹]) =
      MvPolynomial.C (-T k) := by
  rw [coe_laurentUnit_zpow, map_neg]

end Virtual.Arrow
