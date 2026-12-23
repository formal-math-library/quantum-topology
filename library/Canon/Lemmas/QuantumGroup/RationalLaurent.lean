/-
Rational functions that are not Laurent polynomials with coefficients in the ground field.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Complex.Basic

/-!
# Elements of `F(v)` outside `F[v, v⁻¹]`

Specialising the variable to a unit `ζ` of an `F`-algebra with `ζ + ζ⁻¹ = 0`, as the complex
number `i` for `F = ℚ`:

* `QuantumGroup.genericParameter_zpow_eq_one`: the variable `v` of `F(v)` is not a root of
  unity;
* `QuantumGroup.genericParameter_add_inv_ne_zero`: `v + v⁻¹ ≠ 0` in `F(v)`;
* `QuantumGroup.inv_add_inv_notMem_laurentSubalgebra`: `(v + v⁻¹)⁻¹ ∉ F[v, v⁻¹]`;
* `QuantumGroup.ratio_notMem_laurentSubalgebra`: `(v² + v⁻²) / (v + v⁻¹) ∉ F[v, v⁻¹]` when
  `2 ≠ 0`;
* `QuantumGroup.mem_bot_laurentSubalgebra_iff`: the bottom subalgebra of `F(v)` over
  `R₀[v, v⁻¹]` is `R₀[v, v⁻¹]`;
* `QuantumGroup.complexIUnit`: the complex number `i` as a unit, with `i + i⁻¹ = 0`.
-/

namespace QuantumGroup

section Field

variable (F : Type*) [Field F]

/-- The generic parameter of `F(v)` is not a root of unity. -/
theorem genericParameter_zpow_eq_one (n : ℤ) (h : genericParameter F ^ n = 1) : n = 0 :=
  ratFuncX_zpow_eq_one n h

/-- In `F(v)` the element `v + v⁻¹` is not zero. -/
theorem genericParameter_add_inv_ne_zero :
    ((genericParameter F : (RatFunc F)ˣ) : RatFunc F) +
      (((genericParameter F)⁻¹ : (RatFunc F)ˣ) : RatFunc F) ≠ 0 := by
  rw [← qInt_two]
  exact qInt_ne_zero _ (genericParameter_zpow_eq_one F) (by norm_num)

variable {B : Type*} [CommRing B] [Algebra F B]

/-- A unit `ζ` with `ζ + ζ⁻¹ = 0` is a zero of the Laurent polynomial `T + T⁻¹`. -/
theorem laurentAEval_add_inv_eq_zero (ζ : Bˣ) (hζ : (ζ : B) + ((ζ⁻¹ : Bˣ) : B) = 0) :
    laurentAEval (R₀ := F) ζ (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) = 0 := by
  rw [map_add, laurentAEval_T, laurentAEval_T, zpow_one, zpow_neg, zpow_one]
  exact hζ

/-- The ring `F[v, v⁻¹]` does not contain `(v + v⁻¹)⁻¹`, if some non-zero algebra over `F` has
a unit `ζ` with `ζ + ζ⁻¹ = 0`: specialise `v` to `ζ`. -/
theorem inv_add_inv_notMem_laurentSubalgebra [Nontrivial B] (ζ : Bˣ)
    (hζ : (ζ : B) + ((ζ⁻¹ : Bˣ) : B) = 0) :
    (((genericParameter F : (RatFunc F)ˣ) : RatFunc F) +
      (((genericParameter F)⁻¹ : (RatFunc F)ˣ) : RatFunc F))⁻¹ ∉ laurentSubalgebra F F := by
  refine not_mem_adjoin_unit (genericParameter F) RatFunc.transcendental_X ζ
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) 1 (laurentAEval_add_inv_eq_zero F ζ hζ)
    ?_ ?_
  · rw [map_one]
    exact one_ne_zero
  · rw [map_add, laurentAEval_T, laurentAEval_T, map_one, zpow_one, zpow_neg, zpow_one]
    exact mul_inv_cancel₀ (genericParameter_add_inv_ne_zero F)

/-- The ring `F[v, v⁻¹]` does not contain `(v² + v⁻²) / (v + v⁻¹)`, if some algebra over `F` in
which `2 ≠ 0` has a unit `ζ` with `ζ + ζ⁻¹ = 0`: at `v = ζ` the denominator vanishes and
`v² + v⁻² = -2`. -/
theorem ratio_notMem_laurentSubalgebra (ζ : Bˣ) (hζ : (ζ : B) + ((ζ⁻¹ : Bˣ) : B) = 0)
    (h2 : (2 : B) ≠ 0) :
    (((genericParameter F : (RatFunc F)ˣ) : RatFunc F) +
        (((genericParameter F)⁻¹ : (RatFunc F)ˣ) : RatFunc F))⁻¹ *
      (((genericParameter F ^ 2 : (RatFunc F)ˣ) : RatFunc F) +
        (((genericParameter F ^ 2)⁻¹ : (RatFunc F)ˣ) : RatFunc F)) ∉ laurentSubalgebra F F := by
  refine not_mem_adjoin_unit (genericParameter F) RatFunc.transcendental_X ζ
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
    (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) (laurentAEval_add_inv_eq_zero F ζ hζ)
    ?_ ?_
  · rw [map_add, laurentAEval_T, laurentAEval_T, zpow_neg, zpow_ofNat]
    have hinv : ((ζ⁻¹ : Bˣ) : B) = -(ζ : B) := by linear_combination hζ
    have h1 : (ζ : B) * (ζ : B) = -1 := by
      have h := ζ.mul_inv
      rw [hinv] at h
      linear_combination -h
    have hsq : ((ζ ^ 2 : Bˣ) : B) = -1 := by
      rw [Units.val_pow_eq_pow_val, pow_two, h1]
    have hsq' : (((ζ ^ 2)⁻¹ : Bˣ) : B) = -1 := by
      have h := (ζ ^ 2).mul_inv
      rw [hsq] at h
      linear_combination -h
    rw [hsq, hsq']
    intro h
    apply h2
    linear_combination -h
  · rw [map_add, laurentAEval_T, laurentAEval_T, map_add, laurentAEval_T, laurentAEval_T,
      zpow_one, zpow_neg, zpow_one, zpow_neg, zpow_ofNat, mul_inv_cancel_left₀
        (genericParameter_add_inv_ne_zero F)]

end Field

/-- An element of `F(v)` lies in the bottom subalgebra over `R₀[v, v⁻¹]` exactly when it lies in
`R₀[v, v⁻¹]`. -/
theorem mem_bot_laurentSubalgebra_iff (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F]
    [FaithfulSMul R₀ F] (x : RatFunc F) :
    x ∈ (⊥ : Subalgebra (laurentSubalgebra R₀ F) (RatFunc F)) ↔ x ∈ laurentSubalgebra R₀ F :=
  mem_bot_subalgebra_iff _ x

/-- The complex number `i` as a unit. -/
noncomputable def complexIUnit : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

/-- `i + i⁻¹ = 0`. -/
theorem complexIUnit_add_inv : (complexIUnit : ℂ) + ((complexIUnit⁻¹ : ℂˣ) : ℂ) = 0 := by
  rw [Units.val_inv_eq_inv_val]
  simp [complexIUnit, Complex.inv_I]

end QuantumGroup
