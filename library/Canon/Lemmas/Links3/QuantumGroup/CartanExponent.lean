/-
The coefficients of the exponent of the Cartan factor of the universal R-matrix.
-/
import Canon.Published3.QuantumGroup.CartanExponent
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumInvariant.WeightForm

/-!
# The coefficients of the exponent of the Cartan factor

## Main results

* `Published3.DrinfeldJimbo.cartanCoefficient_eq`: they are `d_i c_ij d_j` for the inverse `(c_ij)`
  of the symmetrized Cartan matrix.
* `Published3.DrinfeldJimbo.sum_cartanCoefficient_weight`: the exponent at two weights is their
  product in the invariant form.
* `Published3.DrinfeldJimbo.val_diagonalPart`: the Cartan factor is the exponential of the exponent.
-/

open Matrix QuantumGroup

namespace Published3.DrinfeldJimbo

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The Gram matrix of the coroots is the product of the symmetrized Cartan matrix and two diagonal
matrices. -/
theorem corootGram_eq : corootGram C =
    diagonal (fun i => ((C.d i : ℚ))⁻¹) * (Matrix.of fun i j => (C.pairing i j : ℚ)) *
      diagonal fun i => ((C.d i : ℚ))⁻¹ := by
  ext i j
  have h : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [mul_diagonal, diagonal_mul, corootGram, of_apply, of_apply, CartanDatum.pairing]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, div_eq_mul_inv]

/-- The inverse of a diagonal matrix of inverse symmetrizers. -/
theorem diagonal_inv_d : (diagonal fun i => ((C.d i : ℚ))⁻¹)⁻¹ = diagonal fun i => (C.d i : ℚ) := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne')

/-- The coefficients are `d_i c_ij d_j` for the inverse `(c_ij)` of the symmetrized Cartan matrix.
-/
theorem cartanCoefficient_eq (i j : I) : cartanCoefficient C i j =
    C.d i * (Matrix.of fun i j => (C.pairing i j : ℚ))⁻¹ i j * C.d j := by
  rw [cartanCoefficient, corootGram_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, diagonal_inv_d,
    diagonal_mul, mul_diagonal, mul_assoc]

/-- The coefficients are `d_i a'_ij` for the inverse `(a'_ij)` of the Cartan matrix. -/
theorem cartanCoefficient_eq_mul (i j : I) : cartanCoefficient C i j =
    C.d i * (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ i j := by
  have h : corootGram C =
      C.cartan.map (Int.cast : ℤ → ℚ) * diagonal fun i => ((C.d i : ℚ))⁻¹ := by
    ext i j
    rw [mul_diagonal, corootGram, of_apply, map_apply, div_eq_mul_inv]
  rw [cartanCoefficient, h, Matrix.mul_inv_rev, diagonal_inv_d, diagonal_mul]

/-- The exponent at two weights is their product in the form with `(α_i, α_j) = d_i a_ij`. -/
theorem sum_cartanCoefficient_weight (x y : I → ℤ) :
    ∑ i, ∑ j, cartanCoefficient C i j * (x i * y j) = C.scaledWeightForm x y / C.index := by
  have hA : (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ =
      (C.index : ℚ)⁻¹ • C.cartan.adjugate.map (Int.cast : ℤ → ℚ) := by
    have h1 := (Int.castRingHom ℚ).map_adjugate C.cartan
    have h2 := (Int.castRingHom ℚ).map_det C.cartan
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    exact congrArg₂ (fun a b => a⁻¹ • b) h2.symm h1.symm
  simp only [cartanCoefficient_eq_mul, hA, Matrix.smul_apply, map_apply, smul_eq_mul,
    CartanDatum.scaledWeightForm, dotProduct, mulVec, diagonal_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : PowerSeries k)

/-- The Cartan factor is the exponential of `t h` times the exponent. -/
theorem val_diagonalPart (hC : C.IsFiniteType) :
    (UhB.diagonalPart k C t hC : Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((PowerSeries.X * t : PowerSeries k) • ∑ i, ∑ j,
        algebraMap ℚ (PowerSeries k) (cartanCoefficient C i j) •
          Hadic.tmul k (UhB.H k C t i) (UhB.H k C t j)) := by
  simp only [cartanCoefficient_eq, PowerSeries.algebraMap_apply]
  rfl

end Published3.DrinfeldJimbo
