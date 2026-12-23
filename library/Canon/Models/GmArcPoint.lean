import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

open HopfAlgebra WithConv

namespace Canon.Models.GmArcPoint

/-- The unit `2` of the power series ring `ℚ[[t]]`, the constant series `2`. -/
def twoUnit : (PowerSeries ℚ)ˣ :=
  Units.map (PowerSeries.C (R := ℚ)).toMonoidHom (Units.mk0 2 two_ne_zero)

/-- The `ℚ`-algebra map `ℚ[T, T⁻¹] → ℚ[[t]]` sending `T` to the constant series `2`. -/
def evalTwo : LaurentPolynomial ℚ →ₐ[ℚ] PowerSeries ℚ :=
  AddMonoidAlgebra.lift ℚ (PowerSeries ℚ) ℤ ((Units.coeHom _).comp (zpowersHom _ twoUnit))

/-- The constant arc `2` of the multiplicative group, a point of `𝔾_m(ℚ[[t]])`. -/
def twoArc : Points ℚ (LaurentPolynomial ℚ) (PowerSeries ℚ) :=
  Points.ofAlgHom _ _ evalTwo

/-- The value of `evalTwo` at `T` is the constant series `2`. -/
theorem evalTwo_T : evalTwo (LaurentPolynomial.T 1) = PowerSeries.C (2 : ℚ) := by
  rw [evalTwo, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
    zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
  rfl

/-- The image of the constant arc `2` in `𝔾_m(ℚ̄[[t]])` is not the identity: its value at `T`
has constant coefficient `2`, while that of the identity is `1`. -/
theorem pointsMap_twoArc_ne_one :
    pointsMap ℚ (LaurentPolynomial ℚ)
      (PowerSeries.mapAlgHom (Algebra.ofId ℚ (AlgebraicClosure ℚ))) twoArc ≠ 1 := by
  intro h
  have hT := congrArg (fun u : Points ℚ (LaurentPolynomial ℚ) (PowerSeries (AlgebraicClosure ℚ)) =>
    PowerSeries.constantCoeff ((u : WithConv (LaurentPolynomial ℚ →ₐ[ℚ]
      PowerSeries (AlgebraicClosure ℚ))).ofConv (LaurentPolynomial.T 1))) h
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ (AlgebraicClosure ℚ))
      (evalTwo (LaurentPolynomial.T 1))) =
    PowerSeries.constantCoeff (algebraMap ℚ (PowerSeries (AlgebraicClosure ℚ))
      (Coalgebra.counit (R := ℚ) (LaurentPolynomial.T 1 : LaurentPolynomial ℚ))) at hT
  rw [evalTwo_T, LaurentPolynomial.counit_T, map_one, map_one, PowerSeries.map_C,
    PowerSeries.constantCoeff_C, map_ofNat] at hT
  norm_num at hT

end Canon.Models.GmArcPoint
