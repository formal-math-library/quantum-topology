/-
The lower factor of the clasp and the official quasi-R-matrix.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Clasp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.ClaspExpansion

/-!
# The lower factor of the clasp

A full twist of two strands acts by `R₂₁ R` for the universal R-matrix `R = D Θ⁻¹` with the Cartan
part `D`.  The proofs over series in `√ℏ` split this element as `(R₂₁ D⁻¹) D² (D⁻¹ R)`.  In the
completed tensor square of the official quantum group the last factor is the inverse of the official
quasi-R-matrix `Θ`.

## Main results

* `Published3.Links.LowerClaspFactor.square_inverse_quasiRMatrixOp`, `square_quasiRMatrixOp`
-/

noncomputable section

namespace Published3.Links.LowerClaspFactor

open Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : QuantumGroup.CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)

/-- **The lower factor of the clasp** is the inverse of the quasi-R-matrix `Θ`. -/
theorem square_inverse_quasiRMatrixOp (hC : C.IsFiniteType) :
    square k C (Ring.inverse (UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w)) =
      lowerClaspFactor h := by
  have hD : Units.map (square k C : _ →* Power k C 2)
      (UhB.diagonalPart k C (UhSqrt.parameter k) hC) = cartanUnit C.toOther (scaling k C) :=
    Units.ext (square_diagonalPart hC)
  rw [lowerClaspFactor, Units.val_mul, ← square_rMatrixOp hC h, UhB.rMatrixOp, map_mul, ← hD]
  exact (Units.inv_mul_cancel_left _ _).symm

/-- The quasi-R-matrix `Θ` is the inverse of the lower factor of the clasp. -/
theorem square_quasiRMatrixOp (hC : C.IsFiniteType) :
    square k C (UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w) = ↑(lowerClaspFactor h)⁻¹ := by
  have hi := square_inverse_quasiRMatrixOp h hC
  have hu : IsUnit (UhB.quasiRMatrixOp k C (UhSqrt.parameter k) w) := by
    by_contra hn
    rw [Ring.inverse_non_unit _ hn, map_zero] at hi
    have h0 : (0 : Power k C 2) = 1 := isUnit_zero_iff.1 (hi ▸ (lowerClaspFactor h).isUnit)
    have := subsingleton_of_zero_eq_one ((square k C).injective (by rwa [map_zero, map_one]))
    exact hn (isUnit_of_subsingleton _)
  rw [← Units.mul_eq_one_iff_eq_inv, ← hi, ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]

end Published3.Links.LowerClaspFactor
