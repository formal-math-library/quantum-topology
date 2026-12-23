/-
The upper factor of the clasp in the official R-matrix.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Clasp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.ClaspExpansion

/-!
# The upper factor of the clasp

A full twist of two strands acts by `R₂₁ R` for the universal R-matrix `R = D Θ⁻¹` with the Cartan
part `D`.  The proofs over series in `√ℏ` split this element as `(R₂₁ D⁻¹) D² (D⁻¹ R)`.  In the
completed tensor square of the official quantum group the first factor is the product of the flip of
the official R-matrix and the inverse of the official Cartan part.

## Main results

* `Published3.Links.UpperClaspFactor.square_upperClaspFactor`
-/

noncomputable section

namespace Published3.Links.UpperClaspFactor

open Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : QuantumGroup.CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)

/-- **The upper factor of the clasp** is `R₂₁ D⁻¹` for the universal R-matrix `R = D Θ⁻¹` and its
Cartan part `D`. -/
theorem square_upperClaspFactor (hC : C.IsFiniteType) :
    square k C (Hadic.completedTensorComm k _ _ (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) *
      ↑(UhB.diagonalPart k C (UhSqrt.parameter k) hC)⁻¹) = upperClaspFactor h := by
  have hD : Units.map (square k C : _ →* Power k C 2)
      (UhB.diagonalPart k C (UhSqrt.parameter k) hC) = cartanUnit C.toOther (scaling k C) :=
    Units.ext (square_diagonalPart hC)
  rw [map_mul, square_completedTensorComm, square_rMatrixOp hC h, upperClaspFactor, Units.val_mul,
    ← hD]
  rfl

end Published3.Links.UpperClaspFactor
