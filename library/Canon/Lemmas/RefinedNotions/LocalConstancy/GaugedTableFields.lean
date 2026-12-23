/-
The linear bracket and the pairing of the gauged translations of the plane.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.ConstantPairing
import Canon.Lemmas.RefinedNotions.LocalConstancy.ConstantSymbols
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedTable

/-!
# The complex and the pairing of the gauged translations

The linear bracket of the gauged translations of the plane makes an elliptic complex, and the
pairing of the fields with their duals is invariant under both brackets.

## Main results

* `RefinedNotions.LocalConstancy.isEllipticComplex_linearTable`: the complex is elliptic.
* `RefinedNotions.LocalConstancy.isSymmetric_dualPairing`: the pairing is invariant.
-/

open scoped Matrix
open MeasureTheory BVTheory

noncomputable section

namespace RefinedNotions.LocalConstancy

set_option maxRecDepth 100000 in
/-- The matrices of the linear bracket square to zero. -/
theorem linearTable_sq : ∀ i j, tableMatrix linearTable i * tableMatrix linearTable j +
    tableMatrix linearTable j * tableMatrix linearTable i = 0 := by
  simp only [tableMatrix_mul]
  decide +kernel

set_option maxRecDepth 100000 in
/-- The Laplacian of the linear bracket is the Euclidean one. -/
theorem linearTable_laplace : ∀ i j,
    tableMatrix linearTable i * (tableMatrix linearTable j)ᵀ +
        (tableMatrix linearTable j)ᵀ * tableMatrix linearTable i +
      (tableMatrix linearTable j * (tableMatrix linearTable i)ᵀ +
        (tableMatrix linearTable i)ᵀ * tableMatrix linearTable j) = if i = j then 2 else 0 := by
  simp only [tableMatrix_mul]
  decide +kernel

/-- The linear bracket makes an elliptic complex. -/
theorem isEllipticComplex_linearTable :
    IsEllipticComplex (tableBracket (deg := degree) linearTable binaryTable 1).toFieldOp :=
  isEllipticComplex_firstOrderOp (by decide +kernel) linearTable_sq linearTable_laplace

set_option maxRecDepth 100000 in
/-- The terms of the pairing with the linear bracket cancel. -/
theorem exchangeCancels_linearTable :
    ∀ i, exchangeCancels degree (pairedTerms dualPairing linearTable) i = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The terms of the pairing with the binary bracket cancel. -/
theorem exchangeCancels_binaryTable :
    ∀ i, exchangeCancels degree (pairedTerms dualPairing binaryTable) i = true := by
  decide +kernel

/-- The pairing is invariant. -/
theorem isSymmetric_dualPairing :
    ∀ k, IsSymmetric (pairingFunctional volume (fun _ => Matrix.of fun a b => (dualPairing a b : ℝ))
      (tableBracket (deg := degree) linearTable binaryTable k))
  | 1 => isSymmetric_pairingFunctional dualPairing linearTable exchangeCancels_linearTable
  | 2 => isSymmetric_pairingFunctional dualPairing binaryTable exchangeCancels_binaryTable
  | 0 | _ + 3 => fun π s _ => by
    simp [pairingFunctional, tableBracket, applyFirst]

end RefinedNotions.LocalConstancy
