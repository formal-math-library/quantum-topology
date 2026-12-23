/-
The matrices of the half twists on the skeins with four ends, in two versions.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.TwistBasis
import Canon.Published3.Skein.HalfTwistMatrix

/-!
# Half twists on the skeins with four ends

The proofs about the four-punctured sphere let a half twist act on the two crossingless states by
`Canon.FourPuncturedSphere.stepMatrix A b`, with the images in the rows.  This is the official
matrix of the half twist in the other direction, where the images are in the columns.

## Main results

* `Published3.Links.HalfTwistMatrix.stepMatrix_eq`: the two matrices.
-/

open Matrix

namespace Published3.Links.HalfTwistMatrix

variable {R : Type*} [CommRing R] (A : Rˣ) (b : Bool)

/-- **The matrices of the half twists.** The matrix of the proofs is the transpose of the official
matrix for `A⁻¹` in the place of `A`. -/
theorem stepMatrix_eq :
    Canon.FourPuncturedSphere.stepMatrix A b = (Skein.halfTwistMatrix A⁻¹ b)ᵀ := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Canon.FourPuncturedSphere.stepMatrix, Skein.halfTwistMatrix]

/-- The matrix of the proofs is also the transpose of the inverse of the official matrix for `A`:
the half twist goes in the other direction. -/
theorem stepMatrix_eq_inv :
    Canon.FourPuncturedSphere.stepMatrix A b = ((Skein.halfTwistMatrix A b)⁻¹)ᵀ := by
  have h := stepMatrix_eq A⁻¹ b
  rw [inv_inv] at h
  rw [← inv_inv A, ← Canon.FourPuncturedSphere.inv_stepMatrix, h, inv_inv, transpose_nonsing_inv]

end Published3.Links.HalfTwistMatrix
