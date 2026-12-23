/-
The action of a rotation of three-space on the quaternions.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Rotations of the quaternions: basic lemmas

The quaternions are the sum of the real line and of three-space, the imaginary quaternions
(`SeibergWitten.imQ`).  A matrix `A` acts on them by `SeibergWitten.rotQ A`: the real part is
kept and the vector of the imaginary part is multiplied by `A`.  For a rotation `A` this is
conjugation by a unit quaternion over `A`, an automorphism of the quaternions.  In the frame
model of Seiberg-Witten theory it is the change of the spinors under a rotation of the frame.

* `SeibergWitten.row_eq_cross_of_rotation`: a row of a rotation matrix is the cross product of the
  next two, so the Hodge star of two-forms commutes with rotations.
-/

open Matrix

noncomputable section

namespace SeibergWitten

/-- The adjugate of a rotation matrix is its transpose. -/
theorem adjugate_eq_transpose_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) : A.adjugate = Aᵀ := by
  have h1 : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  calc A.adjugate = Aᵀ * A * A.adjugate := by rw [h1, one_mul]
    _ = Aᵀ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
    _ = Aᵀ := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]

/-- A row of a rotation matrix is the cross product of the next two rows. -/
theorem row_eq_cross_of_rotation {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1)
    (hdet : A.det = 1) (k : Fin 3) : A k = A (k + 1) ⨯₃ A (k + 2) := by
  have h := adjugate_eq_transpose_of_rotation hA hdet
  rw [Matrix.adjugate_fin_three] at h
  ext j
  have hjk := congrFun (congrFun h j) k
  fin_cases k <;> fin_cases j <;> simp [cross_apply] at hjk ⊢ <;> linarith

/-- A rotation matrix commutes with the cross product. -/
theorem mulVec_cross {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * Aᵀ = 1) (hdet : A.det = 1)
    (v w : Fin 3 → ℝ) : (A *ᵥ v) ⨯₃ (A *ᵥ w) = A *ᵥ (v ⨯₃ w) := by
  ext i
  have hi : A *ᵥ (v ⨯₃ w) = fun i => (A (i + 1) ⨯₃ A (i + 2)) ⬝ᵥ (v ⨯₃ w) := by
    funext i
    rw [← row_eq_cross_of_rotation hA hdet i]
    rfl
  rw [hi]
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end SeibergWitten
