import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix

/-!
# The Gram matrix of the coroots in finite type

## Main results

* `Canon.FormalQuantumGroup.isUnit_det_gramMatrix`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]

/-- The Gram matrix of the coroots is invertible in finite type. -/
theorem isUnit_det_gramMatrix {D : CartanDatum I} (hD : D.IsFiniteType) (d : I → kˣ) :
    IsUnit (gramMatrix D.a d).det := by
  let A : Matrix I I ℚ := Matrix.of fun i j ↦ (D.a j i : ℚ)
  have hB : D.dotMatrix = (A * Matrix.diagonal fun i ↦ (D.d i : ℚ)).transpose := by
    ext i j
    simp [A, CartanDatum.dotMatrix, CartanDatum.dot, Matrix.mul_diagonal, mul_comm]
  have hu : IsUnit A.det := by
    obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) :=
      Subsingleton.elim _ _
    classical
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix
    rw [hB, Matrix.det_transpose, Matrix.det_mul] at h
    exact (IsUnit.mul_iff.1 h).1
  have e : gramMatrix D.a d =
      Matrix.diagonal (fun i ↦ ((d i)⁻¹ : kˣ).1) * A.map (algebraMap ℚ k) := by
    ext i j
    simp [gramMatrix, A, Matrix.diagonal_mul, mul_comm]
  rw [e, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (IsUnit.prod_iff.2 fun i _ ↦ Units.isUnit _).mul (hu.map _)

end Canon.FormalQuantumGroup

end
