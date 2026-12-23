import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A matrix realisation of `(ℝ³, ×)` with trace form minus the dot product

`crossRep u` is half of left multiplication by the imaginary quaternion `u` on `ℍ = ℝ⁴`, as a
complex `4 × 4` matrix: two copies of the defining representation of `su(2)`.
-/

open Matrix

noncomputable section

namespace CrossProductRealisation

/-- Half of left multiplication by the imaginary quaternion with coordinates `u`. -/
def crossMatrix (u : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2⁻¹ : ℂ) • !![0, -(u 0 : ℂ), -(u 1 : ℂ), -(u 2 : ℂ); (u 0 : ℂ), 0, -(u 2 : ℂ), (u 1 : ℂ);
    (u 1 : ℂ), (u 2 : ℂ), 0, -(u 0 : ℂ); (u 2 : ℂ), -(u 1 : ℂ), (u 0 : ℂ), 0]

/-- `crossMatrix` is additive. -/
theorem crossMatrix_add (u v : Fin 3 → ℝ) :
    crossMatrix (u + v) = crossMatrix u + crossMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> ring

/-- `crossMatrix` is real-homogeneous. -/
theorem crossMatrix_smul (r : ℝ) (u : Fin 3 → ℝ) : crossMatrix (r • u) = r • crossMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, Complex.real_smul] <;> ring

/-- `crossMatrix` carries the cross product to the commutator. -/
theorem crossMatrix_cross (u v : Fin 3 → ℝ) :
    crossMatrix (crossProduct u v) = crossMatrix u * crossMatrix v - crossMatrix v * crossMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, cross_apply, Fin.sum_univ_four] <;> ring

/-- The trace form of `crossMatrix` is minus the dot product. -/
theorem trace_crossMatrix_mul (u v : Fin 3 → ℝ) :
    ((-(u ⬝ᵥ v) : ℝ) : ℂ) = (crossMatrix u * crossMatrix v).trace := by
  simp [crossMatrix, Matrix.trace, Fin.sum_univ_four, dotProduct,
    Fin.sum_univ_three]
  ring

/-- The images of the standard basis are linearly independent over `ℂ`. -/
theorem linearIndependent_crossMatrix :
    LinearIndependent ℂ fun a : Fin 3 ↦ crossMatrix (Pi.single a 1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have h1 := congrFun (congrFun hg 1) 0
  have h2 := congrFun (congrFun hg 2) 0
  have h3 := congrFun (congrFun hg 3) 0
  simp [Fin.sum_univ_three, crossMatrix, Pi.single_apply] at h1 h2 h3
  fin_cases a <;> simp [h1, h2, h3]

end CrossProductRealisation
