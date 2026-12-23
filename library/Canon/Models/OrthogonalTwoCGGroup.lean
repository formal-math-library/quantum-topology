import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

universe u

open Topology TopologicalSpace

namespace CanonModels.OrthogonalTwoCGGroup

/-- The space of real `2 × 2` matrices (entrywise topology) is first countable. -/
theorem firstCountableTopology_matrix : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))

/-- The orthogonal group `O(2)`, with the subspace topology of the real `2 × 2` matrices, is
first countable. -/
theorem firstCountableTopology_orthogonalTwo :
    FirstCountableTopology (Matrix.orthogonalGroup (Fin 2) ℝ) := by
  have := firstCountableTopology_matrix
  exact Subtype.firstCountableTopology
    (Matrix.orthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ))

/-- The square `O(2) × O(2)`, with the product topology, is a k-space. -/
theorem uCompactlyGeneratedSpace_orthogonalTwo_sq : UCompactlyGeneratedSpace.{u}
    (Matrix.orthogonalGroup (Fin 2) ℝ × Matrix.orthogonalGroup (Fin 2) ℝ) := by
  have := firstCountableTopology_orthogonalTwo
  infer_instance

/-- The reflection `diag(1, -1)` of the plane, as an element of `O(2)`. -/
def reflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- The rotation of the plane by a quarter turn, as an element of `O(2)`. -/
def quarterTurn : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- The reflection `diag(1, -1)` and the quarter turn do not commute in `O(2)`: the two products
differ in the top right entry, `-1` against `1`. -/
theorem reflection_mul_quarterTurn_ne : reflection * quarterTurn ≠ quarterTurn * reflection := by
  intro h
  have h01 := congrArg
    (fun A : Matrix.orthogonalGroup (Fin 2) ℝ => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  simp [reflection, quarterTurn] at h01
  norm_num at h01

end CanonModels.OrthogonalTwoCGGroup
