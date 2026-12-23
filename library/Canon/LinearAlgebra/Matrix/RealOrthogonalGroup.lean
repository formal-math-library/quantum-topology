import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# The orthogonal group `O(n)`

* `Matrix.realOrthogonalGroup n`: the real `n × n` matrices `A` with `A * Aᵀ = 1`, as a closed
  subgroup of the topological group of invertible real `n × n` matrices.

Being a subgroup, `O(n)` is a group under matrix multiplication, and a topological group for the
topology of a subspace of the invertible matrices. That topology is the subspace topology of the
`n²` entries: on `O(n)` the inverse is the transpose, which is continuous in the entries.
-/

namespace Matrix

/-- The orthogonal group `O(n)`: the real `n × n` matrices `A` with `A * Aᵀ = 1`, a closed
subgroup of the topological group of invertible real `n × n` matrices. Its group law is matrix
multiplication, and it is a topological group as a subspace of the invertible matrices.

See more: standard textbooks
Convention: an element is an invertible matrix, as every matrix A with A * Aᵀ = 1 is, and the topology is that of a subspace of the topological group of invertible matrices, which on O(n) is the subspace topology of the n² entries, the inverse there being the transpose. -/
def realOrthogonalGroup (n : ℕ) : ClosedSubgroup (Matrix (Fin n) (Fin n) ℝ)ˣ where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1}
  mul_mem' {A B} hA hB := by
    have hA' : (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := hA
    have hB' : (B : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := hB
    change (A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ) *
      ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1
    rw [transpose_mul, mul_assoc, ← mul_assoc (B : Matrix (Fin n) (Fin n) ℝ), hB', one_mul, hA']
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1
    rw [transpose_one, one_mul]
  inv_mem' {A} hA := by
    have hA' : (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := hA
    change ((A⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) *
      ((A⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1
    rw [Units.inv_eq_of_mul_eq_one_right hA', transpose_transpose]
    exact mul_eq_one_comm.1 hA'
  isClosed' :=
    isClosed_singleton.preimage
      (Units.continuous_val.matrix_mul Units.continuous_val.matrix_transpose)

end Matrix
