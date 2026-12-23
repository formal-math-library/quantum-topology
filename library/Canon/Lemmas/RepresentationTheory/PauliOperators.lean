import Canon.Lemmas.RingTheory.PauliCocycle
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# The Pauli matrices as invertible operators on `ℂ²`

The matrices `PauliRep.matrix a` of the four-group act on `ℂ²` by invertible operators
`PauliRep.op a`, which compose up to the sign `PauliRep.cocycle`. An operator that commutes
with all of them is a scalar.
-/

namespace PauliRep

/-- Every element of the four-group squares to the identity. -/
theorem mul_self (a : Multiplicative (ZMod 2 × ZMod 2)) : a * a = 1 := by
  revert a
  simp only [forall_iff]
  decide

/-- The square of the matrix of `a` is the scalar `cocycle a a`. -/
theorem matrix_mul_self (a : Multiplicative (ZMod 2 × ZMod 2)) :
    matrix a * matrix a = (cocycle a a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matrix_mul, mul_self, matrix_one]

/-- The operator of the matrix `matrix a` on `ℂ²`, with its inverse. -/
noncomputable def op (a : Multiplicative (ZMod 2 × ZMod 2)) :
    LinearMap.GeneralLinearGroup ℂ (Fin 2 → ℂ) where
  val := Matrix.toLin' (matrix a)
  inv := (((cocycle a a)⁻¹ : ℂˣ) : ℂ) • Matrix.toLin' (matrix a)
  val_inv := by
    rw [mul_smul_comm, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, matrix_mul_self, map_smul,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, Matrix.toLin'_one]
    rfl
  inv_val := by
    rw [smul_mul_assoc, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, matrix_mul_self, map_smul,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, Matrix.toLin'_one]
    rfl

/-- The operator of `a` is multiplication by the matrix of `a`. -/
theorem op_coe (a : Multiplicative (ZMod 2 × ZMod 2)) :
    (op a : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = Matrix.toLin' (matrix a) := rfl

/-- The operators compose up to the sign: `op a ∘ op b = cocycle a b • op (a * b)`. -/
theorem op_comp (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    (op a : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ∘ₗ (op b : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      (cocycle a b : ℂ) • (op (a * b) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := by
  rw [op_coe, op_coe, op_coe, ← Matrix.toLin'_mul, matrix_mul, map_smul]

/-- An operator on `ℂ²` that commutes with the operators of `(1, 0)` and `(0, 1)` is a
scalar. -/
theorem eq_smul_id_of_comm (f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (h : ∀ a, f ∘ₗ (op a : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) =
      (op a : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ∘ₗ f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  obtain ⟨M, rfl⟩ : ∃ M, f = Matrix.toLin' M :=
    ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' f).symm⟩
  have hM : ∀ a, M * matrix a = matrix a * M := by
    intro a
    have h1 := h a
    rw [op_coe, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul] at h1
    exact Matrix.toLin'.injective h1
  have hx := hM (Multiplicative.ofAdd (1, 0))
  have hz := hM (Multiplicative.ofAdd (0, 1))
  rw [matrix_one_zero] at hx
  rw [matrix_zero_one] at hz
  have h01 : M 0 1 = 0 := by
    have h2 := congrFun (congrFun hz 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  have h10 : M 1 0 = 0 := by
    have h2 := congrFun (congrFun hz 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
    linear_combination (1 / 2 : ℂ) * h2
  have h11 : M 1 1 = M 0 0 := by
    have h2 := congrFun (congrFun hx 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
    exact h2.symm
  refine ⟨M 0 0, ?_⟩
  rw [← Matrix.toLin'_one, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

end PauliRep
