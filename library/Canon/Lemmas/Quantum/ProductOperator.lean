import Canon.Lemmas.Quantum.TensorMatrix
import Canon.Quantum.ProductOperator
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Algebra of product operators and Pauli operators on a register of qubits

The product operator `Quantum.tensorOp u = ⊗_j u_j` is multiplicative in `u`, and the Pauli
operators of `Canon.Quantum.Pauli` are product operators of families that differ from the identity
at one qubit only. This reduces identities between Pauli operators on a register to identities
between `2 × 2` matrices. The second part of the file collects the relations between the Pauli
operators: they are Hermitian involutions, they commute on different qubits, and `σᶻ` anticommutes
with `σˣ` and with `σʸ` on the same qubit.
-/

namespace Quantum

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product operator is the operator of the matrix `tensorMatrix`. -/
theorem tensorOp_eq_toEuclideanCLM (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u = Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorMatrix u) := rfl

/-- Product operators multiply qubit by qubit: `(⊗ u_j) (⊗ v_j) = ⊗ (u_j v_j)`. -/
theorem tensorOp_mul (u v : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp u * tensorOp v = tensorOp (fun j => u j * v j) := by
  simp only [tensorOp_eq_toEuclideanCLM, ← map_mul, tensorMatrix_mul]

/-- The product operator of the identity matrices is the identity. -/
theorem tensorOp_one : tensorOp (fun _ : ι => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  rw [tensorOp_eq_toEuclideanCLM, tensorMatrix_one, map_one]

/-- The adjoint of a product operator is the product operator of the adjoints. -/
theorem star_tensorOp (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    star (tensorOp u) = tensorOp (fun j => star (u j)) := by
  simp only [tensorOp_eq_toEuclideanCLM, ← map_star, Matrix.star_eq_conjTranspose,
    tensorMatrix_conjTranspose]

/-- A product of unitary one-qubit matrices is a unitary operator. -/
theorem tensorOp_mem_unitary {u : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : ∀ j, u j ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    tensorOp u ∈ unitary (EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) := by
  rw [Unitary.mem_iff]
  constructor
  · rw [star_tensorOp, tensorOp_mul]
    have : (fun j => star (u j) * u j) = fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) :=
      funext fun j => Unitary.star_mul_self_of_mem (hu j)
    rw [this, tensorOp_one]
  · rw [star_tensorOp, tensorOp_mul]
    have : (fun j => u j * star (u j)) = fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ) :=
      funext fun j => Unitary.mul_star_self_of_mem (hu j)
    rw [this, tensorOp_one]

/-! ## Operators acting on one qubit -/

/-- The operator that acts by the `2 × 2` matrix `m` on the qubit `e` and as the identity on the
other qubits. -/
noncomputable def siteOp (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  tensorOp (Function.update (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) e m)

/-- Operators on the same qubit multiply as their matrices. -/
theorem siteOp_mul (e : ι) (a b : Matrix (ZMod 2) (ZMod 2) ℂ) :
    siteOp e a * siteOp e b = siteOp e (a * b) := by
  unfold siteOp
  rw [tensorOp_mul]
  congr 1
  funext j
  by_cases h : j = e
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Operators acting on distinct qubits commute. -/
theorem siteOp_comm_of_ne {e f : ι} (h : e ≠ f) (a b : Matrix (ZMod 2) (ZMod 2) ℂ) :
    siteOp e a * siteOp f b = siteOp f b * siteOp e a := by
  unfold siteOp
  rw [tensorOp_mul, tensorOp_mul]
  congr 1
  funext j
  by_cases hj : j = e
  · subst hj; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne hj]

/-- Operators on one qubit whose matrices commute commute. -/
theorem siteOp_comm_of_commute (e f : ι) {a b : Matrix (ZMod 2) (ZMod 2) ℂ} (hab : a * b = b * a) :
    siteOp e a * siteOp f b = siteOp f b * siteOp e a := by
  by_cases h : e = f
  · subst h; rw [siteOp_mul, siteOp_mul, hab]
  · exact siteOp_comm_of_ne h a b

/-- The adjoint of an operator acting on one qubit. -/
theorem star_siteOp (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    star (siteOp e m) = siteOp e (star m) := by
  unfold siteOp
  rw [star_tensorOp]
  congr 1
  funext j
  by_cases hj : j = e
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Conjugating an operator on the qubit `e` by a product of unitary one-qubit matrices `w j`
conjugates its matrix by `w e`. -/
theorem tensorOp_mul_siteOp_mul_star {w : ι → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hw : ∀ j, w j * star (w j) = 1) (e : ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorOp w * siteOp e m * star (tensorOp w) = siteOp e (w e * m * star (w e)) := by
  unfold siteOp
  rw [star_tensorOp, tensorOp_mul, tensorOp_mul]
  congr 1
  funext j
  by_cases hj : j = e
  · subst hj; simp
  · simp [Function.update_of_ne hj, hw j]

/-! ## The Pauli operators as operators acting on one qubit -/

/-- The Pauli operator `σˣ` on the qubit `e` is the operator acting by the matrix `σˣ` there. -/
theorem pauliX_eq_siteOp (e : ι) : pauliX e = siteOp e sigmaX :=
  pauliX_eq_toEuclideanCLM_tensorMatrix e

/-- The Pauli operator `σʸ` on the qubit `e` is the operator acting by the matrix `σʸ` there. -/
theorem pauliY_eq_siteOp (e : ι) : pauliY e = siteOp e sigmaY :=
  pauliY_eq_toEuclideanCLM_tensorMatrix e

/-- The Pauli operator `σᶻ` on the qubit `e` is the operator acting by the matrix `σᶻ` there. -/
theorem pauliZ_eq_siteOp (e : ι) : pauliZ e = siteOp e sigmaZ :=
  pauliZ_eq_toEuclideanCLM_tensorMatrix e

end Quantum

/-!
## Relations between the Pauli operators on a register of qubits

Each Pauli operator is a Hermitian involution. Pauli operators on different qubits commute, and so
do two Pauli operators of the same kind; `σᶻ` anticommutes with `σˣ` and with `σʸ` on the same
qubit.
-/

namespace Quantum

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bit is `0` or `1`. -/
theorem bit_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

/-! ### Involutions -/

/-- `σˣ` squares to the identity. -/
theorem pauliX_mul_self (e : ι) : pauliX e * pauliX e = 1 := by
  refine ext_single fun x => ?_
  rw [mul_apply_eq_comp, pauliX_single, pauliX_single, add_single_add_single]
  rfl

/-- `σʸ` squares to the identity. -/
theorem pauliY_mul_self (e : ι) : pauliY e * pauliY e = 1 := by
  refine ext_single fun x => ?_
  rw [mul_apply_eq_comp, pauliY_single, pauliY_single, add_single_add_single]
  rcases bit_eq_zero_or_one (x e) with h | h <;>
    simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σᶻ` squares to the identity. -/
theorem pauliZ_mul_self (e : ι) : pauliZ e * pauliZ e = 1 := by
  refine ext_single fun x => ?_
  rw [mul_apply_eq_comp, pauliZ_single, pauliZ_single]
  rcases bit_eq_zero_or_one (x e) with h | h <;> simp [h]

/-! ### Commutation -/

/-- Two operators `σˣ` commute. -/
theorem pauliX_mul_pauliX_comm (e f : ι) : pauliX e * pauliX f = pauliX f * pauliX e := by
  rw [pauliX_eq_siteOp, pauliX_eq_siteOp]
  exact siteOp_comm_of_commute e f rfl

/-- Two operators `σʸ` commute. -/
theorem pauliY_mul_pauliY_comm (e f : ι) : pauliY e * pauliY f = pauliY f * pauliY e := by
  rw [pauliY_eq_siteOp, pauliY_eq_siteOp]
  exact siteOp_comm_of_commute e f rfl

/-- Two operators `σᶻ` commute. -/
theorem pauliZ_mul_pauliZ_comm (e f : ι) : pauliZ e * pauliZ f = pauliZ f * pauliZ e := by
  rw [pauliZ_eq_siteOp, pauliZ_eq_siteOp]
  exact siteOp_comm_of_commute e f rfl

/-- `σˣ` and `σʸ` on different qubits commute. -/
theorem pauliX_mul_pauliY_comm_of_ne {e f : ι} (h : e ≠ f) :
    pauliX e * pauliY f = pauliY f * pauliX e := by
  rw [pauliX_eq_siteOp, pauliY_eq_siteOp]
  exact siteOp_comm_of_ne h _ _

/-- `σˣ` and `σᶻ` on different qubits commute. -/
theorem pauliX_mul_pauliZ_comm_of_ne {e f : ι} (h : e ≠ f) :
    pauliX e * pauliZ f = pauliZ f * pauliX e := by
  rw [pauliX_eq_siteOp, pauliZ_eq_siteOp]
  exact siteOp_comm_of_ne h _ _

/-- `σʸ` and `σᶻ` on different qubits commute. -/
theorem pauliY_mul_pauliZ_comm_of_ne {e f : ι} (h : e ≠ f) :
    pauliY e * pauliZ f = pauliZ f * pauliY e := by
  rw [pauliY_eq_siteOp, pauliZ_eq_siteOp]
  exact siteOp_comm_of_ne h _ _

/-! ### Anticommutation on one qubit -/

/-- `σˣ` and `σᶻ` on the same qubit anticommute. -/
theorem pauliX_mul_pauliZ_self (e : ι) : pauliX e * pauliZ e = -(pauliZ e * pauliX e) := by
  refine ext_single fun x => ?_
  rw [_root_.neg_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, pauliZ_single, pauliX_single, pauliX_single, pauliZ_single, neg_single]
  rcases bit_eq_zero_or_one (x e) with h | h <;>
    simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- `σʸ` and `σᶻ` on the same qubit anticommute. -/
theorem pauliY_mul_pauliZ_self (e : ι) : pauliY e * pauliZ e = -(pauliZ e * pauliY e) := by
  refine ext_single fun x => ?_
  rw [_root_.neg_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, pauliZ_single, pauliY_single, pauliY_single, pauliZ_single, neg_single]
  rcases bit_eq_zero_or_one (x e) with h | h <;>
    simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]

/-! ### Adjoints -/

private theorem star_sigmaX_fin :
    star (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private theorem star_sigmaY_fin :
    star (!![0, -Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private theorem star_sigmaZ_fin :
    star (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- `σˣ` is Hermitian. -/
theorem star_pauliX (e : ι) : star (pauliX e) = pauliX e := by
  rw [pauliX_eq_siteOp, star_siteOp]
  exact congrArg (siteOp e) star_sigmaX_fin

/-- `σʸ` is Hermitian. -/
theorem star_pauliY (e : ι) : star (pauliY e) = pauliY e := by
  rw [pauliY_eq_siteOp, star_siteOp]
  exact congrArg (siteOp e) star_sigmaY_fin

/-- `σᶻ` is Hermitian. -/
theorem star_pauliZ (e : ι) : star (pauliZ e) = pauliZ e := by
  rw [pauliZ_eq_siteOp, star_siteOp]
  exact congrArg (siteOp e) star_sigmaZ_fin

end Quantum
