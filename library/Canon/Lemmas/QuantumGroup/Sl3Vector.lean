/-
The vector representation of quantum `sl₃`, as matrices over a commutative ring.
-/
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# The vector representation of quantum `sl₃` as matrices

Let `v` be a unit of a commutative ring `R`.  On the free module with basis `e_0, e_1, e_2` the
matrices

* `E 0 = e_(01)`, `E 1 = e_(12)` (matrix units above the diagonal),
* `F 0 = e_(10)`, `F 1 = e_(21)` (matrix units below the diagonal),
* `K 0 = diag (v, v⁻¹, 1)`, `K 1 = diag (1, v, v⁻¹)`

satisfy the relations of the quantum group of type `A₂`: this is its vector representation.
The relations are stated here with Mathlib's Cartan matrix `CartanMatrix.A 2` and without any
division.

## Main results

* `Sl3Vector.K_mul_E`, `Sl3Vector.K_mul_F`: `K_i E_j = v ^ (a i j) E_j K_i` and
  `K_i F_j = v ^ (-a i j) F_j K_i`.
* `Sl3Vector.commutator`: `(v - v⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`.
* `Sl3Vector.E_mul_F_of_ne`: `E_i` and `F_j` commute for `i ≠ j`.
* `Sl3Vector.E_mul_E_self`, `Sl3Vector.E_mul_E_mul_E` and their analogues for `F`: every
  monomial of a quantum Serre relation vanishes.
* `Sl3Vector.E_zero_mul_E_one_ne`: `E_0 E_1 ≠ E_1 E_0` over a nontrivial ring.
-/

namespace QuantumGroup

namespace Sl3Vector

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrices of `E_0`, `E_1` in the vector representation: the matrix units `e_(01)` and
`e_(12)`. -/
def E (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]] i

/-- The matrices of `F_0`, `F_1` in the vector representation: the matrix units `e_(10)` and
`e_(21)`. -/
def F (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]] i

variable (v : Rˣ)

/-- The matrices of `K_0`, `K_1` in the vector representation: `diag (v, v⁻¹, 1)` and
`diag (1, v, v⁻¹)`. -/
def K (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  ![!![(v : R), 0, 0; 0, ((v⁻¹ : Rˣ) : R), 0; 0, 0, 1],
    !![1, 0, 0; 0, (v : R), 0; 0, 0, ((v⁻¹ : Rˣ) : R)]] i

/-- The matrices of `K_0⁻¹`, `K_1⁻¹` in the vector representation. -/
def Kinv (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  ![!![((v⁻¹ : Rˣ) : R), 0, 0; 0, (v : R), 0; 0, 0, 1],
    !![1, 0, 0; 0, ((v⁻¹ : Rˣ) : R), 0; 0, 0, (v : R)]] i

/-- `K_i K_i⁻¹ = 1`. -/
theorem K_mul_Kinv (i : Fin 2) : K v i * Kinv v i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, Matrix.mul_apply, Fin.sum_univ_three]

/-- `K_i⁻¹ K_i = 1`. -/
theorem Kinv_mul_K (i : Fin 2) : Kinv v i * K v i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, Matrix.mul_apply, Fin.sum_univ_three]

/-- The `K_i` commute. -/
theorem K_mul_K_comm (i j : Fin 2) : K v i * K v j = K v j * K v i := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

/-- `K_i E_j = v ^ (a i j) E_j K_i`, with `a` the Cartan matrix of type `A₂`. -/
theorem K_mul_E (i j : Fin 2) :
    K v i * E j = ((v ^ CartanMatrix.A 2 i j : Rˣ) : R) • (E j * K v i) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, E, Matrix.mul_apply, Fin.sum_univ_three, CartanMatrix.A, pow_two, mul_assoc]

/-- `K_i F_j = v ^ (-a i j) F_j K_i`, with `a` the Cartan matrix of type `A₂`. -/
theorem K_mul_F (i j : Fin 2) :
    K v i * F j = ((v ^ (-CartanMatrix.A 2 i j) : Rˣ) : R) • (F j * K v i) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, F, Matrix.mul_apply, Fin.sum_univ_three, CartanMatrix.A, pow_two, mul_assoc]

/-- The commutator relation without division: `(v - v⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`. -/
theorem commutator (i : Fin 2) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) • (E i * F i - F i * E i) = K v i - Kinv v i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, E, F]

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_of_ne {i j : Fin 2} (h : i ≠ j) :
    E i * F j = (F j * E i : Matrix (Fin 3) (Fin 3) R) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (ext a b; fin_cases a <;> fin_cases b <;>
        simp [E, F, Matrix.mul_apply, Fin.sum_univ_three])

/-- `E_i ^ 2 = 0`. -/
theorem E_mul_E_self (i : Fin 2) : E i * E i = (0 : Matrix (Fin 3) (Fin 3) R) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [E, Matrix.mul_apply, Fin.sum_univ_three]

/-- `F_i ^ 2 = 0`. -/
theorem F_mul_F_self (i : Fin 2) : F i * F i = (0 : Matrix (Fin 3) (Fin 3) R) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [F, Matrix.mul_apply, Fin.sum_univ_three]

/-- `E_i E_j E_i = 0`. -/
theorem E_mul_E_mul_E (i j : Fin 2) : E i * E j * E i = (0 : Matrix (Fin 3) (Fin 3) R) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [E, Matrix.mul_apply, Fin.sum_univ_three]

/-- `F_i F_j F_i = 0`. -/
theorem F_mul_F_mul_F (i j : Fin 2) : F i * F j * F i = (0 : Matrix (Fin 3) (Fin 3) R) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [F, Matrix.mul_apply, Fin.sum_univ_three]

/-- `E_0 E_1` has entry `1` in position `(0, 2)`. -/
theorem E_zero_mul_E_one_apply : (E 0 * E 1 : Matrix (Fin 3) (Fin 3) R) 0 2 = 1 := by
  simp [E, Matrix.mul_apply, Fin.sum_univ_three]

/-- `E_1 E_0 = 0`. -/
theorem E_one_mul_E_zero : (E 1 * E 0 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [E, Matrix.mul_apply, Fin.sum_univ_three]

/-- Over a nontrivial ring, `E_0` and `E_1` do not commute. -/
theorem E_zero_mul_E_one_ne [Nontrivial R] :
    (E 0 * E 1 : Matrix (Fin 3) (Fin 3) R) ≠ E 1 * E 0 := by
  intro h
  have h1 := congrFun (congrFun h 0) 2
  rw [E_zero_mul_E_one_apply, E_one_mul_E_zero] at h1
  exact one_ne_zero h1

end Sl3Vector

end QuantumGroup
