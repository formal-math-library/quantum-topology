/-
The spin representation of quantum `so₅`, the quantum group of type `B₂`, as a matrix module.
-/
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The spin module of the quantum group of type `B₂`

The Cartan datum `CartanDatum.typeB2` has the short simple root `α_0` (`d 0 = 1`) and the long
simple root `α_1` (`d 1 = 2`).  Let `v` be a unit of a commutative ring `R`.  On the free module
with basis `e_0, e_1, e_2, e_3`, of weights `(1, 0)`, `(-1, 1)`, `(1, -1)`, `(-1, 0)` in the
fundamental weights, the matrices

* `E 0 = e_(01) + e_(23)`, `E 1 = e_(12)`,
* `F 0 = e_(10) + e_(32)`, `F 1 = e_(21)`,
* `K 0 = diag (v, v⁻¹, v, v⁻¹)`, `K 1 = diag (1, v², v⁻², 1)`

satisfy the relations of the quantum group of type `B₂` with `v_0 = v` and `v_1 = v²`: this is
its spin representation, of dimension `4`, whose highest weight is the fundamental weight of the
short root.  It is the smallest faithful example in which the two parameters `v_i = v ^ d i`
differ.

## Main definitions and results

* `B2Spin.E`, `B2Spin.F`, `B2Spin.K`, `B2Spin.Kinv`: the matrices.
* `B2Spin.K_mul_E`, `B2Spin.K_mul_F`, `B2Spin.commutator`, `B2Spin.E_mul_F_of_ne`,
  `B2Spin.E_mul_E_self`, `B2Spin.E_one_mul_E_zero_mul_E_one` and their analogues for `F`: the
  relations, without division.
* `qSerre_eq_zero_of_mul_self_eq_zero`: a quantum Serre element of exponent `n ≥ 2` vanishes
  on `x`, `y` when `x ^ 2 = 0` and, for `n = 2`, `x y x = 0`.
* `B2Spin.rep q hq`: the algebra map from the quantum group of type `B₂`, with torus the root
  lattice, to the matrices of size four, for `q ^ 4 ≠ 1`.
-/

namespace QuantumGroup

/-- A quantum Serre element of exponent `n ≥ 2` vanishes on `x`, `y` when `x ^ 2 = 0` and, in
the case `n = 2`, also `x y x = 0`: every monomial `x ^ (n - l) y x ^ l` has a factor `x ^ 2`
or is `x y x` with `n = 2`. -/
theorem qSerre_eq_zero_of_mul_self_eq_zero {k : Type*} [CommRing k] {A : Type*} [Ring A]
    [Algebra k A] (v : kˣ) {n : ℕ} (hn : 2 ≤ n) (x y : A) (h1 : x * x = 0)
    (h2 : n = 2 → x * y * x = 0) : qSerre k v n x y = 0 := by
  unfold qSerre
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' : l < n + 1 := Finset.mem_range.mp hl
  have hx2 : x ^ 2 = 0 := by rw [pow_two, h1]
  by_cases h : 2 ≤ l
  · rw [pow_eq_zero_of_le h hx2, mul_zero, smul_zero]
  · by_cases h' : 2 ≤ n - l
    · rw [pow_eq_zero_of_le h' hx2, zero_mul, zero_mul, smul_zero]
    · have hn2 : n = 2 := by omega
      have hl1 : l = 1 := by omega
      subst hn2 hl1
      have h3 : x ^ (2 - 1) * y * x ^ 1 = 0 := by simpa using h2 rfl
      rw [h3, smul_zero]

namespace B2Spin

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrices of `E_0`, `E_1` in the spin representation: `e_(01) + e_(23)` and `e_(12)`. -/
def E (i : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  ![Matrix.single 0 1 1 + Matrix.single 2 3 1, Matrix.single 1 2 1] i

/-- The matrices of `F_0`, `F_1` in the spin representation: `e_(10) + e_(32)` and `e_(21)`. -/
def F (i : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  ![Matrix.single 1 0 1 + Matrix.single 3 2 1, Matrix.single 2 1 1] i

variable (v : Rˣ)

/-- The matrices of `K_0`, `K_1` in the spin representation: `diag (v, v⁻¹, v, v⁻¹)` and
`diag (1, v², v⁻², 1)`. -/
def K (i : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  ![Matrix.diagonal ![(v : R), ((v⁻¹ : Rˣ) : R), (v : R), ((v⁻¹ : Rˣ) : R)],
    Matrix.diagonal ![1, ((v ^ 2 : Rˣ) : R), (((v ^ 2)⁻¹ : Rˣ) : R), 1]] i

/-- The matrices of `K_0⁻¹`, `K_1⁻¹` in the spin representation. -/
def Kinv (i : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  ![Matrix.diagonal ![((v⁻¹ : Rˣ) : R), (v : R), ((v⁻¹ : Rˣ) : R), (v : R)],
    Matrix.diagonal ![1, (((v ^ 2)⁻¹ : Rˣ) : R), ((v ^ 2 : Rˣ) : R), 1]] i

/-- `K_i K_i⁻¹ = 1`. -/
theorem K_mul_Kinv (i : Fin 2) : K v i * Kinv v i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, ← mul_pow]

/-- `K_i⁻¹ K_i = 1`. -/
theorem Kinv_mul_K (i : Fin 2) : Kinv v i * K v i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, ← mul_pow]

/-- The `K_i` commute. -/
theorem K_mul_K_comm (i j : Fin 2) : K v i * K v j = K v j * K v i := by
  fin_cases i <;> fin_cases j <;> simp [K, Matrix.diagonal_mul_diagonal, mul_comm]

/-- `K_i E_j = v_i ^ (a i j) E_j K_i`, with `a` the Cartan matrix of type `B₂`, `v_0 = v` and
`v_1 = v²`. -/
theorem K_mul_E (i j : Fin 2) :
    K v i * E j = (((v ^ CartanDatum.typeB2.d i) ^ CartanDatum.typeB2.cartan i j : Rˣ) : R) •
      (E j * K v i) := by
  have h00 : CartanDatum.typeB2.cartan 0 0 = 2 := by decide
  have h01 : CartanDatum.typeB2.cartan 0 1 = -2 := by decide
  have h10 : CartanDatum.typeB2.cartan 1 0 = -1 := by decide
  have h11 : CartanDatum.typeB2.cartan 1 1 = 2 := by decide
  have d0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have d1 : CartanDatum.typeB2.d 1 = 2 := rfl
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, E, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
      h00, h01, h10, h11, d0, d1, zpow_neg, pow_two, mul_assoc]

/-- `K_i F_j = v_i ^ (-a i j) F_j K_i`, with `a` the Cartan matrix of type `B₂`, `v_0 = v` and
`v_1 = v²`. -/
theorem K_mul_F (i j : Fin 2) :
    K v i * F j = (((v ^ CartanDatum.typeB2.d i) ^ (-CartanDatum.typeB2.cartan i j) : Rˣ) : R) •
      (F j * K v i) := by
  have h00 : CartanDatum.typeB2.cartan 0 0 = 2 := by decide
  have h01 : CartanDatum.typeB2.cartan 0 1 = -2 := by decide
  have h10 : CartanDatum.typeB2.cartan 1 0 = -1 := by decide
  have h11 : CartanDatum.typeB2.cartan 1 1 = 2 := by decide
  have d0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have d1 : CartanDatum.typeB2.d 1 = 2 := rfl
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, F, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
      h00, h01, h10, h11, d0, d1, zpow_neg, pow_two, mul_assoc]

/-- The commutator relation without division:
`(v_i - v_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, with `v_0 = v` and `v_1 = v²`. -/
theorem commutator (i : Fin 2) :
    (((v ^ CartanDatum.typeB2.d i : Rˣ) : R) - (((v ^ CartanDatum.typeB2.d i)⁻¹ : Rˣ) : R)) •
      (E i * F i - F i * E i) = K v i - Kinv v i := by
  have d0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have d1 : CartanDatum.typeB2.d 1 = 2 := rfl
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [K, Kinv, E, F, Matrix.mul_apply, Matrix.single_apply, d0, d1]

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_of_ne {i j : Fin 2} (h : i ≠ j) :
    E i * F j = (F j * E i : Matrix (Fin 4) (Fin 4) R) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | simp [E, F, Matrix.add_mul, Matrix.mul_add]

/-- `E_i ^ 2 = 0`. -/
theorem E_mul_E_self (i : Fin 2) : E i * E i = (0 : Matrix (Fin 4) (Fin 4) R) := by
  fin_cases i <;> simp [E, Matrix.add_mul, Matrix.mul_add]

/-- `F_i ^ 2 = 0`. -/
theorem F_mul_F_self (i : Fin 2) : F i * F i = (0 : Matrix (Fin 4) (Fin 4) R) := by
  fin_cases i <;> simp [F, Matrix.add_mul, Matrix.mul_add]

/-- `E_1 E_0 E_1 = 0`. -/
theorem E_one_mul_E_zero_mul_E_one : E 1 * E 0 * E 1 = (0 : Matrix (Fin 4) (Fin 4) R) := by
  simp [E, Matrix.mul_add]

/-- `F_1 F_0 F_1 = 0`. -/
theorem F_one_mul_F_zero_mul_F_one : F 1 * F 0 * F 1 = (0 : Matrix (Fin 4) (Fin 4) R) := by
  simp [F, Matrix.mul_add]

section Rep

variable {k : Type*} [Field k] (q : kˣ) (hq : (q : k) ^ 4 ≠ 1)

include hq in
/-- For `q ^ 4 ≠ 1` the parameters `q_i = q ^ d i` of type `B₂` have `q_i - q_i⁻¹ ≠ 0`. -/
theorem param_sub_inv_ne_zero (i : Fin 2) :
    ((q ^ CartanDatum.typeB2.d i : kˣ) : k) - (((q ^ CartanDatum.typeB2.d i)⁻¹ : kˣ) : k) ≠ 0 := by
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  have d0 : CartanDatum.typeB2.d 0 = 1 := rfl
  have d1 : CartanDatum.typeB2.d 1 = 2 := rfl
  intro h
  apply hq
  fin_cases i
  · simp only [Fin.zero_eta, d0, pow_one, Units.val_inv_eq_inv_val] at h
    field_simp at h
    have h2 : (q : k) ^ 2 = 1 := by linear_combination h
    calc (q : k) ^ 4 = ((q : k) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h2, one_pow]
  · simp only [Fin.mk_one, d1, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h
    field_simp at h
    linear_combination h

/-- The spin representation of the quantum group of type `B₂`: the algebra map from the quantum
group of `CartanDatum.typeB2`, with torus the root lattice, to the matrices of size four with
`E_i ↦ B2Spin.E i`, `F_i ↦ B2Spin.F i` and `K_i ↦ B2Spin.K q i`.  It needs `q ^ 4 ≠ 1`. -/
noncomputable def rep :
    Uq k q (RootDatum.rootLattice CartanDatum.typeB2) →ₐ[k] Matrix (Fin 4) (Fin 4) k :=
  Uq.liftRootLattice (fun i => E i) (fun i => F i)
    (fun i => ⟨K q i, Kinv q i, K_mul_Kinv q i, Kinv_mul_K q i⟩)
    (fun i j => Units.ext (K_mul_K_comm q i j))
    (fun i j => by
      show K q i * E j * Kinv q i = _
      rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one])
    (fun i j => by
      show K q i * F j * Kinv q i = _
      rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one])
    (fun i => by
      show _ = _ • (K q i - Kinv q i)
      rw [← commutator, smul_smul, inv_mul_cancel₀ (param_sub_inv_ne_zero q hq i), one_smul])
    (fun i j hij => E_mul_F_of_ne hij)
    (fun i j hij => by
      have hn : 2 ≤ CartanDatum.typeB2.serreExp i j := by
        revert i j
        decide
      refine qSerre_eq_zero_of_mul_self_eq_zero _ hn _ _ (E_mul_E_self i) ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun h => absurd h (by decide)
      · exact fun _ => E_one_mul_E_zero_mul_E_one
      · exact absurd rfl hij)
    (fun i j hij => by
      have hn : 2 ≤ CartanDatum.typeB2.serreExp i j := by
        revert i j
        decide
      refine qSerre_eq_zero_of_mul_self_eq_zero _ hn _ _ (F_mul_F_self i) ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact fun h => absurd h (by decide)
      · exact fun _ => F_one_mul_F_zero_mul_F_one
      · exact absurd rfl hij)

/-- The spin representation sends `E_i` to the matrix `B2Spin.E i`. -/
@[simp]
theorem rep_E (i : Fin 2) : rep q hq (Uq.E k q _ i) = E i :=
  Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i

/-- The spin representation sends `F_i` to the matrix `B2Spin.F i`. -/
@[simp]
theorem rep_F (i : Fin 2) : rep q hq (Uq.F k q _ i) = F i :=
  Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i

/-- The spin representation sends `K_i` to the matrix `B2Spin.K q i`. -/
@[simp]
theorem rep_K (i : Fin 2) : rep q hq (Uq.K k q _ (Finsupp.single i 1)) = K q i :=
  Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i

end Rep

end B2Spin

end QuantumGroup
