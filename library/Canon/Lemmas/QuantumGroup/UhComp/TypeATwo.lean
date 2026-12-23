/-
The h-adic quantum group of type A₂ with a parameter for each component: the vector
representation, its tensor square, and the coefficient of the quantum Serre relation.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Hopf
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.SerreTwo
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The algebra `UhComp.ofSeries` in type `A₂`

The Dynkin diagram of type `A₂` has two joined nodes, hence one component, and the quantum Serre
relation between its two generators `E_0`, `E_1` has degree two:
`E_0² E_1 - (q + q⁻¹) E_0 E_1 E_0 + E_1 E_0² = 0`.

On `k⟦X⟧³` the matrix units `E_0 ↦ e_(01)`, `E_1 ↦ e_(12)`, `F_0 ↦ e_(10)`, `F_1 ↦ e_(21)` and
the diagonal matrices `H_0 ↦ diag (1, -1, 0)`, `H_1 ↦ diag (0, 1, -1)` satisfy the defining
relations of `QuantumGroup.UhComp.ofSeries k (CartanDatum.typeA 2) t`, for every family `t`.  In
this vector representation `E_0 E_1` is `e_(02)` and `E_1 E_0` is `0`, so the generators of the two
joined nodes do not commute.  In its tensor square, formed with the coproduct, the three monomials
`E_0² E_1`, `E_0 E_1 E_0`, `E_1 E_0²` send `e_1 ⊗ e_2` to `(q² + 1)`, `q` and `0` times `e_0 ⊗ e_0`:
the coefficient `q + q⁻¹` of the Serre relation is the only one for which the relation holds.

## Main definitions

* `QuantumGroup.Sl3Vector.tensorE`: the matrices of `E_0`, `E_1` on the tensor square of the
  vector representation of quantum `𝔰𝔩₃`.
* `QuantumGroup.UhComp.ofSeries.vectorRepA2`: the vector representation of `UhComp.ofSeries` in type
  `A₂`.

## Main statements

* `QuantumGroup.UhComp.ofSeries.qSerre_E_of_cartan_eq_neg_one`,
  `QuantumGroup.UhComp.ofSeries.qSerre_F_of_cartan_eq_neg_one`: the Serre relations of two nodes
  with `a_ij = -1`, written out.
* `QuantumGroup.UhComp.ofSeries.E_zero_mul_E_one_ne`: in type `A₂`, `E_0 E_1 ≠ E_1 E_0`.
* `QuantumGroup.UhComp.ofSeries.eq_of_serre_smul_eq_zero`: in type `A₂`, the relation
  `E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` holds only for `c = q + q⁻¹`.
-/

namespace QuantumGroup

open PowerSeries

namespace Sl3Vector

open Matrix Kronecker

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The matrices of `E_0`, `E_1` on the tensor square of the vector representation of quantum
`𝔰𝔩₃`, for the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
def tensorE (i : Fin 2) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R :=
  E i ⊗ₖ 1 + K v i ⊗ₖ E i

/-- On the tensor square of the vector representation the element
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0²` sends `e_1 ⊗ e_2` to `(v² + 1 - c v) • e_0 ⊗ e_0` plus
other basis vectors. -/
theorem serre_tensorE_apply (c : R) :
    (tensorE v 0 ^ 2 * tensorE v 1 - c • (tensorE v 0 * tensorE v 1 * tensorE v 0) +
      tensorE v 1 * tensorE v 0 ^ 2) (0, 0) (1, 2) = (v : R) ^ 2 + 1 - c * v := by
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  simp [tensorE, E, K, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  linear_combination hv

end Sl3Vector

namespace CartanDatum

/-- The two nodes of the Dynkin diagram of type `A₂` are joined: they lie in one component. -/
theorem typeA_two_component_eq (i j : Fin 2) :
    (typeA 2).component i = (typeA 2).component j := by
  have h : (typeA 2).component 0 = (typeA 2).component 1 :=
    (typeA 2).component_eq_of_cartan_ne_zero (i := 0) (j := 1) (by decide)
  fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm

end CartanDatum

namespace UhComp.ofSeries

open CartanDatum

section Serre

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The quantum Serre relation of two nodes with `a_ij = -1`, written out:
`E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`, with `q_i = q ^ d_i` and `q = e^{t h}` for
the parameter `t` of the component of `i`. -/
theorem qSerre_E_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    E k C t i ^ 2 * E k C t j -
        (((UhB.q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (E k C t i * E k C t j * E k C t i) +
      E k C t j * E k C t i ^ 2 = 0 := by
  have hn : C.serreExp i j = 2 := by
    rw [CartanDatum.serreExp, h]
    rfl
  rw [← qSerre_exp_two, ← hn]
  exact qSerre_E k C t hij

/-- The quantum Serre relation of two nodes with `a_ij = -1`, written out:
`F_i² F_j - (q_i + q_i⁻¹) F_i F_j F_i + F_j F_i² = 0`, with `q_i = q ^ d_i` and `q = e^{t h}` for
the parameter `t` of the component of `i`. -/
theorem qSerre_F_of_cartan_eq_neg_one {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    F k C t i ^ 2 * F k C t j -
        (((UhB.q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (F k C t i * F k C t j * F k C t i) +
      F k C t j * F k C t i ^ 2 = 0 := by
  have hn : C.serreExp i j = 2 := by
    rw [CartanDatum.serreExp, h]
    rfl
  rw [← qSerre_exp_two, ← hn]
  exact qSerre_F k C t hij

end Serre

section TypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : (typeA 2).Component → k⟦X⟧)

/-- The matrices of the vector representation satisfy the defining relations of the algebra
`UhComp.ofSeries` of type `A₂`, for every family of parameters. -/
theorem typeA2_relations :
    ∀ r ∈ relators k (typeA 2) t,
      UhB.preEval k (Sl3Vector.E : Fin 2 → Matrix (Fin 3) (Fin 3) k⟦X⟧) Sl3Vector.F
        (UhB.vectorH k) r = 0 := by
  have hexp : ∀ i j : Fin 2, i ≠ j → (typeA 2).serreExp i j = 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => Sl3Vector.E_mul_F_of_ne hij) (fun i j hij => ?_)
    (fun i j hij => ?_)
  · rw [UhB.vectorH, UhB.vectorH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, UhB.vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [UhB.vectorWeight, Sl3Vector.E, CartanDatum.typeA, CartanDatum.ofSymm,
        CartanMatrix.A] <;>
      norm_num
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, UhB.vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.neg_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [UhB.vectorWeight, Sl3Vector.F, CartanDatum.typeA, CartanDatum.ofSymm,
        CartanMatrix.A] <;>
      norm_num
  · rw [UhB.vectorH, UhB.cartanEval_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [UhB.vectorWeight, Sl3Vector.E, Sl3Vector.F, UhB.map_eval_one_cartanSeries,
        UhB.map_eval_neg_one_cartanSeries, UhB.map_eval_zero_cartanSeries]
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.E_mul_E_self i)
      (Sl3Vector.E_mul_E_mul_E i j)
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.F_mul_F_self i)
      (Sl3Vector.F_mul_F_mul_F i j)

/-- The vector representation of the algebra `UhComp.ofSeries` of type `A₂`, for every family of
parameters: the algebra homomorphism to the `3 × 3` matrices over `k⟦X⟧` with
`E_i ↦ Sl3Vector.E i`, `F_i ↦ Sl3Vector.F i` and `H_i ↦ UhB.vectorH k i`. -/
noncomputable def vectorRepA2 :
    ofSeries k (typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧ :=
  lift k (typeA 2) t _ _ _ (typeA2_relations k t)

theorem vectorRepA2_E (i : Fin 2) : vectorRepA2 k t (E k (typeA 2) t i) = Sl3Vector.E i :=
  lift_E _ _ _ _ i

theorem vectorRepA2_F (i : Fin 2) : vectorRepA2 k t (F k (typeA 2) t i) = Sl3Vector.F i :=
  lift_F _ _ _ _ i

theorem vectorRepA2_H (i : Fin 2) : vectorRepA2 k t (H k (typeA 2) t i) = UhB.vectorH k i :=
  lift_H _ _ _ _ i

/-- In the vector representation `K_0` and `K_1` act by `diag (q, q⁻¹, 1)` and
`diag (1, q, q⁻¹)`, where `q = e^{t h}` for the parameter `t` of the component of the two
nodes. -/
theorem vectorRepA2_K (i : Fin 2) :
    vectorRepA2 k t (K k (typeA 2) t i : ofSeries k (typeA 2) t) =
      Sl3Vector.K (UhB.q k (t ((typeA 2).component 0))) i := by
  have hd : (typeA 2).d i = 1 := rfl
  have hc : t ((typeA 2).component i) = t ((typeA 2).component 0) :=
    congrArg t (typeA_two_component_eq i 0)
  rw [K_val, map_cartan, vectorRepA2_H, UhB.vectorH, UhB.cartanEval_diagonal, hd, one_smul, hc]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [Sl3Vector.K, UhB.vectorWeight, UhB.map_eval_exp_subst_cartanArg, UhB.q_val,
      UhB.q_inv_val, UhB.exp_subst_zero]

/-- In type `A₂` the generators `E_0` and `E_1` of the two joined nodes do not commute. -/
theorem E_zero_mul_E_one_ne [Nontrivial k] :
    E k (typeA 2) t 0 * E k (typeA 2) t 1 ≠ E k (typeA 2) t 1 * E k (typeA 2) t 0 := by
  intro h
  have h1 := congrArg (vectorRepA2 k t) h
  rw [map_mul, map_mul, vectorRepA2_E, vectorRepA2_E] at h1
  exact Sl3Vector.E_zero_mul_E_one_ne h1

/-- The tensor square of the vector representation of the algebra `UhComp.ofSeries` of type `A₂`,
formed with the coproduct: a representation on `k⟦X⟧³ ⊗ k⟦X⟧³`. -/
noncomputable def tensorRepA2 :
    ofSeries k (typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧ :=
  (Hadic.tensorRep k (vectorRepA2 k t) (vectorRepA2 k t)).comp (comul k (typeA 2) t)

/-- In the tensor square of the vector representation `E_i` acts by `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem tensorRepA2_E (i : Fin 2) :
    tensorRepA2 k t (E k (typeA 2) t i) =
      Sl3Vector.tensorE (UhB.q k (t ((typeA 2).component 0))) i := by
  rw [tensorRepA2, AlgHom.comp_apply, comul_E, map_add, Hadic.tensorRep_tmul,
    Hadic.tensorRep_tmul, map_one, vectorRepA2_E, vectorRepA2_K]
  rfl

/-- In type `A₂` the coefficient of the quantum Serre relation is forced: the relation
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` holds only for `c = q + q⁻¹`, where `q = e^{t h}` for
the parameter `t` of the component of the two nodes. -/
theorem eq_of_serre_smul_eq_zero (c : k⟦X⟧)
    (h : E k (typeA 2) t 0 ^ 2 * E k (typeA 2) t 1 -
        c • (E k (typeA 2) t 0 * E k (typeA 2) t 1 * E k (typeA 2) t 0) +
      E k (typeA 2) t 1 * E k (typeA 2) t 0 ^ 2 = 0) :
    c = ((UhB.q k (t ((typeA 2).component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) +
      (((UhB.q k (t ((typeA 2).component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have h1 := congrArg (tensorRepA2 k t) h
  simp only [map_add, map_sub, map_mul, map_pow, map_smul, map_zero, tensorRepA2_E] at h1
  have h2 := congrFun (congrFun h1 (0, 0)) (1, 2)
  rw [Sl3Vector.serre_tensorE_apply, Matrix.zero_apply] at h2
  have hq : ((UhB.q k (t ((typeA 2).component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((UhB.q k (t ((typeA 2).component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  linear_combination (-(((UhB.q k (t ((typeA 2).component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) * h2 -
    (c - ((UhB.q k (t ((typeA 2).component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧)) * hq

end TypeA2

end UhComp.ofSeries

end QuantumGroup
