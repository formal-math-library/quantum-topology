/-
The h-adic quantum group of type B₂ with a parameter for each component: the spin
representation, its tensor square, and the quantum Serre relations of the long and the short node.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Hopf
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The algebra `UhComp.ofSeries` in type `B₂`

The Cartan datum `CartanDatum.typeB2` has the short simple root `α_0` (`d 0 = 1`, `a_01 = -2`)
and the long simple root `α_1` (`d 1 = 2`, `a_10 = -1`): the two nodes are joined, the parameters
`q_0 = q` and `q_1 = q²` differ, and the quantum Serre relations have degree three in `E_0` and
degree two in `E_1`.

On `k⟦X⟧⁴` the matrices `B2Spin.E`, `B2Spin.F` and the diagonal matrices
`H_0 ↦ diag (1, -1, 1, -1)`, `H_1 ↦ diag (0, 1, -1, 0)` satisfy the defining relations of
`QuantumGroup.UhComp.ofSeries k CartanDatum.typeB2 t`, for every family `t`: the spin
representation.  In its tensor square, formed with the coproduct, the images of `e_2 ⊗ e_2`
under the three monomials `E_1² E_0`, `E_1 E_0 E_1`, `E_0 E_1²` have the coefficients `0`, `1`
and `q² + q⁻²` at `e_0 ⊗ e_1`, so the coefficient `q_1 + q_1⁻¹` of the Serre relation of the long
node is the only one for which the relation holds; and no relation
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` of degree two holds at the short node.

## Main definitions

* `QuantumGroup.B2Spin.H`: the matrices of `H_0`, `H_1` in the spin representation.
* `QuantumGroup.B2Spin.tensorE`: the matrices of `E_0`, `E_1` on the tensor square of the spin
  representation.
* `QuantumGroup.UhComp.ofSeries.spinRepB2`: the spin representation of `UhComp.ofSeries` in type
  `B₂`.

## Main statements

* `QuantumGroup.UhComp.ofSeries.eq_of_serre_long_smul_eq_zero`: in type `B₂`, the relation
  `E_1² E_0 - c E_1 E_0 E_1 + E_0 E_1² = 0` holds only for `c = q² + q⁻²`.
* `QuantumGroup.UhComp.ofSeries.serre_short_smul_ne_zero`: in type `B₂`, the element
  `E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0²` is not `0`, for every `c`.
-/

namespace QuantumGroup

open PowerSeries

namespace B2Spin

open Matrix Kronecker

section Weight

variable (k : Type*) [CommRing k]

/-- The weights of `H_0` and `H_1` on the basis of the spin representation: `(1, -1, 1, -1)` and
`(0, 1, -1, 0)`. -/
def weight (i : Fin 2) : Fin 4 → k :=
  ![![1, -1, 1, -1], ![0, 1, -1, 0]] i

/-- The matrices of `H_0`, `H_1` in the spin representation: `diag (1, -1, 1, -1)` and
`diag (0, 1, -1, 0)`. -/
noncomputable def H (i : Fin 2) : Matrix (Fin 4) (Fin 4) k⟦X⟧ :=
  Matrix.diagonal fun a => (PowerSeries.C (weight k i a) : k⟦X⟧)

end Weight

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The matrices of `E_0`, `E_1` on the tensor square of the spin representation of the quantum
group of type `B₂`, for the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
def tensorE (i : Fin 2) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R :=
  E i ⊗ₖ 1 + K v i ⊗ₖ E i

/-- On the tensor square of the spin representation the image of `e_2 ⊗ e_2` under the element
`E_1² E_0 - c E_1 E_0 E_1 + E_0 E_1²` has the coefficient `v² + v⁻² - c` at `e_0 ⊗ e_1`. -/
theorem serre_long_tensorE_apply (c : R) :
    (tensorE v 1 ^ 2 * tensorE v 0 - c • (tensorE v 1 * tensorE v 0 * tensorE v 1) +
      tensorE v 0 * tensorE v 1 ^ 2) (0, 1) (2, 2) =
      ((v ^ 2 : Rˣ) : R) + (((v ^ 2)⁻¹ : Rˣ) : R) - c := by
  simp [tensorE, E, K, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
  ring

/-- On the tensor square of the spin representation the image of `e_2 ⊗ e_3` under the element
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0²` has the coefficient `v + v⁻¹ - c v` at `e_0 ⊗ e_2`. -/
theorem serre_short_tensorE_apply (c : R) :
    (tensorE v 0 ^ 2 * tensorE v 1 - c • (tensorE v 0 * tensorE v 1 * tensorE v 0) +
      tensorE v 1 * tensorE v 0 ^ 2) (0, 2) (2, 3) =
      (v : R) + ((v⁻¹ : Rˣ) : R) - c * v := by
  simp [tensorE, E, K, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]

/-- On the tensor square of the spin representation the image of `e_2 ⊗ e_3` under the element
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0²` has the coefficient `-c` at `e_2 ⊗ e_0`. -/
theorem serre_short_tensorE_apply' (c : R) :
    (tensorE v 0 ^ 2 * tensorE v 1 - c • (tensorE v 0 * tensorE v 1 * tensorE v 0) +
      tensorE v 1 * tensorE v 0 ^ 2) (2, 0) (2, 3) = -c := by
  simp [tensorE, E, K, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]

end B2Spin

namespace CartanDatum

/-- The two nodes of the Dynkin diagram of type `B₂` are joined: they lie in one component. -/
theorem typeB2_component_eq (i j : Fin 2) : typeB2.component i = typeB2.component j := by
  have h : typeB2.component 0 = typeB2.component 1 :=
    typeB2.component_eq_of_cartan_ne_zero (i := 0) (j := 1) (by decide)
  fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm

end CartanDatum

namespace UhComp.ofSeries

open CartanDatum

section TypeB2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : typeB2.Component → k⟦X⟧)

/-- The matrices of the spin representation satisfy the defining relations of the algebra
`UhComp.ofSeries` of type `B₂`, for every family of parameters. -/
theorem typeB2_relations :
    ∀ r ∈ relators k typeB2 t,
      UhB.preEval k (B2Spin.E : Fin 2 → Matrix (Fin 4) (Fin 4) k⟦X⟧) B2Spin.F (B2Spin.H k) r =
        0 := by
  have h00 : typeB2.cartan 0 0 = 2 := by decide
  have h01 : typeB2.cartan 0 1 = -2 := by decide
  have h10 : typeB2.cartan 1 0 = -1 := by decide
  have h11 : typeB2.cartan 1 1 = 2 := by decide
  have hn : ∀ i j : Fin 2, i ≠ j → 2 ≤ typeB2.serreExp i j := by decide
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => B2Spin.E_mul_F_of_ne hij) (fun i j hij => ?_)
    (fun i j hij => ?_)
  · rw [B2Spin.H, B2Spin.H, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, B2Spin.H, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [B2Spin.weight, B2Spin.E, h00, h01, h10, h11] <;>
      norm_num
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, B2Spin.H, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [B2Spin.weight, B2Spin.F, h00, h01, h10, h11] <;>
      norm_num
  · rw [B2Spin.H, UhB.cartanEval_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [B2Spin.weight, B2Spin.E, B2Spin.F, Matrix.mul_apply, Matrix.single_apply,
        UhB.map_eval_one_cartanSeries, UhB.map_eval_neg_one_cartanSeries,
        UhB.map_eval_zero_cartanSeries]
  · refine qSerre_eq_zero_of_mul_self_eq_zero _ (hn i j hij) _ _ (B2Spin.E_mul_E_self i) ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact fun h => absurd h (by decide)
    · exact fun _ => B2Spin.E_one_mul_E_zero_mul_E_one
    · exact absurd rfl hij
  · refine qSerre_eq_zero_of_mul_self_eq_zero _ (hn i j hij) _ _ (B2Spin.F_mul_F_self i) ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact fun h => absurd h (by decide)
    · exact fun _ => B2Spin.F_one_mul_F_zero_mul_F_one
    · exact absurd rfl hij

/-- The spin representation of the algebra `UhComp.ofSeries` of type `B₂`, for every family of
parameters: the algebra homomorphism to the `4 × 4` matrices over `k⟦X⟧` with
`E_i ↦ B2Spin.E i`, `F_i ↦ B2Spin.F i` and `H_i ↦ B2Spin.H k i`. -/
noncomputable def spinRepB2 :
    ofSeries k typeB2 t →ₐ[k⟦X⟧] Matrix (Fin 4) (Fin 4) k⟦X⟧ :=
  lift k typeB2 t _ _ _ (typeB2_relations k t)

theorem spinRepB2_E (i : Fin 2) : spinRepB2 k t (E k typeB2 t i) = B2Spin.E i :=
  lift_E _ _ _ _ i

theorem spinRepB2_F (i : Fin 2) : spinRepB2 k t (F k typeB2 t i) = B2Spin.F i :=
  lift_F _ _ _ _ i

theorem spinRepB2_H (i : Fin 2) : spinRepB2 k t (H k typeB2 t i) = B2Spin.H k i :=
  lift_H _ _ _ _ i

/-- In the spin representation `K_0` and `K_1` act by `diag (q, q⁻¹, q, q⁻¹)` and
`diag (1, q², q⁻², 1)`, where `q = e^{t h}` for the parameter `t` of the component of the two
nodes. -/
theorem spinRepB2_K (i : Fin 2) :
    spinRepB2 k t (K k typeB2 t i : ofSeries k typeB2 t) =
      B2Spin.K (UhB.q k (t (typeB2.component 0))) i := by
  have hc : t (typeB2.component i) = t (typeB2.component 0) :=
    congrArg t (typeB2_component_eq i 0)
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  rw [K_val, map_cartan, spinRepB2_H, B2Spin.H, UhB.cartanEval_diagonal, hc]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [B2Spin.K, B2Spin.weight, UhB.map_eval_exp_subst_cartanArg, ← UhB.q_nsmul_eq, UhB.q_val,
      UhB.q_inv_val, UhB.exp_subst_zero, d0, d1]

/-- The tensor square of the spin representation of the algebra `UhComp.ofSeries` of type `B₂`,
formed with the coproduct: a representation on `k⟦X⟧⁴ ⊗ k⟦X⟧⁴`. -/
noncomputable def tensorRepB2 :
    ofSeries k typeB2 t →ₐ[k⟦X⟧] Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) k⟦X⟧ :=
  (Hadic.tensorRep k (spinRepB2 k t) (spinRepB2 k t)).comp (comul k typeB2 t)

/-- In the tensor square of the spin representation `E_i` acts by `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem tensorRepB2_E (i : Fin 2) :
    tensorRepB2 k t (E k typeB2 t i) =
      B2Spin.tensorE (UhB.q k (t (typeB2.component 0))) i := by
  rw [tensorRepB2, AlgHom.comp_apply, comul_E, map_add, Hadic.tensorRep_tmul,
    Hadic.tensorRep_tmul, map_one, spinRepB2_E, spinRepB2_K]
  rfl

/-- In type `B₂` the coefficient of the quantum Serre relation of the long node is forced: the
relation `E_1² E_0 - c E_1 E_0 E_1 + E_0 E_1² = 0` holds only for `c = q² + q⁻²`, where
`q = e^{t h}` for the parameter `t` of the component of the two nodes. -/
theorem eq_of_serre_long_smul_eq_zero (c : k⟦X⟧)
    (h : E k typeB2 t 1 ^ 2 * E k typeB2 t 0 -
        c • (E k typeB2 t 1 * E k typeB2 t 0 * E k typeB2 t 1) +
      E k typeB2 t 0 * E k typeB2 t 1 ^ 2 = 0) :
    c = ((UhB.q k (t (typeB2.component 0)) ^ 2 : (k⟦X⟧)ˣ) : k⟦X⟧) +
      (((UhB.q k (t (typeB2.component 0)) ^ 2)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have h1 := congrArg (tensorRepB2 k t) h
  simp only [map_add, map_sub, map_mul, map_pow, map_smul, map_zero, tensorRepB2_E] at h1
  have h2 := congrFun (congrFun h1 (0, 1)) (2, 2)
  rw [B2Spin.serre_long_tensorE_apply, Matrix.zero_apply] at h2
  linear_combination -h2

/-- In type `B₂` no relation of degree two holds at the short node: the element
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0²` is not `0`, for every scalar `c`. -/
theorem serre_short_smul_ne_zero [Nontrivial k] (c : k⟦X⟧) :
    E k typeB2 t 0 ^ 2 * E k typeB2 t 1 -
        c • (E k typeB2 t 0 * E k typeB2 t 1 * E k typeB2 t 0) +
      E k typeB2 t 1 * E k typeB2 t 0 ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg (tensorRepB2 k t) h
  simp only [map_add, map_sub, map_mul, map_pow, map_smul, map_zero, tensorRepB2_E] at h1
  have h2 := congrFun (congrFun h1 (0, 2)) (2, 3)
  have h3 := congrFun (congrFun h1 (2, 0)) (2, 3)
  rw [B2Spin.serre_short_tensorE_apply, Matrix.zero_apply] at h2
  rw [B2Spin.serre_short_tensorE_apply', Matrix.zero_apply] at h3
  have hc : c = 0 := neg_eq_zero.mp h3
  rw [hc, zero_mul, sub_zero] at h2
  have hq : ((UhB.q k (t (typeB2.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) *
      (((UhB.q k (t (typeB2.component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  have h4 : ((UhB.q k (t (typeB2.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) ^ 2 + 1 = 0 := by
    linear_combination ((UhB.q k (t (typeB2.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) * h2 - hq
  have hq0 : constantCoeff ((UhB.q k (t (typeB2.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact UhB.q_coeff_zero k _
  have h5 := congrArg constantCoeff h4
  rw [map_add, map_pow, hq0, one_pow, map_one, map_zero] at h5
  have h6 : (algebraMap ℚ k) 2 = 0 := by
    rw [map_ofNat]
    linear_combination h5
  exact two_ne_zero ((algebraMap ℚ k).injective (h6.trans (map_zero _).symm))

end TypeB2

end UhComp.ofSeries

end QuantumGroup
