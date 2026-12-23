/-
The h-adic quantum group of type A₁ × A₁ with a parameter for each of the two components, and a
four-dimensional representation that reads the two parameters off.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Lemmas.QuantumGroup.UhComp.PairMatrices

/-!
# The algebra `UhComp.ofSeries` in type `A₁ × A₁`

The Cartan datum of type `A₁ × A₁` has two vertices and no edge, so its Dynkin diagram has two
components and a family of parameters for `QuantumGroup.UhComp.ofSeries` is a pair of power series.
On the tensor square of `k⟦X⟧²` the first pair of generators acts on the first factor and the second
pair on the second, by the matrices of the vector representation of `𝔰𝔩₂`.  In this representation
`K_0` and `K_1` are diagonal with the entries `q₀^{±1}` and `q₁^{±1}`, where `q₀` and `q₁` are the
exponentials of the parameters of the two components: each node is deformed by the parameter of its
own component, and the two parameters are independent.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.pairRep`: the representation on `k⟦X⟧² ⊗ k⟦X⟧²`.

## Main statements

* `QuantumGroup.UhComp.ofSeries.pairRep_K_zero`, `QuantumGroup.UhComp.ofSeries.pairRep_K_one`: the
  matrices of `K_0` and `K_1`; `QuantumGroup.UhComp.ofSeries.exists_rep_typeA1A1`: the existence
  statement.
* `QuantumGroup.UhComp.ofSeries.coeff_one_pairRep_K_zero`,
  `QuantumGroup.UhComp.ofSeries.coeff_one_pairRep_K_one`: their linear terms are the constant terms
  of the parameters of the two components.
* `QuantumGroup.UhComp.ofSeries.exists_coeff_one_pairRep_K`: the two parameters are independent.
* `QuantumGroup.UhComp.ofSeries.E_zero_mul_E_one`,
  `QuantumGroup.UhComp.ofSeries.E_zero_mul_E_one_ne_zero`: the generators of the two components
  commute, and their product is not zero.
-/

namespace QuantumGroup

open PowerSeries Kronecker

namespace UhComp.ofSeries

open CartanDatum

section TypeA1A1

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : typeA1A1.Component → k⟦X⟧)

/-- The matrices `pairE`, `pairF`, `pairH` satisfy the defining relations of the algebra
`UhComp.ofSeries` of type `A₁ × A₁`, for every pair of parameters. -/
theorem typeA1A1_relations :
    ∀ r ∈ relators k typeA1A1 t,
      UhB.preEval k (pairE k⟦X⟧) (pairF k⟦X⟧) (pairH k⟦X⟧) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ pairH_mul_pairH (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => pairE_mul_pairF_of_ne hij) (fun i j hij => ?_)
    (fun i j hij => ?_)
  · rw [pairH_mul_pairE, add_sub_cancel_left]
  · rw [← pairH_mul_pairF i j, sub_add_cancel_left]
  · rw [cartanEval_pairH_cartanSeries, pairE_mul_pairF, add_sub_cancel_left]
  · rw [typeA1A1_serreExp_of_ne hij, qSerre_one_eq, pairE_mul_pairE, sub_self]
  · rw [typeA1A1_serreExp_of_ne hij, qSerre_one_eq, pairF_mul_pairF, sub_self]

/-- The representation of the algebra `UhComp.ofSeries` of type `A₁ × A₁` on the tensor square of
`k⟦X⟧²`, for every pair of parameters: the algebra homomorphism to the matrices over `k⟦X⟧`
indexed by `Fin 2 × Fin 2` with `E_i ↦ pairE i`, `F_i ↦ pairF i`, `H_i ↦ pairH i`. -/
noncomputable def pairRep :
    ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧ :=
  lift k typeA1A1 t _ _ _ (typeA1A1_relations k t)

theorem pairRep_E (i : Fin 2) : pairRep k t (E k typeA1A1 t i) = pairE k⟦X⟧ i :=
  lift_E _ _ _ _ i

theorem pairRep_F (i : Fin 2) : pairRep k t (F k typeA1A1 t i) = pairF k⟦X⟧ i :=
  lift_F _ _ _ _ i

theorem pairRep_H (i : Fin 2) : pairRep k t (H k typeA1A1 t i) = pairH k⟦X⟧ i :=
  lift_H _ _ _ _ i

/-- A representation on the tensor square of `k⟦X⟧²` in which `H_0` acts by `pairH 0` sends
`K_0` to `diag (q₀, q₀⁻¹)` on the first factor, where `q₀ = e^{t₀ h}` is the parameter of the
component of the vertex `0`. -/
theorem map_K_zero_of_map_H
    (ρ : ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hH : ρ (H k typeA1A1 t 0) = pairH k⟦X⟧ 0) :
    ρ (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) =
      !![((UhB.q k (t (typeA1A1.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
        0, (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] ⊗ₖ 1 := by
  rw [K_val, map_cartan, hH, cartanEval_pairH_zero_exp, typeA1A1_d, one_smul, UhB.q_val,
    UhB.q_inv_val]

/-- A representation on the tensor square of `k⟦X⟧²` in which `H_1` acts by `pairH 1` sends
`K_1` to `diag (q₁, q₁⁻¹)` on the second factor, where `q₁ = e^{t₁ h}` is the parameter of the
component of the vertex `1`. -/
theorem map_K_one_of_map_H
    (ρ : ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧)
    (hH : ρ (H k typeA1A1 t 1) = pairH k⟦X⟧ 1) :
    ρ (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) =
      1 ⊗ₖ !![((UhB.q k (t (typeA1A1.component 1)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
        0, (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  rw [K_val, map_cartan, hH, cartanEval_pairH_one_exp, typeA1A1_d, one_smul, UhB.q_val,
    UhB.q_inv_val]

/-- In the representation `pairRep` the element `K_0` is `diag (q₀, q₀⁻¹)` on the first factor,
where `q₀ = e^{t₀ h}` is the parameter of the component of the vertex `0`. -/
theorem pairRep_K_zero :
    pairRep k t (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) =
      !![((UhB.q k (t (typeA1A1.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
        0, (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] ⊗ₖ 1 :=
  map_K_zero_of_map_H k t _ (pairRep_H k t 0)

/-- In the representation `pairRep` the element `K_1` is `diag (q₁, q₁⁻¹)` on the second factor,
where `q₁ = e^{t₁ h}` is the parameter of the component of the vertex `1`. -/
theorem pairRep_K_one :
    pairRep k t (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) =
      1 ⊗ₖ !![((UhB.q k (t (typeA1A1.component 1)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
        0, (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] :=
  map_K_one_of_map_H k t _ (pairRep_H k t 1)

/-- For every pair of parameters the algebra `UhComp.ofSeries` of type `A₁ × A₁` has a
representation on the tensor square of `k⟦X⟧²` in which the generators act by the matrices `pairE`,
`pairF`, `pairH`, and `K_0`, `K_1` by `diag (q₀, q₀⁻¹)` on the first factor and `diag (q₁, q₁⁻¹)` on
the second, each at the parameter of its own component. -/
theorem exists_rep_typeA1A1 :
    ∃ ρ : ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧,
      (∀ i, ρ (E k typeA1A1 t i) = pairE k⟦X⟧ i) ∧ (∀ i, ρ (F k typeA1A1 t i) = pairF k⟦X⟧ i) ∧
      (∀ i, ρ (H k typeA1A1 t i) = pairH k⟦X⟧ i) ∧
      ρ (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) =
        !![((UhB.q k (t (typeA1A1.component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
          0, (((UhB.q k (t (typeA1A1.component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] ⊗ₖ 1 ∧
      ρ (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) =
        1 ⊗ₖ !![((UhB.q k (t (typeA1A1.component 1)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
          0, (((UhB.q k (t (typeA1A1.component 1)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] :=
  ⟨pairRep k t, pairRep_E k t, pairRep_F k t, pairRep_H k t, pairRep_K_zero k t,
    pairRep_K_one k t⟩

/-- The linear term of the first diagonal entry of `K_0` in the representation `pairRep` is the
constant term of the parameter of the component of the vertex `0`. -/
theorem coeff_one_pairRep_K_zero :
    coeff 1 (pairRep k t (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) =
      constantCoeff (t (typeA1A1.component 0)) := by
  have h := UhB.coeff_one_q_zpow (t (typeA1A1.component 0)) 1
  rw [zpow_one, Int.cast_one, one_mul] at h
  rw [pairRep_K_zero, ← h]
  simp

/-- The linear term of the first diagonal entry of `K_1` in the representation `pairRep` is the
constant term of the parameter of the component of the vertex `1`. -/
theorem coeff_one_pairRep_K_one :
    coeff 1 (pairRep k t (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) =
      constantCoeff (t (typeA1A1.component 1)) := by
  have h := UhB.coeff_one_q_zpow (t (typeA1A1.component 1)) 1
  rw [zpow_one, Int.cast_one, one_mul] at h
  rw [pairRep_K_one, ← h]
  simp

/-- The two parameters are independent: for any two scalars `a`, `b` there is a family of
parameters for which the linear terms of `K_0` and `K_1` in the representation `pairRep` are
`a` and `b`. -/
theorem exists_coeff_one_pairRep_K (a b : k) :
    ∃ t : typeA1A1.Component → k⟦X⟧,
      coeff 1 (pairRep k t (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = a ∧
      coeff 1 (pairRep k t (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = b := by
  obtain ⟨t, h0, h1⟩ := typeA1A1_exists_family (C a : k⟦X⟧) (C b)
  refine ⟨t, ?_, ?_⟩
  · rw [coeff_one_pairRep_K_zero, h0, constantCoeff_C]
  · rw [coeff_one_pairRep_K_one, h1, constantCoeff_C]

/-- The generators `E_0` and `E_1` of the two components commute. -/
theorem E_zero_mul_E_one :
    E k typeA1A1 t 0 * E k typeA1A1 t 1 = E k typeA1A1 t 1 * E k typeA1A1 t 0 := by
  have h := qSerre_E k typeA1A1 t (i := 0) (j := 1) (by decide)
  rwa [typeA1A1_serreExp_of_ne (by decide), qSerre_one_eq, sub_eq_zero] at h

/-- The generators `F_0` and `F_1` of the two components commute. -/
theorem F_zero_mul_F_one :
    F k typeA1A1 t 0 * F k typeA1A1 t 1 = F k typeA1A1 t 1 * F k typeA1A1 t 0 := by
  have h := qSerre_F k typeA1A1 t (i := 0) (j := 1) (by decide)
  rwa [typeA1A1_serreExp_of_ne (by decide), qSerre_one_eq, sub_eq_zero] at h

/-- In the representation `pairRep` the product `E_0 E_1` is the matrix `!![0, 1; 0, 0]` on both
factors. -/
theorem pairRep_E_zero_mul_E_one :
    pairRep k t (E k typeA1A1 t 0 * E k typeA1A1 t 1) = !![0, 1; 0, 0] ⊗ₖ !![0, 1; 0, 0] := by
  rw [map_mul, pairRep_E, pairRep_E]
  change !![0, 1; 0, 0] ⊗ₖ 1 * 1 ⊗ₖ !![0, 1; 0, 0] = _
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- The product `E_0 E_1` of the generators of the two components is not zero. -/
theorem E_zero_mul_E_one_ne_zero [Nontrivial k] :
    E k typeA1A1 t 0 * E k typeA1A1 t 1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (pairRep_E_zero_mul_E_one k t) (0, 0)) (1, 1)
  rw [h, map_zero] at h1
  simp at h1

end TypeA1A1

end UhComp.ofSeries

end QuantumGroup
