/-
The standard basis of the vector representation of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The standard basis of the vector representation of quantum `sl₂`

* `WeightRep.vectorBasis k q`: the basis `b 0`, `b 1` of the vector representation, of the weights
  `1` and `-1`.
* `WeightRep.E_vectorBasis_zero` and the lemmas after it: the operators of the quantum group on the
  basis vectors.
* `WeightRep.tensorE_vectorTensor`, `WeightRep.tensorF_vectorTensor`: the operators `E` and `F` on
  the tensor square in coordinates.
-/

universe u

open TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The standard basis of the vector representation of quantum `sl₂`. -/
def vectorBasis : Module.Basis (Fin 2) k (vectorRep k q).V := Pi.basisFun k (Fin 2)

/-- The coordinates of a basis vector. -/
theorem vectorBasis_apply (i j : Fin 2) :
    (vectorBasis k q i : Fin 2 → k) j = if j = i then 1 else 0 :=
  (congrFun (Pi.basisFun_apply k (Fin 2) i) j).trans (Pi.single_apply i (1 : k) j)

/-- The first basis vector has the weight `1`. -/
theorem vectorBasis_zero_mem : vectorBasis k q 0 ∈ (vectorRep k q).weight 1 :=
  (mem_vectorRep_weight k q).2 ⟨fun h => (h rfl).elim, fun _ => vectorBasis_apply k q 0 1⟩

/-- The second basis vector has the weight `-1`. -/
theorem vectorBasis_one_mem : vectorBasis k q 1 ∈ (vectorRep k q).weight (-1) :=
  (mem_vectorRep_weight k q).2 ⟨fun _ => vectorBasis_apply k q 1 0, fun h => (h rfl).elim⟩

/-- The operator `E` sends the first basis vector to `0`. -/
theorem E_vectorBasis_zero (i : Unit) : (vectorRep k q).E i (vectorBasis k q 0) = 0 :=
  (vectorRep_E k q i _).trans <| funext fun j => by
    rw [vectorBasis_apply]
    fin_cases j <;> rfl

/-- The operator `E` sends the second basis vector to the first. -/
theorem E_vectorBasis_one (i : Unit) :
    (vectorRep k q).E i (vectorBasis k q 1) = vectorBasis k q 0 :=
  (vectorRep_E k q i _).trans <| funext fun j => by
    rw [vectorBasis_apply, vectorBasis_apply]
    fin_cases j <;> rfl

/-- The operator `F` sends the first basis vector to the second. -/
theorem F_vectorBasis_zero (i : Unit) :
    (vectorRep k q).F i (vectorBasis k q 0) = vectorBasis k q 1 :=
  (vectorRep_F k q i _).trans <| funext fun j => by
    rw [vectorBasis_apply, vectorBasis_apply]
    fin_cases j <;> rfl

/-- The operator `F` sends the second basis vector to `0`. -/
theorem F_vectorBasis_one (i : Unit) : (vectorRep k q).F i (vectorBasis k q 1) = 0 :=
  (vectorRep_F k q i _).trans <| funext fun j => by
    rw [vectorBasis_apply]
    fin_cases j <;> rfl

/-- The element `K_μ` on the first basis vector. -/
theorem K_vectorBasis_zero (μ : ℤ →+ ℤ) :
    (vectorRep k q).K μ (vectorBasis k q 0) = ((q ^ μ 1 : kˣ) : k) • vectorBasis k q 0 :=
  (vectorRep k q).K_apply μ (vectorBasis_zero_mem k q)

/-- The element `K_μ` on the second basis vector. -/
theorem K_vectorBasis_one (μ : ℤ →+ ℤ) :
    (vectorRep k q).K μ (vectorBasis k q 1) = ((q ^ μ (-1) : kˣ) : k) • vectorBasis k q 1 :=
  (vectorRep k q).K_apply μ (vectorBasis_one_mem k q)

/-- The tensor `c₀₀ b₀ ⊗ b₀ + c₀₁ b₀ ⊗ b₁ + c₁₀ b₁ ⊗ b₀ + c₁₁ b₁ ⊗ b₁`. -/
def vectorTensor (c : Fin 2 × Fin 2 → k) : (vectorRep k q).V ⊗[k] (vectorRep k q).V :=
  ∑ p, c p • (vectorBasis k q).tensorProduct (vectorBasis k q) p

/-- The exponents of `K` on the basis vectors. -/
theorem coweight_apply (i : Unit) (z : ℤ) :
    ((CartanDatum.rankOne 1 Nat.one_pos).d i • AddMonoidHom.id ℤ) z = z :=
  one_smul ℕ z

/-- The operator `E` on the tensor square. -/
theorem tensorE_vectorTensor (i : Unit) (c : Fin 2 × Fin 2 → k) :
    tensorE (vectorRep k q) (vectorRep k q) i (vectorTensor k q c) =
      vectorTensor k q fun p => ![![c (0, 1) + q * c (1, 0), ((q⁻¹ : kˣ) : k) * c (1, 1)],
        ![c (1, 1), 0]] p.1 p.2 := by
  simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two, map_add, map_smul, tensorE,
    Module.Basis.tensorProduct_apply, LinearMap.add_apply, map_tmul, E_vectorBasis_zero,
    E_vectorBasis_one, K_vectorBasis_zero, K_vectorBasis_one, Module.End.one_apply, coweight_apply,
    zpow_one, zpow_neg_one, zero_tmul, tmul_zero, tmul_smul, Matrix.cons_val]
  module

/-- The operator `F` on the tensor square. -/
theorem tensorF_vectorTensor (i : Unit) (c : Fin 2 × Fin 2 → k) :
    tensorF (vectorRep k q) (vectorRep k q) i (vectorTensor k q c) =
      vectorTensor k q fun p => ![![0, ((q⁻¹ : kˣ) : k) * c (0, 0)],
        ![c (0, 0), c (0, 1) + q * c (1, 0)]] p.1 p.2 := by
  simp only [vectorTensor, Fintype.sum_prod_type, Fin.sum_univ_two, map_add, map_smul, tensorF,
    Module.Basis.tensorProduct_apply, LinearMap.add_apply, map_tmul, F_vectorBasis_zero,
    F_vectorBasis_one, K_vectorBasis_zero, K_vectorBasis_one, Module.End.one_apply,
    AddMonoidHom.neg_apply, coweight_apply, neg_neg, zpow_one, zpow_neg_one, zero_tmul, tmul_zero,
    ← smul_tmul', Matrix.cons_val]
  module

end Published3.QuantumGroup.WeightRep

end
