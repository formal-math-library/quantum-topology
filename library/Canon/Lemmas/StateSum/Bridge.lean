/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Functional
import Canon.Lemmas.StateSum.SimplicialInvariant
import Canon.Lemmas.StateSum.Gauge

/-!
# The simplicial invariant of the category model as a state sum of scalar weights

The simplicial invariant of the state sum model of a linear monoidal category with a trace is
defined through bases of the state spaces and the inverse of the trace pairing.  On an oriented
singular manifold it is the sum over states of the product of the scalar weights of the label
model `StateSum.categoryLabelModel`, for any dual pairs of families of morphisms.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex
open scoped TensorProduct

universe u v w u₁ v₁

namespace StateSum

section Pairing

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C]
  [Preadditive C] [Linear k C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

variable {X Y Z W : C} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  (b₁ : Module.Basis ι₁ k (X ⟶ Y)) (b₂ : Module.Basis ι₂ k (Z ⟶ W))
  (b₁' : ι₁ → (Y ⟶ X)) (b₂' : ι₂ → (W ⟶ Z))

omit [Fintype ι₁] [Fintype ι₂] in
/-- The coordinates of a tensor in a product basis are the values of its image under the product
of the trace pairings on the dual families. -/
theorem repr_tensorProduct_eq_tracePairing₂
    (h₁ : ∀ x j, tracePairing tr X Y x (b₁' j) = b₁.repr x j)
    (h₂ : ∀ x j, tracePairing tr Z W x (b₂' j) = b₂.repr x j)
    (z : (X ⟶ Y) ⊗[k] (Z ⟶ W)) (i : ι₁) (j : ι₂) :
    (b₁.tensorProduct b₂).repr z (i, j) = tracePairing₂ tr X Y Z W z (b₁' i ⊗ₜ[k] b₂' j) := by
  induction z with
  | zero => simp
  | tmul x y =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply]
    simp only [tracePairing₂, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      TensorProduct.dualDistrib_apply, h₁, h₂, smul_eq_mul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, LinearMap.add_apply, hx, hy]

/-- The product of two trace pairings that admit dual families of bases is bijective. -/
theorem tracePairing₂_bijective (hd₁ : IsDualPair (tracePairing tr X Y) b₁ b₁')
    (hd₂ : IsDualPair (tracePairing tr Z W) b₂ b₂')
    (h₁ : ∀ x j, tracePairing tr X Y x (b₁' j) = b₁.repr x j)
    (h₂ : ∀ x j, tracePairing tr Z W x (b₂' j) = b₂.repr x j) :
    Function.Bijective (tracePairing₂ tr X Y Z W) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    apply (b₁.tensorProduct b₂).repr.injective
    ext ⟨i, j⟩
    rw [repr_tensorProduct_eq_tracePairing₂ tr b₁ b₂ b₁' b₂' h₁ h₂, hz]
    simp
  · intro φ
    refine ⟨∑ i, ∑ j, (φ (b₁' i ⊗ₜ[k] b₂' j) : k) •
      ((b₁ i ⊗ₜ[k] b₂ j : (X ⟶ Y) ⊗[k] (Z ⟶ W))), ?_⟩
    refine TensorProduct.ext' fun y₁ y₂ => ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [← hd₁.2 y₁, ← hd₂.2 y₂]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
      map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [tracePairing₂, LinearMap.coe_comp, Function.comp_apply, TensorProduct.map_tmul,
      TensorProduct.dualDistrib_apply]
    ring

/-- The coordinates, in a product basis, of the preimage of a linear form under the product of
two trace pairings are the values of the form on the dual families. -/
theorem repr_inverseOrZero_tracePairing₂ (hd₁ : IsDualPair (tracePairing tr X Y) b₁ b₁')
    (hd₂ : IsDualPair (tracePairing tr Z W) b₂ b₂')
    (h₁ : ∀ x j, tracePairing tr X Y x (b₁' j) = b₁.repr x j)
    (h₂ : ∀ x j, tracePairing tr Z W x (b₂' j) = b₂.repr x j)
    (φ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z))) (i : ι₁) (j : ι₂) :
    (b₁.tensorProduct b₂).repr (inverseOrZero (tracePairing₂ tr X Y Z W) φ) (i, j) =
      φ (b₁' i ⊗ₜ[k] b₂' j) := by
  have hbij := tracePairing₂_bijective tr b₁ b₂ b₁' b₂' hd₁ hd₂ h₁ h₂
  rw [repr_tensorProduct_eq_tracePairing₂ tr b₁ b₂ b₁' b₂' h₁ h₂]
  unfold inverseOrZero
  rw [dif_pos hbij]
  exact congrArg (fun ψ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z)) => ψ (b₁' i ⊗ₜ[k] b₂' j))
    ((LinearEquiv.ofBijective _ hbij).apply_symm_apply φ)

end Pairing

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {J : Type v} {I₀ : Type w} [Fintype I₀] (S : J → C)
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
theorem posForm_tmul (a b c d e f : C) (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e)
    (γ : e ⊗ a ⟶ f) :
    posForm tr a b c d e f (β ⊗ₜ[k] δ) (α ⊗ₜ[k] γ) = posWeight tr a b c d e f β δ α γ := by
  simp [posForm, posWeight]

omit [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
theorem negForm_tmul (a b c d e f : C) (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) (β : d ⊗ b ⟶ f)
    (δ : c ⊗ a ⟶ b) :
    negForm tr a b c d e f (α ⊗ₜ[k] γ) (β ⊗ₜ[k] δ) = negWeight tr a b c d e f α γ β δ := by
  simp [negForm, negWeight]

/-- **The simplicial invariant of the category model as a sum of scalar weights.**  On an
oriented singular manifold with ordered simplices, the simplicial invariant of the state sum model
of a linear monoidal category with a trace is the sum over the states of the product of the
scalar weights of the label model built from any dual pairs of families of morphisms. -/
theorem simplicialInvariant_familyModel (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → J) :
    simplicialInvariant (familyModel tr S) K P ℓ =
      ∑ᶠ s : K.OrdTriangle → I₀, ∏ᶠ σ : K.OrdTetrahedron,
        tetScalar (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
          P ℓ s σ := by
  classical
  choose D hD hD' using fun a b c : J =>
    (hB a b c).exists_dual_of_basis (Module.finBasis k (S b ⟶ S a ⊗ S c))
  rw [← (categoryLabelModel tr S B B' hB).finsum_finprod_tetWeight_eq hK hP ℓ
    (fun t => Module.finBasis k (S (ℓ t.edge1) ⟶ S (ℓ t.edge0) ⊗ S (ℓ t.edge2)))
    (fun t => D (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) (fun t => hD _ _ _)]
  rw [simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  unfold Model.contraction
  refine finsum_congr fun s => finprod_congr fun σ => ?_
  unfold Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ P
  · refine ((if_pos h).trans ?_).trans (LabelModel.tetWeight_of_mem _ ℓ h _ _).symm
    exact (repr_inverseOrZero_tracePairing₂ tr _ _ _ _ (hD _ _ _) (hD _ _ _) (hD' _ _ _)
      (hD' _ _ _) _ _ _).trans (posForm_tmul tr _ _ _ _ _ _ _ _ _ _)
  · refine ((if_neg h).trans ?_).trans (LabelModel.tetWeight_of_not_mem _ ℓ h _ _).symm
    exact (repr_inverseOrZero_tracePairing₂ tr _ _ _ _ (hD _ _ _) (hD _ _ _) (hD' _ _ _)
      (hD' _ _ _) _ _ _).trans (negForm_tmul tr _ _ _ _ _ _ _ _ _ _)

section Spherical

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- When the scalars are the endomorphisms of the unit object, the trace form is the scalar
trace of the pivotal category. -/
theorem scalarTraceForm_apply (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (f : X ⟶ X) : scalarTraceForm k X f = PivotalCategoryB.scalarTrace k f := by
  unfold scalarTraceForm
  rw [dif_pos hunit]
  rfl

/-- When the scalars are the endomorphisms of the unit object, the dimension of an object is the
trace form of its identity. -/
theorem scalarTraceForm_id (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    scalarTraceForm k X (𝟙 X) = PivotalCategoryB.scalarDim k X :=
  scalarTraceForm_apply k hunit (𝟙 X)

/-- In an additive spherical category the left trace of an endomorphism is its trace times the
identity of the unit object. -/
theorem sphericalTrace_smul_id [IsAdditiveSpherical k C] {X : C} (f : X ⟶ X) :
    sphericalTrace k X f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).apply_symm_apply
      (PivotalCategoryB.leftTrace f)

/-- The trace of an additive spherical category is the scalar trace of its pivotal structure. -/
theorem sphericalTrace_apply [IsAdditiveSpherical k C] {X : C} (f : X ⟶ X) :
    sphericalTrace k X f = PivotalCategoryB.scalarTrace k f :=
  (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1
    ((sphericalTrace_smul_id k f).trans (TensorCat.endScalar_smul_id_eq
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))
        (PivotalCategoryB.leftTrace f)).symm)

/-- The trace of an additive spherical category is the trace form of its pivotal structure. -/
theorem sphericalTrace_eq_scalarTraceForm [IsAdditiveSpherical k C] :
    (sphericalTrace k : ∀ X : C, (X ⟶ X) →ₗ[k] k) = scalarTraceForm k := by
  funext X
  ext f
  rw [sphericalTrace_apply, scalarTraceForm_apply k IsAdditiveSpherical.algebraMap_bijective]

/-- In an additive spherical category the trace of the identity of an object is its
dimension. -/
theorem sphericalTrace_id [IsAdditiveSpherical k C] (X : C) :
    sphericalTrace k X (𝟙 X) = PivotalCategoryB.scalarDim k X :=
  sphericalTrace_apply k (𝟙 X)

end Spherical

end StateSum
