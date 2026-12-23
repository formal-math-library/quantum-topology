/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Invariant
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The state sum invariant as a state sum of scalar weights

The proofs about the state sum invariant work with an arbitrary family `S` of objects as labels:
`StateSum.familyInvariant k S K P` is the Barrett–Westbury state sum of a linear pivotal category
computed with the family `S`.  On an oriented singular manifold with ordered simplices it is the
power of the inverse dimension times the state sum `StateSum.LabelModel.combSum` of the label
model of the category, built from the trace form and any dual pairs of families of morphisms
(`StateSum.familyInvariant_eq_combSum`), and the state sum invariant `StateSum.invariant k J K P`
of an additive spherical category is its value on the family of the members of the set `J` of
simple objects, when `J` has exactly one member in every isomorphism class of simple objects
(`StateSum.invariant_eq_familyInvariant`).
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex

universe u v w u₁ v₁

namespace StateSum

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The dimension of a category computed from two families that are in bijection, with
corresponding members isomorphic, is the same. -/
theorem categoryDim_eq_of_equiv {J J' : Type*} {S : J → C} {S' : J' → C} (e : J ≃ J')
    (he : ∀ j, Nonempty (S j ≅ S' (e j))) :
    PivotalCategoryB.categoryDim k S' = PivotalCategoryB.categoryDim k S := by
  unfold PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun j => by rw [PivotalCategoryB.scalarDim_eq_of_iso k (he j).some]

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)]

/-- The state sum `K⁻ᵛ ∑_ℓ Z(M, ℓ) ∏_e dim ℓ(e)` of a complex `M` with ordered simplices
and the set `P` of positively ordered tetrahedra, for a linear pivotal category and a family `S`
of objects: `ℓ` runs through the labellings of the edges by members of the family, `Z(M, ℓ)` is
the simplicial invariant of the state sum model built from the trace form and the family, `K` is
the dimension of the category computed from `S`, and `v` is the number of vertices of `M`. -/
noncomputable def familyInvariant {J : Type v} (S : J → C) {V : Type*} [LT V] [DecidableEq V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : k :=
  (PivotalCategoryB.categoryDim k S)⁻¹ ^ M.vertices.ncard *
    ∑ᶠ ℓ : M.OrdEdge → J,
      simplicialInvariant (familyModel (scalarTraceForm k) S) M P ℓ *
        ∏ᶠ e : M.OrdEdge, PivotalCategoryB.scalarDim k (S (ℓ e))

variable {J : Type v} {I₀ : Type w} [Fintype I₀]
  (S : J → C) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J,
    IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)}

/-- **The state sum of a family of objects is a state sum of scalar weights.** -/
theorem familyInvariant_eq_combSum (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    familyInvariant k S K P = (PivotalCategoryB.categoryDim k S)⁻¹ ^ K.vertices.ncard *
      (categoryLabelModel (scalarTraceForm k) S B B' hB).combSum K P := by
  unfold familyInvariant LabelModel.combSum combSum
  congr 1
  refine finsum_congr fun ℓ => ?_
  rw [simplicialInvariant_familyModel (scalarTraceForm k) S B B' hB hK hP ℓ]
  congr 1
  refine finprod_congr fun e => ?_
  exact (scalarTraceForm_id k hunit _).symm

omit [Fintype I₀] [K.IsOrdered] in
/-- On an oriented singular manifold the state sum invariant of an additive spherical category
and a set of simple objects, one from each isomorphism class, is the inverse of the dimension of
the category, to the power the number of vertices, times the sum over the labellings by members
of the set of the simplicial invariants of the model of the family of these members, weighted by
the dimensions of the labels of the edges. -/
theorem invariant_eq_inv_pow_mul_finsum [IsAdditiveSpherical k C]
    (A : Set {X : C // IsSimpleObject k X})
    (hA : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ A ∧ Nonempty (X ≅ (a : C)))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k A K P = (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ K.vertices.ncard *
      ∑ᶠ ℓ : K.OrdEdge → A,
        simplicialInvariant (familyModel (scalarTraceForm k)
            fun a : A => ((a : {X : C // IsSimpleObject k X}) : C)) K P ℓ *
          ∏ᶠ e : K.OrdEdge,
            PivotalCategoryB.scalarDim k ((ℓ e : {X : C // IsSimpleObject k X}) : C) := by
  unfold invariant
  rw [if_pos ⟨hK, hP, hA⟩, ← sphericalTrace_eq_scalarTraceForm]
  congr 1
  refine finsum_congr fun ℓ => ?_
  congr 1
  exact finprod_congr fun e => sphericalTrace_id k _

/-- **The state sum invariant is a state sum of scalar weights**, on an oriented singular
manifold, for a set of simple objects, one from each isomorphism class, and any dual pairs of
families of morphisms between them. -/
theorem invariant_eq_combSum [IsAdditiveSpherical k C] (A : Set {X : C // IsSimpleObject k X})
    (hA : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ A ∧ Nonempty (X ≅ (a : C)))
    (B : ∀ a b c : A, I₀ → ((b.1.1 : C) ⟶ (a.1.1 : C) ⊗ (c.1.1 : C)))
    (B' : ∀ a b c : A, I₀ → ((a.1.1 : C) ⊗ (c.1.1 : C) ⟶ (b.1.1 : C)))
    (hB : ∀ a b c : A,
      IsDualPair (tracePairing (scalarTraceForm k) (b.1.1 : C) ((a.1.1 : C) ⊗ (c.1.1 : C)))
        (B a b c) (B' a b c))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k A K P = (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ K.vertices.ncard *
      (categoryLabelModel (scalarTraceForm k) (fun a : A => (a.1.1 : C)) B B' hB).combSum
        K P := by
  rw [invariant_eq_inv_pow_mul_finsum k A hA hK hP]
  unfold LabelModel.combSum combSum
  congr 1
  refine finsum_congr fun ℓ => ?_
  rw [simplicialInvariant_familyModel (scalarTraceForm k) (fun a : A => (a.1.1 : C)) B B' hB
    hK hP ℓ]
  congr 1
  refine finprod_congr fun e => ?_
  exact (scalarTraceForm_id k IsAdditiveSpherical.algebraMap_bijective _).symm

omit [Fintype I₀] [K.IsOrdered] in
/-- **The state sum invariant of an additive spherical category is the state sum of the family
of its chosen simple objects**, on an oriented singular manifold, when exactly one simple object
is chosen in every isomorphism class. -/
theorem invariant_eq_familyInvariant [IsAdditiveSpherical k C]
    (A : Set {X : C // IsSimpleObject k X})
    (hA : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ A ∧ Nonempty (X ≅ (a : C)))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k A K P =
      familyInvariant k (fun a : A => ((a : {X : C // IsSimpleObject k X}) : C)) K P := by
  rw [invariant_eq_inv_pow_mul_finsum k A hA hK hP,
    IsAdditiveSpherical.categoryDim_eq_of_existsUnique A hA]
  rfl

end StateSum
