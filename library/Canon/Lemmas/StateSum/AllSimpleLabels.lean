/-
The weighted sum over the labellings by all simple objects.
-/
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.StateSum.SphericalHypotheses

/-!
# Labellings by isomorphic objects

The state sum of a spherical category labels the edges by the members of a set of simple
objects with one member in each isomorphism class.  This file records what happens with other
labels.

* `StateSum.labelSum_familyModel_eq_of_iso`: in a non-degenerate category, on an oriented
  singular manifold, the weighted sum over the labellings by the members of a finite family of
  objects does not change when the members are replaced by isomorphic objects.
* `StateSum.labelSum_familyModel_const_of_iso_unit`: for the family that consists of one object
  isomorphic to the unit object the weighted sum is `1`.
* `StateSum.finsum_simplicialInvariant_categoryModel_eq_zero`: if infinitely many simple objects
  are isomorphic to the unit object, the weighted sum over the labellings by all simple objects,
  on an oriented singular manifold with an edge, has infinitely many terms equal to `1`; as a
  finite sum it is zero.  So the labels of the state sum have to be chosen one in each
  isomorphism class: the sum over all simple objects is not the state sum.

No declaration of this file is a notion of a source.
-/

open CategoryTheory MonoidalCategory TensorNetwork PreAbstractSimplicialComplex

universe u v v' u₁ v₁

namespace StateSum

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

section Family

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
  [∀ X Y : C, Module.Finite k (X ⟶ Y)]

include hunit

/-- In a non-degenerate category the weighted sum over the labellings by the members of a finite
family of objects, on an oriented singular manifold, depends on the family only up to
isomorphism of its members. -/
theorem labelSum_familyModel_eq_of_iso (hC : IsNonDegenerate C) {J : Type v} {J' : Type v'}
    [Finite J] (S : J → C) (S' : J' → C) (e : J ≃ J') (φ : ∀ j, S j ≅ S' (e j))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    labelSum (familyModel (scalarTraceForm k) S') (fun j => PivotalCategoryB.scalarDim k (S' j))
        K P =
      labelSum (familyModel (scalarTraceForm k) S) (fun j => PivotalCategoryB.scalarDim k (S j))
        K P := by
  have : Finite J' := Finite.of_equiv J e
  obtain ⟨N, B, B', hB⟩ := exists_isDualPair_scalarTraceForm k hunit hC S
  obtain ⟨N', B₁, B₁', hB₁⟩ := exists_isDualPair_scalarTraceForm k hunit hC S'
  have h := LabelModel.combSum_eq_of_equivalence _ _
    (categoryLabelModel_equivalence (fun X Y f g => scalarTraceForm_comp_comm k f g) S S' e φ
      B B' hB B₁ B₁' hB₁) hK hP
  rw [labelSum_familyModel (scalarTraceForm k) S' B₁ B₁' hB₁ hK hP,
    labelSum_familyModel (scalarTraceForm k) S B B' hB hK hP]
  have e1 : (fun j => PivotalCategoryB.scalarDim k (S' j)) =
      (categoryLabelModel (scalarTraceForm k) S' B₁ B₁' hB₁).d :=
    funext fun j => (scalarTraceForm_id k hunit _).symm
  have e2 : (fun j => PivotalCategoryB.scalarDim k (S j)) =
      (categoryLabelModel (scalarTraceForm k) S B B' hB).d :=
    funext fun j => (scalarTraceForm_id k hunit _).symm
  rw [e1, e2]
  exact h

/-- In a non-degenerate category, on an oriented singular manifold, the weighted sum over the
labellings for the family that consists of one object isomorphic to the unit object is `1`,
as it is for the unit object itself. -/
theorem labelSum_familyModel_const_of_iso_unit (hC : IsNonDegenerate C) (X : C) (φ : X ≅ 𝟙_ C)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    labelSum (familyModel (scalarTraceForm k) (fun _ : Unit => X))
      (fun _ => PivotalCategoryB.scalarDim k X) K P = 1 := by
  rw [← labelSum_familyModel_eq_of_iso k hunit hC (fun _ : Unit => X) (fun _ : Unit => 𝟙_ C)
    (Equiv.refl Unit) (fun _ => φ) hK hP, PivotalCategoryB.scalarDim_unit k hunit]
  exact labelSum_unit_family k hunit hK hP

end Family

section AllSimple

variable [IsAdditiveSpherical k C]

/-- **The sum over all simple objects is not the state sum.**  Let infinitely many simple
objects of a non-degenerate additive spherical category be isomorphic to the unit object, as in
the category of finite-dimensional vector spaces.  On an oriented singular manifold with an
edge, the sum over the labellings by all simple objects of the simplicial invariants of the
state sum model, weighted by the dimensions of the labels of the edges, has infinitely many
terms equal to `1`, those of the constant labellings by these objects; as a finite sum it is
zero. -/
theorem finsum_simplicialInvariant_categoryModel_eq_zero (hC : IsNonDegenerate C)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (e₀ : K.OrdEdge)
    (X : ℕ → {X : C // IsSimpleObject k X}) (hX : Function.Injective X)
    (φ : ∀ n, ((X n : C) ≅ 𝟙_ C)) :
    ∑ᶠ ℓ : K.OrdEdge → {X : C // IsSimpleObject k X},
      simplicialInvariant (categoryModel k C) K P ℓ *
        ∏ᶠ e : K.OrdEdge, sphericalTrace k ((ℓ e : {X : C // IsSimpleObject k X}) : C) (𝟙 _) =
      0 := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  refine finsum_of_infinite_support (Set.infinite_of_injective_forall_mem
    (f := fun (n : ℕ) (_ : K.OrdEdge) => X n) (fun m n h => hX (congrFun h e₀)) fun n => ?_)
  have h1 := labelSum_familyModel_const_of_iso_unit k hunit hC (X n : C) (φ n) hK hP
  unfold labelSum at h1
  rw [finsum_unique, ← sphericalTrace_eq_scalarTraceForm] at h1
  rw [Function.mem_support]
  have h2 : simplicialInvariant (categoryModel k C) K P (fun _ => X n) *
      ∏ᶠ _ : K.OrdEdge, sphericalTrace k (X n : C) (𝟙 _) = 1 := by
    rw [← h1]
    congr 1
    exact finprod_congr fun e => sphericalTrace_id k _
  rw [h2]
  exact one_ne_zero

end AllSimple

end StateSum
