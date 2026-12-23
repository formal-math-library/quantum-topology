/-
Braided functors carry the Drinfeld morphism to the Drinfeld morphism.
-/
import Canon.Lemmas.TensorCat.PivotalFunctorDim
import Canon.TensorCat.TwistPivotal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided functors and the Drinfeld morphism

A braided functor carries the Drinfeld morphism of `X` to the one of its image, up to the
canonical comparison of double duals; so it is pivotal for the pivotal structures `u ∘ θ` of two
twists that it intertwines.

## Main results

* `TensorCat.map_drinfeldMorphism`.
* `TensorCat.isPivotalFunctor_twistPivotal`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided]

/-- A braided functor carries the Drinfeld morphism to the Drinfeld morphism. -/
theorem map_drinfeldMorphism (X : C) :
    F.map (drinfeldMorphism X) ≫ (mapDoubleDualIso F X).hom = drinfeldMorphism (F.obj X) := by
  let p := Functor.Monoidal.mapExactPairing F X (Xᘁ : C)
  let p' := Functor.Monoidal.mapExactPairing F (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  let e := mapRightDualIso F X
  let e' := mapRightDualIso F (Xᘁ : C)
  have hd : (mapDoubleDualIso F X).hom = e'.hom ≫ e.invᘁ := rfl
  obtain ⟨-, hε⟩ := rightDualIso_spec p (inferInstance : ExactPairing (F.obj X) ((F.obj X)ᘁ : D))
  obtain ⟨hη, -⟩ := rightDualIso_spec p'
    (inferInstance : ExactPairing (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D))
  have hexch : η_ (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D) ≫ e.hom ▷ ((F.obj (Xᘁ : C))ᘁ : D) =
      η_ ((F.obj X)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D) ≫ ((F.obj X)ᘁ : D) ◁ e.homᘁ :=
    (coevaluation_comp_rightAdjointMate e.hom).symm
  have hee : e.homᘁ ≫ e.invᘁ = 𝟙 (((F.obj X)ᘁ : D)ᘁ : D) := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  simp only [drinfeldMorphism, Functor.map_comp, Category.assoc,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, Functor.map_braiding, Functor.Monoidal.μ_δ_assoc,
    comp_whiskerRight, hd]
  rw [← comp_whiskerRight_assoc (μ F X (Xᘁ : C)), Functor.Monoidal.μ_δ,
    MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← comp_whiskerRight_assoc (F.map (ε_ X (Xᘁ : C))), ← comp_whiskerRight_assoc (μ F (Xᘁ : C) X),
    show μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F =
      e.hom ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D) from hε.symm,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc (ε F),
    show ε F ≫ F.map (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ δ F (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      @ExactPairing.coevaluation _ _ _ _ _ p' from rfl]
  rw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [hη]
  rw [comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (β_ _ _).hom,
    ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hexch,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc, hee,
    Category.comp_id]

/-- A braided functor that carries one twist to another is pivotal for their pivotal structures
`u ∘ θ`. -/
theorem isPivotalFunctor_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {θ' : 𝟭 D ≅ 𝟭 D}
    (hθ' : IsTwist θ') (h : ∀ X, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) :
    letI : PivotalCategoryB C := twistPivotal θ hθ
    letI : PivotalCategoryB D := twistPivotal θ' hθ'
    IsPivotalFunctor F := by
  let : PivotalCategoryB C := twistPivotal θ hθ
  let : PivotalCategoryB D := twistPivotal θ' hθ'
  refine isPivotalFunctor_iff.2 fun X => ?_
  change F.map (θ.hom.app X ≫ drinfeldMorphism X) ≫ _ =
    θ'.hom.app (F.obj X) ≫ drinfeldMorphism (F.obj X)
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg (F.map (θ.hom.app X) ≫ ·) (map_drinfeldMorphism F X)).trans
    (congrArg (· ≫ drinfeldMorphism (F.obj X)) (h X))

end TensorCat
