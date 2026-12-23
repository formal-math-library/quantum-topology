import Canon.CategoryTheory.Monoidal.Graphical.Pivotal.Widening.BridgePivotalComparison
import Canon.Lemmas.CategoryTheory.PivotalFunctor
import Canon.TensorCat.PivotalFunctor

/-!
# Pivotal functors: the two definitions agree

In a category with left and right duals a pivotal structure on the right duals is the same as one
on the left duals, `MonoidalCategory.PivotalStructure.equivPivotalCategory`. Pivotal functors are
defined over right duals by `TensorCat.IsPivotalFunctor`, through the evaluations, and over left
duals by `CategoryTheory.Functor.IsPivotal`, through the isomorphisms to the double duals.

## Main results

* `SharedLemmasB.PivotalFunctors.isPivotalFunctor_iff`: for corresponding pivotal structures the same
  functors are pivotal.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory PivotalComparison PivotalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SharedLemmasB.PivotalFunctors

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [LeftRigidCategory D] (F : C ⥤ D)
  [F.Monoidal]

section RightDuals

variable [RightRigidCategory C] [PivotalCategoryB C] [RightRigidCategory D] [PivotalCategoryB D]

variable (C) in
omit [LeftRigidCategory C] in
/-- The pivotal structure of a pivotal category with right duals. -/
def structureOf : PivotalStructure C where
  iso := PivotalCategoryB.pivotalIso
  naturality := PivotalCategoryB.pivotalIso_naturality
  tensor := PivotalCategoryB.pivotalIso_tensor

/-- **The two notions of a pivotal functor agree** for the pivotal structures on the left duals that
correspond to those on the right duals. -/
theorem isPivotalFunctor_iff :
    TensorCat.IsPivotalFunctor F ↔
      letI := (structureOf C).toPivotalCategory
      letI := (structureOf D).toPivotalCategory
      F.IsPivotal := by
  let φ := structureOf C
  let ψ := structureOf D
  let _ := φ.toPivotalCategory
  let _ := ψ.toPivotalCategory
  rw [F.isPivotal_iff_evaluation]
  refine forall_congr' fun A => ?_
  have hC : (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
      (φ.leftRightDualIso A).hom ▷ A ≫ ε_ A (Aᘁ : C) := φ.whisker_pivotLeft_ev A
  have hD : (ᘁ(F.obj A) : D) ◁ (pivot (F.obj A)).hom ≫ ε_ (ᘁ(ᘁ(F.obj A)) : D) (ᘁ(F.obj A) : D) =
      (ψ.leftRightDualIso (F.obj A)).hom ▷ F.obj A ≫ ε_ (F.obj A) ((F.obj A)ᘁ : D) :=
    ψ.whisker_pivotLeft_ev (F.obj A)
  have hC' : A ◁ (φ.leftRightDualIso A).hom ≫ (PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : C) ≫
      ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) = ε_ (ᘁA : C) A := φ.whisker_leftRightDualIso_ev A
  have hD' : F.obj A ◁ (ψ.leftRightDualIso (F.obj A)).hom ≫
      (PivotalCategoryB.pivotalIso (F.obj A)).hom ▷ ((F.obj A)ᘁ : D) ≫
        ε_ ((F.obj A)ᘁ : D) (((F.obj A)ᘁ : D)ᘁ : D) = ε_ (ᘁ(F.obj A) : D) (F.obj A) :=
    ψ.whisker_leftRightDualIso_ev (F.obj A)
  rw [hC, hD]
  constructor
  · rintro ⟨χ, h₁, h₂⟩
    have e : (F.mapLeftDualIso A).hom =
        F.map (φ.leftRightDualIso A).hom ≫ χ ≫ (ψ.leftRightDualIso (F.obj A)).inv := by
      apply eq_of_whisker_comp_ev (Y := F.obj A)
      rw [F.whiskerLeft_mapLeftDualIso, ← hD', ← hC', MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc _ (ψ.leftRightDualIso (F.obj A)).inv,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, h₂,
        Functor.LaxMonoidal.μ_natural_right_assoc, Functor.map_comp, Category.assoc]
    rw [e, ← comp_whiskerRight_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, comp_whiskerRight_assoc, h₁, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.map_comp, Category.assoc]
  · intro h
    refine ⟨F.map (φ.leftRightDualIso A).inv ≫ (F.mapLeftDualIso A).hom ≫
      (ψ.leftRightDualIso (F.obj A)).hom, ?_, ?_⟩
    · rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, h,
        Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp_assoc,
        ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, hD', F.whiskerLeft_mapLeftDualIso,
        Functor.LaxMonoidal.μ_natural_right_assoc, ← hC', ← Functor.map_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]

end RightDuals

end SharedLemmasB.PivotalFunctors
