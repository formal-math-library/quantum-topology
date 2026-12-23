/-
The pivotal structure that a pivotal category gives its diagonal components.
-/
import Canon.Lemmas.TensorCat.ComponentPivotalModels
import Canon.TensorCat.ComponentPivotal

/-!
# Restricted pivotal structures on components

A diagonal component of a pivotal category, with the duals of the category, has exactly one
restricted pivotal structure: that of the pivotal isomorphisms of the category.

## Main results

* `TensorCat.isRestrictedPivotal_iff`: the pivotal isomorphisms are those of the category.
* `TensorCat.existsUnique_isRestrictedPivotal`: there is exactly one such structure.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory PivotalCategoryB ComponentPivotalModels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {U : C} (R : Retract U (𝟙_ C))

attribute [local instance] componentRightRigid

/-- With the duals of the category, a pivotal structure on a component is restricted exactly if its
pivotal isomorphisms are those of the category. -/
theorem isRestrictedPivotal_iff [PivotalCategoryB (Component R)] :
    IsRestrictedPivotal R ↔
      ∀ X : Component R, (pivotalIso X).hom.hom = (pivotalIso X.obj).hom := by
  have he (X : Component R) :
      (ε_ X (Xᘁ : Component R)).hom ≫ R.i = ε_ X.obj (X.objᘁ : C) :=
    (Category.assoc _ _ _).trans (evaluation_comp_r_i R X)
  refine forall_congr' fun X => ?_
  have hg (g : X ⟶ ((Xᘁ : Component R)ᘁ : Component R)) :
      (g ▷ (Xᘁ : Component R) ≫ ε_ (Xᘁ : Component R) _).hom ≫ R.i =
        g.hom ▷ (X.objᘁ : C) ≫ ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) :=
    (Category.assoc _ _ _).trans (congrArg (g.hom ▷ (X.objᘁ : C) ≫ ·) (he _))
  rw [he, hg]
  have h1 : 𝟙 (X.objᘁ : C) ▷ X.obj ≫ ε_ X.obj (X.objᘁ : C) = ε_ X.obj (X.objᘁ : C) := by
    rw [id_whiskerRight, Category.id_comp]
  have h2 (g : X.obj ⊗ (X.objᘁ : C) ⟶ 𝟙_ C) : X.obj ◁ 𝟙 (X.objᘁ : C) ≫ g = g := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine ⟨fun ⟨φ, hφ, hφ'⟩ => ?_, fun h => ⟨Iso.refl _, h1, (h2 _).trans (by rw [h])⟩⟩
  have h3 : φ.hom = 𝟙 (X.objᘁ : C) := eq_of_whiskerRight_evaluation (hφ.trans h1.symm)
  rw [h3] at hφ'
  exact eq_of_whiskerRight_evaluation (B := (X.objᘁ : C)) (B' := ((X.objᘁ : C)ᘁ : C))
    (hφ'.symm.trans (h2 _))

/-- **A component of a pivotal category has exactly one restricted pivotal structure** on the duals
of the category. -/
theorem existsUnique_isRestrictedPivotal :
    ∃! _p : PivotalCategoryB (Component R), IsRestrictedPivotal R := by
  refine ⟨componentPivotal R, ?_, fun p hp => ?_⟩
  · let _ := componentPivotal R
    exact (isRestrictedPivotal_iff R).2 fun X => rfl
  · have h := (isRestrictedPivotal_iff R).1 hp
    have hi : p.pivotalIso = (componentPivotal R).pivotalIso :=
      funext fun X => Iso.ext (ObjectProperty.hom_ext _ (h X))
    cases p
    cases hi
    rfl

end TensorCat
