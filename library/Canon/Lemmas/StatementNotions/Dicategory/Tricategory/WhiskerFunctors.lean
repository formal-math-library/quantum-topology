/-
Composition with a 1-morphism of a dicategory object as a pseudofunctor.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Whiskers
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Composition with a 1-morphism

Composition with a 1-morphism of a dicategory object, on the right or on the left, is a
pseudofunctor of bicategories of morphisms.

## Main definitions

* `StatementNotions.HomBicategory.rightWhisker`, `StatementNotions.HomBicategory.leftWhisker`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c d : ZeroCell C}

variable (a) in
/-- Composition with a 1-morphism on the right. -/
def rightWhisker (F : HomBicategory C b c) : HomBicategory C a b ⥤ᵖ HomBicategory C a c where
  obj D := hcomp D F
  map h := whiskerR h F
  map₂ f := whiskerRMap f F
  map₂_id h := whiskerRMap_id h F
  map₂_comp f g := whiskerRMap_comp f g F
  mapId D := expandR D F
  mapComp h k := dewhiskerR h k F
  map₂_whisker_left h _ _ g := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact whiskerRMap_whiskerLeft h g F
  map₂_whisker_right f k := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact whiskerRMap_whiskerRight f k F
  map₂_associator h k l := by
    refine ((Iso.eq_comp_inv _).2 ((Iso.eq_comp_inv (whiskerLeftIso _ _)).2
      ((Category.assoc _ _ _).trans (dewhiskerR_assoc h k l F)))).trans ?_
    simp only [Category.assoc]
    rfl
  map₂_left_unitor h := (dewhiskerR_leftUnitor h F).symm
  map₂_right_unitor h := (dewhiskerR_rightUnitor h F).symm

variable (c) in
/-- Composition with a 1-morphism on the left. -/
def leftWhisker (D : HomBicategory C a b) : HomBicategory C b c ⥤ᵖ HomBicategory C a c where
  obj F := hcomp D F
  map k := whiskerL D k
  map₂ g := whiskerLMap D g
  map₂_id k := whiskerLMap_id D k
  map₂_comp f g := whiskerLMap_comp D f g
  mapId F := expandL D F
  mapComp h k := dewhiskerL D h k
  map₂_whisker_left h _ _ g := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact whiskerLMap_whiskerLeft D h g
  map₂_whisker_right f k := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact whiskerLMap_whiskerRight D f k
  map₂_associator h k l := by
    refine ((Iso.eq_comp_inv _).2 ((Iso.eq_comp_inv (whiskerLeftIso _ _)).2
      ((Category.assoc _ _ _).trans (dewhiskerL_assoc D h k l)))).trans ?_
    simp only [Category.assoc]
    rfl
  map₂_left_unitor k := (dewhiskerL_leftUnitor D k).symm
  map₂_right_unitor k := (dewhiskerL_rightUnitor D k).symm

end StatementNotions.HomBicategory
