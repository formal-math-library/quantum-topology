import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Comparing exact pairings

An evaluation determines its coevaluation, an isomorphism of objects with right duals gives one
of the duals that commutes with both pairings, and a pairing followed by a snake is absorbed. An
isomorphism of the values of two monoidal functors at an object extends to the values at its dual.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two exact pairings with the same evaluation have the same coevaluation. -/
lemma coevaluation_eq_of_evaluation_eq {X Y : C} (p q : ExactPairing X Y)
    (h : @evaluation C _ _ X Y p = @evaluation C _ _ X Y q) :
    @coevaluation C _ _ X Y p = @coevaluation C _ _ X Y q := by
  have e : (rightDualIso p q).hom = 𝟙 Y := by
    refine @whiskerRight_comp_evaluation_injective C _ _ X Y Y q _ _ ?_
    rw [rightDualIso_hom_whiskerRight_comp_evaluation, h]
    simp
  have w : @coevaluation C _ _ X Y p ≫ X ◁ (rightDualIso p q).hom =
      @coevaluation C _ _ X Y q := by
    have := @coevaluation_comp_rightAdjointMate C _ _ X X (@HasRightDual.mk C _ _ X Y q)
      (@HasRightDual.mk C _ _ X Y p) (𝟙 X)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [e] at w
  simpa using w

/-- A morphism made of a coevaluation and a form `c`, paired by the evaluation, gives back `c`. -/
lemma snake_whiskerRight_comp_evaluation {X Y : C} (q : ExactPairing Y X) (c : X ⊗ Y ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv ≫ c ▷ X ≫ (λ_ X).hom) ▷ Y ≫ ε_ Y X = c := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ Y X ▷ Y ⊗≫ (c ▷ (X ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y X) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y X ▷ Y ⊗≫ Y ◁ ε_ Y X) ⊗≫ c := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

section

variable {X Y : C} [HasRightDual X] [HasRightDual Y]

@[reassoc]
lemma rightDualMapIso_evaluation (i : X ≅ Y) :
    ((rightDualMapIso i.symm).hom ⊗ₘ i.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def', Category.assoc, show (rightDualMapIso i.symm).hom = i.invᘁ from rfl,
    rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, i.hom_inv_id]
  simp

@[reassoc]
lemma coevaluation_rightDualMapIso (i : X ≅ Y) :
    η_ X Xᘁ ≫ (i.hom ⊗ₘ (rightDualMapIso i.symm).hom) = η_ Y Yᘁ := by
  rw [tensorHom_def', show (rightDualMapIso i.symm).hom = i.invᘁ from rfl, ← Category.assoc,
    coevaluation_comp_rightAdjointMate,
    Category.assoc, ← comp_whiskerRight, i.inv_hom_id]
  simp

/-- The induced isomorphism of duals is the only morphism compatible with the evaluations. -/
lemma eq_rightDualMapIso_hom (i : X ≅ Y) {φ : Xᘁ ⟶ Yᘁ}
    (h : (φ ⊗ₘ i.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ) : φ = (rightDualMapIso i.symm).hom := by
  apply whiskerRight_comp_evaluation_injective (X := Y)
  have h' := h.trans (rightDualMapIso_evaluation i).symm
  simp only [tensorHom_def', Category.assoc] at h'
  exact (cancel_epi (Xᘁ ◁ i.hom)).1 h'

end

section

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {B : Type*} [Category B] [MonoidalCategory B] (F G : B ⥤ C) [F.Monoidal] [G.Monoidal]
  (X : B) [HasRightDual X] (i : F.obj X ≅ G.obj X)

/-- The value of a monoidal functor at a right dual is a right dual of the value. -/
@[implicit_reducible]
def mapHasRightDual : HasRightDual (F.obj X) :=
  @HasRightDual.mk C _ _ (F.obj X) (F.obj Xᘁ) (mapExactPairing F X Xᘁ)

/-- The isomorphism at the dual induced by one at the object. -/
def mapDualIso : F.obj Xᘁ ≅ G.obj Xᘁ :=
  @rightDualMapIso C _ _ _ _ (mapHasRightDual G X) (mapHasRightDual F X) i.symm

lemma mapDualIso_evaluation :
    ((mapDualIso F G X i).hom ⊗ₘ i.hom) ≫ μ G Xᘁ X ≫ G.map (ε_ X Xᘁ) ≫ η G =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
  @rightDualMapIso_evaluation C _ _ _ _ (mapHasRightDual F X) (mapHasRightDual G X) i

lemma coevaluation_mapDualIso :
    ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ ≫ (i.hom ⊗ₘ (mapDualIso F G X i).hom) =
      ε G ≫ G.map (η_ X Xᘁ) ≫ δ G X Xᘁ := by
  refine Eq.trans ?_
    (@coevaluation_rightDualMapIso C _ _ _ _ (mapHasRightDual F X) (mapHasRightDual G X) i)
  exact (Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _)))

/-- The induced isomorphism is the only morphism compatible with the images of the evaluation. -/
lemma eq_mapDualIso_hom {φ : F.obj Xᘁ ⟶ G.obj Xᘁ}
    (h : (φ ⊗ₘ i.hom) ≫ μ G Xᘁ X ≫ G.map (ε_ X Xᘁ) ≫ η G =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F) : φ = (mapDualIso F G X i).hom :=
  @eq_rightDualMapIso_hom C _ _ _ _ (mapHasRightDual F X) (mapHasRightDual G X) i φ h

end

end Canon
