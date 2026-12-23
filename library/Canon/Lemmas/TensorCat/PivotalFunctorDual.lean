/-
The image of a dual under a monoidal functor, and pivotal functors.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.TensorCat.PivotalFunctor

/-!
# Duals under monoidal functors

A monoidal functor `F` between rigid categories carries a dual of `X` to a dual of `F.obj X`.
As duals are unique up to a unique isomorphism, this gives isomorphisms
`F.obj Xᘁ ≅ (F.obj X)ᘁ` and, applied twice, `F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`.  The functor is pivotal
exactly when the second isomorphism carries the image of the pivotal isomorphism of `X` to the
pivotal isomorphism of `F.obj X`.

## Main results

* `CategoryTheory.mapRightDualIso`, `CategoryTheory.mapDoubleDualIso`.
* `TensorCat.isPivotalFunctor_iff`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The isomorphism from the image of the dual of `X` under a monoidal functor `F` to the dual
of `F.obj X`: both are right duals of `F.obj X`, the first through the image of the evaluation
and the coevaluation of `X`. -/
def mapRightDualIso (X : C) : F.obj (Xᘁ : C) ≅ ((F.obj X)ᘁ : D) :=
  rightDualIso (Functor.Monoidal.mapExactPairing F X (Xᘁ : C)) inferInstance

/-- The isomorphism from the image of the double dual of `X` under a monoidal functor `F` to the
double dual of `F.obj X`: the isomorphism `CategoryTheory.mapRightDualIso` of the dual of `X`,
followed by the dual of the inverse of that of `X`. -/
def mapDoubleDualIso (X : C) :
    F.obj ((Xᘁ : C)ᘁ : C) ≅ (((F.obj X)ᘁ : D)ᘁ : D) :=
  mapRightDualIso F (Xᘁ : C) ≪≫
    { hom := rightAdjointMate (mapRightDualIso F X).inv
      inv := rightAdjointMate (mapRightDualIso F X).hom
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id] }

omit [RightRigidCategory C] [RightRigidCategory D] in
/-- The comparison of two duals of one object carries the coevaluation of one to that of the
other, and the evaluation back. -/
theorem rightDualIso_spec {X Y Z : D} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    @ExactPairing.coevaluation _ _ _ X Y p ≫ X ◁ (rightDualIso p q).hom =
        @ExactPairing.coevaluation _ _ _ X Z q ∧
      (rightDualIso p q).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Z q =
        @ExactPairing.evaluation _ _ _ X Y p := by
  constructor
  · have h := @coevaluation_comp_rightAdjointMate D _ _ X X ⟨Z⟩ ⟨Y⟩ (𝟙 X)
    simpa [rightDualIso] using h
  · have h := @rightAdjointMate_comp_evaluation D _ _ X X ⟨Z⟩ ⟨Y⟩ (𝟙 X)
    simpa [rightDualIso] using h

/-- The comparison carries the evaluation of the dual of `F.obj X` to the image of that of the
dual of `X`. -/
theorem mapRightDualIso_hom_evaluation (X : C) :
    (mapRightDualIso F X).hom ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D) =
      μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F :=
  (rightDualIso_spec (Functor.Monoidal.mapExactPairing F X (Xᘁ : C)) inferInstance).2

omit [RightRigidCategory C] in
/-- A map into a dual is determined by its composite with the evaluation. -/
theorem whiskerRight_comp_evaluation_injective {A W : D} :
    Function.Injective fun g : A ⟶ (Wᘁ : D) => g ▷ W ≫ ε_ W (Wᘁ : D) := by
  intro g g' h
  have h' := congrArg (tensorRightHomEquiv A W (Wᘁ : D) (𝟙_ D)) h
  simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
  exact (cancel_mono _).1 h'

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.PivotalCategoryB (pivotalIso)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D]
  {F : C ⥤ D} [F.Monoidal]

/-- A monoidal functor is pivotal exactly when the comparison of double duals carries the image
of each pivotal isomorphism to the pivotal isomorphism of the image. -/
theorem isPivotalFunctor_iff : IsPivotalFunctor F ↔
    ∀ X : C, F.map (pivotalIso X).hom ≫ (mapDoubleDualIso F X).hom =
      (pivotalIso (F.obj X)).hom := by
  refine forall_congr' fun X => ?_
  let e := mapRightDualIso F X
  let e' := mapRightDualIso F (Xᘁ : C)
  have hd : (mapDoubleDualIso F X).hom = e'.hom ≫ e.invᘁ := rfl
  have hmate : e.homᘁ ≫ e.invᘁ = 𝟙 (((F.obj X)ᘁ : D)ᘁ : D) := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have hmate' : e.invᘁ ≫ e.homᘁ = 𝟙 ((F.obj (Xᘁ : C))ᘁ : D) := by
    rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
  have hL : F.obj X ◁ e.hom ≫ (pivotalIso (F.obj X)).hom ▷ ((F.obj X)ᘁ : D) ≫
      ε_ ((F.obj X)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D) =
        ((pivotalIso (F.obj X)).hom ≫ e.homᘁ) ▷ F.obj (Xᘁ : C) ≫
          ε_ (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D) := by
    rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
      rightAdjointMate_comp_evaluation]
  have hR : μ F X (Xᘁ : C) ≫
      F.map ((pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ η F =
        (F.map (pivotalIso X).hom ≫ e'.hom) ▷ F.obj (Xᘁ : C) ≫
          ε_ (F.obj (Xᘁ : C)) ((F.obj (Xᘁ : C))ᘁ : D) := by
    rw [comp_whiskerRight, Category.assoc, mapRightDualIso_hom_evaluation F (Xᘁ : C),
      μ_natural_left_assoc, F.map_comp, Category.assoc]
  rw [hd]
  constructor
  · rintro ⟨φ, h₁, h₂⟩
    have hφ : φ = e.hom :=
      whiskerRight_comp_evaluation_injective (h₁.trans (mapRightDualIso_hom_evaluation F X).symm)
    subst hφ
    rw [← Category.assoc, ← whiskerRight_comp_evaluation_injective (hL.symm.trans (h₂.trans hR)),
      Category.assoc, hmate, Category.comp_id]
  · intro h
    refine ⟨e.hom, mapRightDualIso_hom_evaluation F X, hL.trans ?_⟩
    rw [hR, ← h, Category.assoc, Category.assoc, hmate', Category.comp_id]

end TensorCat
