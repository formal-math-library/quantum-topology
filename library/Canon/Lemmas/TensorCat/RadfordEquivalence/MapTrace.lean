/-
The values of a monoidal functor at traces.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualSwap
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# Traces under a monoidal functor

Let `F` be a monoidal functor to a category with right duals, let `Y` be a right dual of `X` and `Z`
a right dual of `Y`. Isomorphisms `(F X)ᘁ ≅ F Y` and `(F Y)ᘁ ≅ F Z` that carry the evaluations to
each other give an isomorphism `(F X)ᘁᘁ ≅ F Z`. Traces formed with it are the values of `F` at
traces.
-/

universe v u v' u'

namespace CategoryTheory.Functor.Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {S : Type u'} [Category.{v'} S] [MonoidalCategory S] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] (F : S ⥤ C) [F.Monoidal] {X Y Z X' Y' : S}
  [ExactPairing X Y] [ExactPairing Y Z] [ExactPairing X' Y']

omit [RightRigidCategory C] [ExactPairing Y Z] in
/-- If `f : Y' ⟶ Y` is the mate of `g : X ⟶ X'`, then `F f` is the mate of `F g`. -/
theorem map_whiskerRight_evaluation (f : Y' ⟶ Y) (g : X ⟶ X')
    (h : f ▷ X ≫ ε_ X Y = Y' ◁ g ≫ ε_ X' Y') :
    F.map f ▷ F.obj X ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F =
      F.obj Y' ◁ F.map g ≫ μ F Y' X' ≫ F.map (ε_ X' Y') ≫ η F := by
  rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, h, F.map_comp_assoc]

omit [RightRigidCategory C] in
/-- The value of a monoidal functor at an endomorphism `s` of the unit object is determined by the
endomorphism of the unit object that it gives. -/
theorem map_eq_of_unit_comp {s s' : 𝟙_ S ⟶ 𝟙_ S}
    (h : ε F ≫ F.map s ≫ η F = ε F ≫ F.map s' ≫ η F) : F.map s = F.map s' := by
  have h' := congrArg (fun x => η F ≫ x ≫ ε F) h
  simpa using h'

variable (e : ((F.obj X)ᘁ : C) ≅ F.obj Y) (e' : ((F.obj Y)ᘁ : C) ≅ F.obj Z)

omit [ExactPairing X Y] in
/-- The trace of `F g : F X' ⟶ F Z ≅ (F X)ᘁᘁ` and `F f : F Y' ⟶ F Y ≅ (F X)ᘁ`. -/
theorem map_trace
    (he' : e'.inv ▷ F.obj Y ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ : C) = μ F Z Y ≫ F.map (ε_ Y Z) ≫ η F)
    (g : X' ⟶ Z) (f : Y' ⟶ Y) :
    (ε F ≫ F.map (η_ X' Y') ≫ δ F X' Y') ≫
        (F.map g ≫ ((rightAdjointMateIso e).symm ≪≫ e').inv) ▷ F.obj Y' ≫
          _ ◁ (F.map f ≫ e.inv) ≫ ε_ ((F.obj X)ᘁ : C) _ =
      ε F ≫ F.map (η_ X' Y' ≫ g ▷ Y' ≫ Z ◁ f ≫ ε_ Y Z) ≫ η F := by
  have h1 : ((rightAdjointMateIso e).symm ≪≫ e').inv = e'.inv ≫ (e.hom)ᘁ := rfl
  have h2 : ((e.hom)ᘁ : ((F.obj Y)ᘁ : C) ⟶ _) ▷ ((F.obj X)ᘁ : C) ≫ ε_ ((F.obj X)ᘁ : C) _ =
      ((F.obj Y)ᘁ : C) ◁ e.hom ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ : C) :=
    rightAdjointMate_comp_evaluation _
  have h3 : (F.map g ≫ e'.inv ≫ (e.hom)ᘁ) ▷ F.obj Y' ≫ _ ◁ (F.map f ≫ e.inv) ≫
      ε_ ((F.obj X)ᘁ : C) _ = F.map g ▷ F.obj Y' ≫ F.obj Z ◁ F.map f ≫ μ F Z Y ≫
        F.map (ε_ Y Z) ≫ η F := by
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      ← whisker_exchange_assoc, h2, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← whisker_exchange_assoc, he']
  rw [h1, h3]
  simp

/-- The trace of `F f : F X ⟶ F Z ≅ (F X)ᘁᘁ`. -/
theorem map_trace_self (he : e.inv ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : C) =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F)
    (he' : e'.inv ▷ F.obj Y ≫ ε_ (F.obj Y) ((F.obj Y)ᘁ : C) = μ F Z Y ≫ F.map (ε_ Y Z) ≫ η F)
    (g : X ⟶ Z) :
    η_ (F.obj X) ((F.obj X)ᘁ : C) ≫
        (F.map g ≫ ((rightAdjointMateIso e).symm ≪≫ e').inv) ▷ ((F.obj X)ᘁ : C) ≫
          ε_ ((F.obj X)ᘁ : C) _ =
      ε F ≫ F.map (η_ X Y ≫ g ▷ Y ≫ ε_ Y Z) ≫ η F := by
  have h1 : η_ (F.obj X) ((F.obj X)ᘁ : C) ≫ F.obj X ◁ e.hom = ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
    ExactPairing.coevaluation_eq_of_evaluation_eq (exactPairingCongrRight e.symm)
      (mapExactPairing F X Y) he
  have h2 := map_trace F e e' he' g (𝟙 Y)
  rw [← h1, F.map_id, Category.id_comp, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h2
  simpa using h2

end CategoryTheory.Functor.Monoidal
