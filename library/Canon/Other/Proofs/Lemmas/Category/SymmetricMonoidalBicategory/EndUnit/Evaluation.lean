import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPostcomposition

/-!
# Evaluation on endomorphisms of the unit

Evaluation of a presented symmetric monoidal bicategory in a model respects composition and the
structure cells strictly, so on endomorphisms of the unit it is a strict monoidal functor, and it is
braided, as the braiding there is determined by the interchange.

## Main definitions

* `SymmetricMonoidalPresentation.Free.endEval`: evaluation on endomorphisms of the unit, with its
  braided monoidal structure.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory BicatSquare

universe u t v w

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] (I : P.Model M)

/-- Evaluation on endomorphisms of the unit. -/
abbrev endEval : ((unit : P.Free) ⟶ unit) ⥤ ((unit : M) ⟶ unit) :=
  (evalPseudofunctor I).mapFunctor unit unit

set_option maxHeartbeats 1600000 in
-- The values of the structure squares are compared by unfolding their pastings.
/-- Evaluation carries the braiding of endomorphisms of the unit to the braiding. -/
theorem evalCell_endUnitBraiding (u v : (unit : P.Free) ⟶ unit) :
    evalCell I (endUnitBraiding u v).hom =
      (endUnitBraiding (B := M) (I.evalHom u) (I.evalHom v)).hom := by
  refine IsNatural.unique unitInverse ?_ (isNatural_endUnitBraiding _ _)
  have h := congrArg (evalCell I) (isNatural_endUnitBraiding u v)
  rw [evalCell_comp, evalCell_comp, evalCell_whiskerRight, evalCell_whiskerLeft] at h
  exact h

/-- Evaluation on endomorphisms of the unit is monoidal, with identity comparisons. -/
instance : (endEval I).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f g => by
        change evalCell I f ▷ I.evalHom g ≫ 𝟙 _ = 𝟙 _ ≫ evalCell I (f ▷ g)
        rw [evalCell_whiskerRight, Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := fun g f => by
        change I.evalHom g ◁ evalCell I f ≫ 𝟙 _ = 𝟙 _ ≫ evalCell I (g ◁ f)
        rw [evalCell_whiskerLeft, Category.id_comp, Category.comp_id]
      associativity := fun f g h => by
        change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ (I.evalHom f) (I.evalHom g) (I.evalHom h)).hom =
          (α_ (I.evalHom f) (I.evalHom g) (I.evalHom h)).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun f => by
        change (λ_ (I.evalHom f)).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ (I.evalHom f)).hom
        simp
      right_unitality := fun f => by
        change (ρ_ (I.evalHom f)).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ (I.evalHom f)).hom
        simp }

/-- Evaluation on endomorphisms of the unit is braided. -/
instance : (endEval I).Braided where
  braided u v := by
    change 𝟙 _ ≫ evalCell I (endUnitBraiding u v).hom =
      (endUnitBraiding (I.evalHom u) (I.evalHom v)).hom ≫ 𝟙 _
    rw [evalCell_endUnitBraiding, Category.id_comp, Category.comp_id]

end Canon.SymmetricMonoidalPresentation.Free
