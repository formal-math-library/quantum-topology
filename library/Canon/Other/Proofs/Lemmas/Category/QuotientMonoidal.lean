import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal quotient categories

A congruence of a monoidal category that is stable under whiskering on either side makes the
quotient category monoidal and the projection a monoidal functor.
-/

noncomputable section

universe v u

namespace Canon

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C) [Congruence r]

/-- The monoidal structure that a quotient category inherits from a congruence which is stable
under whiskering on either side. -/
@[implicit_reducible]
def quotientMonoidal (hl : ∀ (X : C) {Y Z : C} (f g : Y ⟶ Z), r f g → r (X ◁ f) (X ◁ g))
    (hr : ∀ {Y Z : C} (f g : Y ⟶ Z) (X : C), r f g → r (f ▷ X) (g ▷ X)) :
    MonoidalCategory (CategoryTheory.Quotient r) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  tensorUnit := ⟨𝟙_ C⟩
  whiskerLeft X {_ _} f :=
    Quot.liftOn f (fun f => (CategoryTheory.Quotient.functor r).map (X.as ◁ f)) fun f g h =>
      CategoryTheory.Quotient.sound r (hl _ f g (HomRel.compClosure_iff_self _ f g |>.1 h))
  whiskerRight {_ _} f X :=
    Quot.liftOn f (fun f => (CategoryTheory.Quotient.functor r).map (f ▷ X.as)) fun f g h =>
      CategoryTheory.Quotient.sound r (hr f g _ (HomRel.compClosure_iff_self _ f g |>.1 h))
  associator X Y Z := (CategoryTheory.Quotient.functor r).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (CategoryTheory.Quotient.functor r).mapIso (λ_ X.as)
  rightUnitor X := (CategoryTheory.Quotient.functor r).mapIso (ρ_ X.as)
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := congrArg (CategoryTheory.Quotient.functor r).map
    (show 𝟙 X.as ▷ Y.as ≫ X.as ◁ 𝟙 Y.as = 𝟙 (X.as ⊗ Y.as) by simp)
  tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact congrArg (CategoryTheory.Quotient.functor r).map (by simp [whisker_exchange_assoc])
  whiskerLeft_id X Y := congrArg (CategoryTheory.Quotient.functor r).map
    (MonoidalCategory.whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := congrArg (CategoryTheory.Quotient.functor r).map
    (id_whiskerRight X.as Y.as)
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact congrArg (CategoryTheory.Quotient.functor r).map (by simp)
  leftUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (CategoryTheory.Quotient.functor r).map (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (CategoryTheory.Quotient.functor r).map (rightUnitor_naturality f)
  pentagon W X Y Z := congrArg (CategoryTheory.Quotient.functor r).map
    (pentagon W.as X.as Y.as Z.as)
  triangle X Y := congrArg (CategoryTheory.Quotient.functor r).map (triangle X.as Y.as)

/-- The projection onto a monoidal quotient is monoidal, with identities as structure maps. -/
@[implicit_reducible]
def quotientFunctorMonoidal
    (hl : ∀ (X : C) {Y Z : C} (f g : Y ⟶ Z), r f g → r (X ◁ f) (X ◁ g))
    (hr : ∀ {Y Z : C} (f g : Y ⟶ Z) (X : C), r f g → r (f ▷ X) (g ▷ X)) :
    letI := quotientMonoidal r hl hr
    (CategoryTheory.Quotient.functor r).Monoidal :=
  letI := quotientMonoidal r hl hr
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

end Canon
