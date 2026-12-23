import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.DiagonalComponent

/-!
# Diagonal components of a monoidal category: the two definitions agree

A component `𝟙_i` of the unit object is a retract of the unit object.  The diagonal component
`TensorCat.UnitComponent.diagonalMonoidalCategory`, on the objects isomorphic to `𝟙_i ⊗ Y ⊗ 𝟙_i`,
is that of the retract, `TensorCat.componentMonoidalCategory`, on the objects on which the
idempotent acts as the identity from both sides.

## Main results

* `SharedLemmasB.DiagonalComponents.diagonal_eq`: the two have the same objects.
* `SharedLemmasB.DiagonalComponents.comparison`: the identity of objects and morphisms is a monoidal
  functor from one to the other, and an equivalence.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB.DiagonalComponents

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] (c : UnitComponent C)

/-- The two diagonal components of a component of the unit object have the same objects. -/
theorem diagonal_eq : c.diagonal =
    componentSubcategory (c.retract.r ≫ c.retract.i) (c.retract.r ≫ c.retract.i) :=
  funext fun X => propext (exists_iso_retract_tensor_iff c.retract X)

/-- The identity of objects and morphisms, between the two diagonal components. -/
abbrev comparison : c.diagonal.FullSubcategory ⥤
    (componentSubcategory (c.retract.r ≫ c.retract.i)
      (c.retract.r ≫ c.retract.i)).FullSubcategory :=
  ObjectProperty.ιOfLE (diagonal_eq c).le

/-- It is a monoidal functor, whose structure isomorphisms are identities. -/
instance : (comparison c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp)
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change c.ι ▷ X.obj ≫ (λ_ X.obj).hom =
          𝟙 c.obj ▷ X.obj ≫ 𝟙 _ ≫ c.ι ▷ X.obj ≫ (λ_ X.obj).hom
        simp)
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change X.obj ◁ c.ι ≫ (ρ_ X.obj).hom =
          X.obj ◁ 𝟙 c.obj ≫ 𝟙 _ ≫ X.obj ◁ c.ι ≫ (ρ_ X.obj).hom
        simp) }

/-- It is an equivalence. -/
instance : (comparison c).IsEquivalence where
  essSurj := ⟨fun X => ⟨⟨X.obj, (diagonal_eq c).ge _ X.property⟩, ⟨Iso.refl _⟩⟩⟩

end SharedLemmasB.DiagonalComponents
