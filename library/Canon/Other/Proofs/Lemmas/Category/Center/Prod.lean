import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.Braided.ProdBraided

/-!
# Pairs of central objects

A pair of objects of two Drinfeld centres is an object of the centre of the product, with the
componentwise half-braiding. This gives a braided functor.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace Canon

universe v u₁ u₂

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D]

attribute [local instance] prodBraidedCategory

namespace DrinfeldCenter

/-- A pair of central objects as a central object of the product. -/
def prodObj (Z : DrinfeldCenter C) (W : DrinfeldCenter D) : DrinfeldCenter (C × D) :=
  ⟨(Z.1, W.1),
    { β := fun U ↦ (Z.2.β U.1).prod (W.2.β U.2)
      monoidal := fun U U' ↦ Prod.ext (Z.2.monoidal U.1 U'.1) (W.2.monoidal U.2 U'.2)
      naturality := fun f ↦ Prod.ext (Z.2.naturality f.1) (W.2.naturality f.2) }⟩

/-- Pairs of central objects as central objects of the product. -/
noncomputable def prodFunctor : DrinfeldCenter C × DrinfeldCenter D ⥤ DrinfeldCenter (C × D) where
  obj X := prodObj X.1 X.2
  map f := ⟨f.1.f ×ₘ f.2.f, fun U ↦ Prod.ext (f.1.comm U.1) (f.2.comm U.2)⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- Forming pairs of central objects is monoidal. -/
@[implicit_reducible]
noncomputable def prodFunctorCore :
    (prodFunctor (C := C) (D := D)).CoreMonoidal where
  εIso :=
    { hom := ⟨𝟙 _, fun U ↦ Prod.ext (Center.Hom.comm (𝟙 (𝟙_ (DrinfeldCenter C))) U.1)
        (Center.Hom.comm (𝟙 (𝟙_ (DrinfeldCenter D))) U.2)⟩
      inv := ⟨𝟙 _, fun U ↦ Prod.ext (Center.Hom.comm (𝟙 (𝟙_ (DrinfeldCenter C))) U.1)
        (Center.Hom.comm (𝟙 (𝟙_ (DrinfeldCenter D))) U.2)⟩
      hom_inv_id := hom_ext (Category.comp_id _)
      inv_hom_id := hom_ext (Category.comp_id _) }
  μIso X Y :=
    { hom := ⟨𝟙 _, fun U ↦ Prod.ext (Center.Hom.comm (𝟙 (X.1 ⊗ Y.1)) U.1)
        (Center.Hom.comm (𝟙 (X.2 ⊗ Y.2)) U.2)⟩
      inv := ⟨𝟙 _, fun U ↦ Prod.ext (Center.Hom.comm (𝟙 (X.1 ⊗ Y.1)) U.1)
        (Center.Hom.comm (𝟙 (X.2 ⊗ Y.2)) U.2)⟩
      hom_inv_id := hom_ext (Category.comp_id _)
      inv_hom_id := hom_ext (Category.comp_id _) }
  μIso_hom_natural_left _ _ := hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right _ _ := hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity X Y Z := hom_ext (Prod.ext
    (show 𝟙 (X.1.1 ⊗ Y.1.1) ▷ Z.1.1 ≫ 𝟙 _ ≫ (α_ X.1.1 Y.1.1 Z.1.1).hom =
      (α_ _ _ _).hom ≫ X.1.1 ◁ 𝟙 _ ≫ 𝟙 _ by simp)
    (show 𝟙 (X.2.1 ⊗ Y.2.1) ▷ Z.2.1 ≫ 𝟙 _ ≫ (α_ X.2.1 Y.2.1 Z.2.1).hom =
      (α_ _ _ _).hom ≫ X.2.1 ◁ 𝟙 _ ≫ 𝟙 _ by simp))
  left_unitality X := hom_ext (Prod.ext
    (show (λ_ X.1.1).hom = 𝟙 _ ▷ X.1.1 ≫ 𝟙 _ ≫ (λ_ X.1.1).hom by simp)
    (show (λ_ X.2.1).hom = 𝟙 _ ▷ X.2.1 ≫ 𝟙 _ ≫ (λ_ X.2.1).hom by simp))
  right_unitality X := hom_ext (Prod.ext
    (show (ρ_ X.1.1).hom = X.1.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.1.1).hom by simp)
    (show (ρ_ X.2.1).hom = X.2.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.2.1).hom by simp))

noncomputable instance : (prodFunctor (C := C) (D := D)).Monoidal :=
  (prodFunctorCore (C := C) (D := D)).toMonoidal

/-- Forming pairs of central objects is braided. -/
noncomputable instance : (prodFunctor (C := C) (D := D)).Braided where
  braided X Y := hom_ext (Prod.ext
    (show 𝟙 (X.1.1 ⊗ Y.1.1) ≫ (X.1.2.β Y.1.1).hom = (X.1.2.β Y.1.1).hom ≫ 𝟙 _ by simp)
    (show 𝟙 (X.2.1 ⊗ Y.2.1) ≫ (X.2.2.β Y.2.1).hom = (X.2.2.β Y.2.1).hom ≫ 𝟙 _ by simp))

end DrinfeldCenter

end Canon
