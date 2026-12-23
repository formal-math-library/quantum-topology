import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Ribbon categories

A twist on a braided right rigid monoidal category, the ribbon condition, and the Drinfeld
morphism `X ⟶ Xᘁᘁ`. Here `Xᘁ` is Mathlib's right dual, with `η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and
`ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`; several books call the same object the left dual of `X`.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A ribbon category: a braided rigid monoidal category with a natural automorphism `θ` of the
identity functor that measures the failure of the double braiding to be trivial on tensor
products and is compatible with duality.


-/
class RibbonCategory where
  /-- The twist at an object. -/
  twist : ∀ X : C, X ≅ X
  /-- The twist is natural. -/
  twist_naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (twist Y).hom = (twist X).hom ≫ f
  /-- The balancing equation: the twist of a tensor product is the double braiding followed by
  the twists of the two factors. -/
  twist_tensor : ∀ X Y : C, (twist (X ⊗ Y)).hom =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom)
  /-- The twist of a dual object is the mate of the twist. -/
  twist_rightDual : ∀ X : C, (twist Xᘁ).hom = (twist X).homᘁ


namespace RibbonCategory

attribute [reassoc] twist_naturality twist_tensor

end RibbonCategory

variable {C}

/-- The Drinfeld morphism of a braided rigid category: create a dual pair `Xᘁ`, `Xᘁᘁ` to the
right of `X`, cross `X` over `Xᘁ`, and evaluate `Xᘁ` against `X`.

-/
def drinfeldMorphism (X : C) : X ⟶ (Xᘁ)ᘁ :=
  (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ X Xᘁ).hom ▷ (Xᘁ)ᘁ ≫
    ε_ X Xᘁ ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom

end Canon
