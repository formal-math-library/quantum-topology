import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Balanced braided categories

A balancing of a braided monoidal category is a natural automorphism of the identity functor which
measures, on tensor products, the double braiding. Unlike a ribbon structure it asks nothing of
duals, so it makes sense for categories in which not every object has a dual.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A balanced braided category: a braided monoidal category with a natural automorphism `θ` of the
identity functor, the twist, such that the twist of a tensor product is the double braiding followed
by the twists of the two factors.


-/
class BalancedBraided where
  /-- The twist at an object. -/
  twist : ∀ X : C, X ≅ X
  /-- The twist is natural. -/
  twist_naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (twist Y).hom = (twist X).hom ≫ f
  /-- The twist of a tensor product. -/
  twist_tensor : ∀ X Y : C, (twist (X ⊗ Y)).hom =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((twist X).hom ⊗ₘ (twist Y).hom)

namespace BalancedBraided

attribute [reassoc] twist_naturality twist_tensor

end BalancedBraided

end Canon
