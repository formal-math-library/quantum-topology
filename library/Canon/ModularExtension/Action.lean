import Canon.ModularExtension.Product

/-!
# The action of the modular extensions of super vector spaces

The classes of modular extensions of the category `sVec` of super vector spaces act on the
classes of modular extensions of a super-modular category `B`: the class of an extension `N` of
`sVec` sends the class of an extension `M` of `B` to the class of the product of `M` and `N`
over `sVec`.  That product is the category of local modules over the algebra `𝟙 ⊕ (f ⊠ f)` of
the two fermions in a Deligne product of `M` and `N`, with `B` embedded by free modules; it is
the relation `TensorCat.IsProductOverSVec` between three modular extensions.  So the action is
given here as a property of a map `Mext(sVec) → Mext(B) → Mext(B)`, which at most one map has.

## Main definition

* `TensorCat.IsMextAction act`: the map `act` is the action of `Mext(sVec)` on `Mext(B)`.
-/

universe u

namespace TensorCat

open CategoryTheory

/-- The map `act : Mext(sVec) → Mext(B) → Mext(B)` is the action of the set `Mext(sVec)` of
classes of modular extensions of the category `sVec` of super vector spaces on the set
`Mext(B)` of classes of modular extensions of the braided category `B`.  That is:

* every modular extension `N` of `sVec` and every modular extension `M` of `B` have a product
  over `sVec`, a modular extension of `B` again: the category of local modules over the algebra
  `𝟙 ⊕ (f ⊠ f)` of the fermions of `M` and `N` in a Deligne product of `M` and `N`, in which
  `B` is embedded by free modules (`TensorCat.IsProductOverSVec`);
* `act` sends the pair of the class of `N` and the class of `M` to the class of every such
  product.

Convention: a property of a map, as the product of modular extensions is a relation; that products exist and that their classes depend only on the classes of the factors is part of the property. `B` may be any braided `ℂ`-linear monoidal category: when it has a modular extension, an action exists only if its Müger centre is a copy of `sVec`, and when it has none, `Mext(B)` is empty and its only map is the action.

See more: lan-kong-wen-modular-extensions p.23
See more: lan-kong-wen-modular-extensions p.23 -/
def IsMextAction {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (act : Mext SVec.1 → Mext B → Mext B) : Prop :=
  (∀ (N : ModularExtension SVec.1) (M : ModularExtension B),
    ∃ P : ModularExtension B, IsProductOverSVec M N P) ∧
  ∀ (N : ModularExtension SVec.1) (M P : ModularExtension B),
    IsProductOverSVec M N P → act (Mext.mk N) (Mext.mk M) = Mext.mk P

end TensorCat
