/-
The disjoint union of two maps defined on products with a common factor.
-/
import Mathlib.Logic.Equiv.Sum

/-!
# Disjoint union of two maps out of products with a common factor

For `f : P × M → A` and `g : P × M' → B`, the map `Manifold.sumCollar f g` sends `(p, inl x)` to
`inl (f (p, x))` and `(p, inr x)` to `inr (g (p, x))`.  It is used with `P` a half line, to
assemble the collars of a disjoint union of manifolds with boundary from the collars of the
summands.
-/

namespace Manifold

/-- The disjoint union of `f : P × M → A` and `g : P × M' → B`, as a map
`P × (M ⊕ M') → A ⊕ B`: it is `f` on `P × M` and `g` on `P × M'`. -/
def sumCollar {P M M' A B : Type*} (f : P × M → A) (g : P × M' → B) : P × (M ⊕ M') → A ⊕ B :=
  Sum.map f g ∘ Equiv.prodSumDistrib P M M'

end Manifold
