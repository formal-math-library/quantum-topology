/-
The map out of a product with a disjoint union given by two maps with a common target.
-/
import Mathlib.Logic.Equiv.Sum

/-!
# Two maps out of products with a common factor and a common target

For `f : P × M → A` and `g : P × M' → A`, the map `Manifold.elimCollar f g` sends `(p, inl x)` to
`f (p, x)` and `(p, inr x)` to `g (p, x)`.  It is used with `P` a half line, to make one collar
of a manifold with boundary out of the collars of two parts of its boundary.
-/

namespace Manifold

/-- The map `P × (M ⊕ M') → A` that is `f : P × M → A` on `P × M` and `g : P × M' → A` on
`P × M'`. -/
def elimCollar {P M M' A : Type*} (f : P × M → A) (g : P × M' → A) : P × (M ⊕ M') → A :=
  Sum.elim f g ∘ Equiv.prodSumDistrib P M M'

end Manifold
