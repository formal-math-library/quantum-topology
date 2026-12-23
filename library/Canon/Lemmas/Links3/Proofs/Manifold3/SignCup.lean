import Canon.Lemmas.Manifold3.ProjectiveLinking

/-!
# The square of the sign cochain

The integral cocycle `Manifold3.signCup` of real projective three-space is the official cup product
of the sign cochain with itself.

## Main results

* `Published3.Links.signCup_eq_cochainCup`
-/

namespace Published3.Links

/-- **The cup square of the sign cochain** of real projective three-space is its official cup
product with itself, for the multiplication of the integers. -/
theorem signCup_eq_cochainCup : Manifold3.signCup =
    AlgebraicTopology.cochainCup (LinearMap.mul ℤ ℤ) 1 1 Manifold3.signCochain
      Manifold3.signCochain :=
  rfl

end Published3.Links
