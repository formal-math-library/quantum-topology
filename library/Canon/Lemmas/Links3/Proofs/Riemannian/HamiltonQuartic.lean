import Canon.Lemmas.Riemannian.ThreeDim.Reaction
import Canon.Published3.Algebra.SchurExpression

/-!
# Hamilton's quartic

The reaction terms of the Ricci flow in dimension three are bounded by a quartic
`Riemannian.ThreeDim.quartic` in the eigenvalues of the Ricci tensor. It is Schur's expression for
the exponent two.

## Main result

* `Published3.Links.HamiltonQuartic.quartic_eq`: the two expressions agree.
-/

namespace Published3.Links.HamiltonQuartic

/-- **Hamilton's quartic** is Schur's expression for the exponent two. -/
theorem quartic_eq (a b c : ℝ) :
    Riemannian.ThreeDim.quartic a b c = schurExpression 2 a b c :=
  rfl

end Published3.Links.HamiltonQuartic
