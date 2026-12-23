/-
The transformation law of the Christoffel symbols in the proofs on limits of Riemannian manifolds.
-/
import Canon.Lemmas.Riemannian.Geometrisation.TransitionBounds
import Canon.Published3.Riemannian.ChristoffelTransition

/-!
# The transformation law of the Christoffel symbols

The bounds on changes of chart use the right-hand side of the transformation law of the Christoffel
symbols as a function of a triple: the derivative of the change of chart and the symbols in the two
charts. It is the official one.

## Main result

* `Published3.Links.transitionLaw_eq_christoffelTransition`
-/

namespace Published3.Links

/-- The right-hand side of the law, as a function of a triple, is the official one. -/
theorem transitionLaw_eq_christoffelTransition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (Γ Γ' : E →L[ℝ] E →L[ℝ] E) :
    SmoothLimit.transitionLaw (A, Γ, Γ') = Riemannian.christoffelTransition A Γ Γ' :=
  rfl

end Published3.Links
