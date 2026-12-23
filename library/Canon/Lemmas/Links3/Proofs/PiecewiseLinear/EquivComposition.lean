import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Published3.PiecewiseLinear.Homeomorphism

/-!
# Composites and inverses of piecewise linear homeomorphisms

The operations `PLEquiv.trans` and `PLEquiv.symm` of the proofs are the official composite and the
official inverse of piecewise linear homeomorphisms.

## Main results

* `Published3.Links.PLEquivComposition.trans_eq_plComp`
* `Published3.Links.PLEquivComposition.symm_eq_plInverse`
-/

open Geometry Geometry.SimplicialComplex

namespace Published3.Links.PLEquivComposition

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G}

/-- A piecewise linear homeomorphism is given by its map. -/
theorem ext_toEquiv {e f : PLEquiv K L} (h : ∀ x, e.toEquiv x = f.toEquiv x) : e = f := by
  obtain ⟨e, _, _⟩ := e
  obtain ⟨f, _, _⟩ := f
  obtain rfl : e = f := Equiv.ext h
  rfl

/-- **Composites**: the two composites are equal; both send `x` to `f (e x)`. -/
theorem trans_eq_plComp (e : PLEquiv K L) (f : PLEquiv L M) : e.trans f = plComp e f :=
  ext_toEquiv fun _ => rfl

/-- **Inverses**: the two inverses are equal; both send `e x` to `x`. -/
theorem symm_eq_plInverse (e : PLEquiv K L) : e.symm = plInverse e :=
  ext_toEquiv fun _ => rfl

end Published3.Links.PLEquivComposition
