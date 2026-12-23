import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Published3.Tangle.StandardDiagrams

/-!
# The Hopf link with labelled components

The closure `Canon.KnotExample.numberedHopf` of two half twists of two upward strands labelled `a`
and `b` is, slice by slice, the official diagram of the Hopf link with these colours.
-/

namespace Published3.Links.StandardDiagrams

/-- **The Hopf link** with labelled components is the official one with two upward strands and two
positive crossings. -/
theorem slicedTangleEquiv_numberedHopf {κ : Type*} (a b : κ) :
    slicedTangleEquiv (Canon.KnotExample.numberedHopf a b) =
      SlicedTangle.hopfLink (a, true) (b, true) true :=
  rfl

end Published3.Links.StandardDiagrams
