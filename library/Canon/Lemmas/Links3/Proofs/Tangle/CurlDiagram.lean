/-
The sliced diagram of a curl: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Published3.Tangle.StandardDiagrams

/-!
# The diagram of a positive curl

The diagram `Canon.SlicedTangle.curlDiagram` of a strand with a curl of writhe `1`, a cup, a
crossing and a cap, is the diagram `Published3.SlicedTangle.curl` of a strand with a positive curl.

## Main results

* `Published3.Links.CurlDiagram.slicedTangleEquiv_curlDiagram`
-/

universe u v

namespace Published3.Links.CurlDiagram

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The two diagrams of a positive curl agree.** -/
theorem slicedTangleEquiv_curlDiagram (a : TangleEnd κ) :
    slicedTangleEquiv (Canon.SlicedTangle.curlDiagram a : Canon.SlicedTangle κ Coupon [a] [a]) =
      SlicedTangle.curl a true :=
  rfl

end Published3.Links.CurlDiagram
