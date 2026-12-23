import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Published3.Manifold3.PuncturedSolidTorus

/-!
# Changes of coordinates of the punctured solid torus

The change of coordinates of the open solid torus with four integer exponents is, off the core, the
linear map given by the matrix of the exponents.

## Main results

* `Published3.Links.LinearExchange.coe_linearMap`
-/

namespace Published3.Links.LinearExchange

/-- The linear map of the punctured solid torus given by a matrix is the change of coordinates with
its entries as exponents. -/
theorem coe_linearMap (e f p q : ℤ) (x : PuncturedSolidTorus) :
    (PuncturedSolidTorus.linearMap !![e, q; f, p] x : Circle × ℂ) =
      Canon.linearExchange e f p q x :=
  rfl

end Published3.Links.LinearExchange
