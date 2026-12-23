import Canon.Other.Proofs.Knot.Cobordism.Supported
import Canon.Other.Proofs.Knot.Tangle.DrawnTangle
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# Cobordisms between tangle diagrams

A cobordism between two tangle diagrams with the same boundary points is the part over their disc
of a collared cobordism between drawn links that is a product outside. Isotopies rest outside the
disc, and the degree is the Euler characteristic less half the number of boundary points.

## Main definitions

* `Canon.TangleCobordism`: a cobordism between tangle diagrams over a disc;
* `Canon.TangleCobordism.IsIsotopic`, `Canon.TangleCobordism.degree`: isotopy and degree.
-/

noncomputable section

open Set

namespace Canon

/-- A cobordism between the tangle diagrams `W` and `W'` over the disc of centre `c` and radius
`r`, with the same boundary points: a collared cobordism of drawn links with these diagrams over
the disc which is a product outside it and near its rim.


-/
structure TangleCobordism (X Y : DrawnDiagram) (c : ℝ × ℝ) (r : ℝ) {b : ℕ}
    (W W' : DrawnTangle b) extends CollaredCobordism X.link Y.link where
  isSupported : toLinkCobordism.IsSupportedOver c r
  isOver : W.IsOver X.link c r
  isOver' : W'.IsOver Y.link c r
  rim_eq : W'.rim = W.rim

namespace TangleCobordism

variable {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- Isotopy of cobordisms between tangle diagrams: isotopy over the disc.

-/
def IsIsotopic (C C' : TangleCobordism X Y c r W W') : Prop :=
  C.toLinkCobordism.IsIsotopicOver C'.toLinkCobordism c r

/-- The degree of a cobordism between tangle diagrams with `b` boundary points: the Euler
characteristic of its part over the disc less `b / 2`, which is the Euler characteristic of the
whole link cobordism, the product outside adding a strip for each of the `b / 2` arcs there.


-/
def degree (C : TangleCobordism X Y c r W W') : ℤ :=
  eulerCharacteristic C.carrier

end TangleCobordism

end Canon

end
