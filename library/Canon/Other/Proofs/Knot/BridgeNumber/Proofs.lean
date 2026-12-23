import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LowerBound
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Subadditive

/-!
# Proof of the additivity of the bridge number
-/

noncomputable section

namespace Canon

/-- The bridge number of a connected sum of two knots is one less than the sum of their bridge
numbers.
Route: the splicing bound is `Knot.IsConnectedSum.bridgeNumber_add_one_le`. The other bound is
`Knot.IsConnectedSum.add_le_bridgeNumber_add_one`, by an induction on the critical points of the
height on a decomposing sphere: an extremal disc with its twin outside is pushed away
(`BridgeSphere.exists_outer`, `BridgeSphere.exists_isFlatLeaf`,
`BridgeSphere.IsFlatLeaf.exists_push`), and a sphere with two critical points is cut
(`BridgeSphere.bridgeNumber_add_le_of_ncard_le_two`). Departures: a sphere meeting the knot twice
stands for the companion torus of the published argument, and levels are spheres about a point.
When every extremal disc is pierced the saddles form a path
(`BridgeSphere.exists_leaf_or_isZigzag`), handled by exchanging two saddles
(`BridgeSphere.IsZigzag.exists_exchange`) or by moving the puncture over a maximum
(`BridgeSphere.IsZigzag.isCleanInside`, `BridgeSphere.exists_slide`). -/
theorem bridgeNumber_connectedSum_proved :
    ∀ K₁ K₂ K : Knot, Knot.IsConnectedSum K₁ K₂ K →
      K.bridgeNumber + 1 = K₁.bridgeNumber + K₂.bridgeNumber := fun _ _ _ h =>
  le_antisymm h.bridgeNumber_add_one_le h.add_le_bridgeNumber_add_one

end Canon
