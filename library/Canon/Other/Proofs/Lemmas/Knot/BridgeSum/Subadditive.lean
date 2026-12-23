import Canon.Other.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.UpperBound
import Canon.Other.Proofs.Lemmas.Knot.Tie.ConnectedSum

/-!
# The bridge number is subadditive under connected sum

The sum with one maximum fewer than the two bridge numbers together is isotopic to every other
sum of the two knots, so the bound holds for all connected sums.

## Main statements

* `Canon.Knot.bridgeNumber_eq_of_isIsotopic`: the bridge number is an invariant of isotopy.
* `Canon.Knot.IsConnectedSum.bridgeNumber_add_one_le`: the upper half of additivity.
-/

namespace Canon.Knot

/-- Isotopic knots have the same bridge number. -/
theorem bridgeNumber_eq_of_isIsotopic {K L : Knot} (h : K.1.IsIsotopic L.1) :
    K.bridgeNumber = L.bridgeNumber :=
  congrArg sInf (Set.ext fun _ => ⟨fun ⟨M, hM, hn⟩ => ⟨M, h.symm.trans hM, hn⟩,
    fun ⟨M, hM, hn⟩ => ⟨M, h.trans hM, hn⟩⟩)

/-- A connected sum has bridge number less than the sum of those of its summands. -/
theorem IsConnectedSum.bridgeNumber_add_one_le {K₁ K₂ K : Knot} (h : IsConnectedSum K₁ K₂ K) :
    K.bridgeNumber + 1 ≤ K₁.bridgeNumber + K₂.bridgeNumber := by
  obtain ⟨L, hL, hle⟩ := exists_isConnectedSum_bridgeNumber_add_one_le K₁ K₂
  rwa [bridgeNumber_eq_of_isIsotopic
    (h.isIsotopic hL (Link.isIsotopic_refl _) (Link.isIsotopic_refl _))]

end Canon.Knot
