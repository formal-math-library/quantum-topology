/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Straight
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Crossings

/-!
# Surgery presentations in the position of a closed braid

The surgery link and the graph of a presentation can be moved into the position of a closed braid
that passes one page with all coupons on it.  Seen from above, they are in general position.

## Main results

* `Supplements.GraphHQFT.exists_closedBraidDiagram`: every upright `G`-graph in a closed connected
  manifold has a surgery presentation in this position.
* `Supplements.GraphHQFT.generalPosition`: its picture is a diagram.
-/

open Set FurtherTheory.GraphHQFT Supplements.DiagramPicture

universe v'

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x}

/-- **Every upright `G`-graph in a closed connected manifold has a surgery presentation in the
position of a closed braid**, with all coupons on one page. -/
theorem exists_closedBraidDiagram [PathConnectedSpace X] (hP : P.IsFilling)
    (h : IsEmpty P.space.base₁.M) (hc : ConnectedSpace P.space.W) :
    ∃ Q : SurgeryPresentation P, Nonempty (ClosedBraidDiagram Q) :=
  (exists_drawing (.refl _) hP h hc).imp fun _ ⟨D⟩ => ⟨D.toClosedBraidDiagram⟩

/-- **A closed braid diagram is in general position.**  Seen from above, two points of the link and
the graph lie over each other only at the crossing of a letter of the word.  No third point lies
there, and neither of the two is on a coupon. -/
theorem generalPosition {Q : SurgeryPresentation P} (D : ClosedBraidDiagram Q)
    {p p' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ spaceGraph Q) (hp' : p' ∈ spaceGraph Q)
    (hne : p ≠ p') (h : shadow p = shadow p') :
    shadow p ∈ range (crossing D.word) ∧
      (∀ q ∈ spaceGraph Q, shadow q = shadow p → q = p ∨ q = p') ∧
      ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Q.stabilised.graph.coupon c (s, t, 0) ≠ Q.ofSphere (Knot.stereoInv p) := by
  refine ⟨crossings_eq D ▸ ⟨p, hp, p', hp', hne, rfl, h.symm⟩, fun q hq e => ?_,
    fun c s hs t ht e => hne (eq_of_shadow_eq D c hs ht e hp' h.symm).symm⟩
  rcases eq_or_eq_of_shadow_eq D hp hp' hq h e.symm with e | e | e
  exacts [absurd e hne, .inl e.symm, .inr e.symm]

end Supplements.GraphHQFT
