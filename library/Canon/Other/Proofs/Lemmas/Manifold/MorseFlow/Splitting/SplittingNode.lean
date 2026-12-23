import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stabilisation

/-!
# Middle surfaces as nodes

The flows with one source and one sink with a middle surface are the nodes; two are joined if the
side below the first is moved by flows to that below the second, or a stabilisation of it is.

## Main definitions

* `SplittingNode M`: a flow with a middle surface;
* `SplittingNode.IsEdge`: moved, or a stabilisation moved.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- A flow with one source and one sink and a middle surface of it. -/
structure SplittingNode (M : ClosedOrientedManifold 3) where
  /-- The flow. -/
  flow : HeegaardFlow M
  /-- The middle surface. -/
  middle : flow.MiddleSurface

namespace SplittingNode

variable {M : ClosedOrientedManifold 3} (N : SplittingNode M)

/-- The number of saddles of index one. -/
def genus : ℕ := (N.flow.zeros 1).card

/-- The number of saddles of index one is the genus of the flow. -/
theorem coe_genus : (N.genus : ℤ) = N.flow.toLinearZeroFlow.genus := by
  simp [genus, LinearZeroFlow.genus, N.flow.card_zeros_zero]

/-- The low sides are moved onto one another, or the first onto a stabilisation moved onto the
second. -/
def IsEdge (N N' : SplittingNode M) : Prop :=
  (N'.genus = N.genus ∧ IsFlowMovable 3 N.middle.lowSide N'.middle.lowSide) ∨
    (N'.genus = N.genus + 1 ∧ ∃ V, IsStabilisationSet N.middle.lowSide V ∧
      IsFlowMovable 3 V N'.middle.lowSide)

end SplittingNode

end Canon

end
