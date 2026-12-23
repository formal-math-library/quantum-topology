/-
Surgery on a knot of infinite order carries classes over the integers alike at all sides.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteGenus
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSides
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CarriedElements
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.FreeSides
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.IntegralClasses

/-!
# Classes over the integers and knots of infinite order

A class of the manifold after surgery on a knot goes to a class of the manifold at a side below the
tube of the knot.  For a knot of infinite order this does not depend on the side.

## Main result

* `RefinedNotions.SignedNaturality.goesTo_core`: the statement.
-/

open FloerAnalysis FurtherTheory.FloerNaturality StatementNotions.SignedFloerLimit
open GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Topology

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ENNReal))] {X X₀ : BasedThreeManifold}
  {C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube C} (E : DualTube X X₀ T)
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {a : integralClasses.Class k}
  {c : integralClasses.Class s} {W W' : BasedSide X}

/-- **The surgery on a knot of infinite order** carries classes over the integers alike at all sides
below the tube. -/
theorem goesTo_core (hC : HasInfiniteCore C) (hw : X.basepoint ∉ T.closedTube)
    (hW : IsTubeSide T W) (hW' : IsTubeSide T W') (h : integralClasses.GoesTo E W a c) :
    integralClasses.GoesTo E W' a c := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  have hf : ∀ x, levelFn T x = 0 → (fun y => -q y) =ᶠ[𝓝 x] fun y => 1 - levelFn T y := fun x hx =>
    (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _)
  exact goesTo_of_eqvGen (hof := surjective_of_isAbsoluteFor hasAbsoluteClass)
    (hR := fun h => h.chern.isPureExchange.lower_eq) hasStructures_integralClasses hf hw
    (.inr fun t n => hC.genus_pos n.diagram)
    (fun hW hi hg => ⟨.inr (isFreeExchange_of_isCarriedSide E hf hw hC hW hi hg), rfl, rfl⟩)
    (hW.eqvGen_isTubeStep hw hq hq0 hqT hW') (hW.isBelow hw hq hq0 hqT)
    (hW'.isBelow hw hq hq0 hqT) h

end RefinedNotions.SignedNaturality

