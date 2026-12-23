/-
The values of a two-handle at the sides below its tube.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeSides
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassChains
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialClasses

/-!
# Values at the sides below a tube

The second diagram of a two-handle turned around has its side below the tube.  Over the field with
two elements the two-handle has the same values at all such sides, if one of the two manifolds has
no Heegaard splitting of genus zero.

## Main results

* `RefinedNotions.exists_isTubeSide_turned`: the side of the second diagram.
* `RefinedNotions.goesTo_of_isTubeSide`: all sides below a tube have the same values.
-/

open FurtherTheory.FloerNaturality FloerAnalysis StatementNotions
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube C}
  {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}

/-- The side of the second diagram of a two-handle turned around lies below the tube. -/
theorem exists_isTubeSide_turned {Z : BasedCobordism X X₀}
    {c : X.carrier × unitInterval → Z.bordism.carrier} {h : Z.IsTwoHandle T c}
    {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
    (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path) :
    ∃ V : BasedSide X, n.side = turnedSide V ∧ IsTubeSide T V := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  exact ⟨⟨n.side.carrier, n.side.exists_isSplittingSet, n.side.mem_frontier⟩, rfl, _, fun x hx =>
    (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _),
      isBelow_turned σ rfl hq hq0 hqT⟩

/-- **All sides below a tube** have the same values, if one of the two manifolds has no Heegaard
splitting of genus zero. -/
theorem goesTo_of_isTubeSide {E : DualTube X X₀ T} {W W' : BasedSide X}
    {a : FloerLimit (reversed X₀) .hat k} {c : FloerLimit (reversed X) .hat s}
    (hw : X.basepoint ∉ T.closedTube)
    (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
      ∀ t, ∀ n : FloerVertex (reversed X) .hat t, 0 < n.diagram.genus)
    (hW : IsTubeSide T W) (hW' : IsTubeSide T W') (h : hatClasses.GoesTo E W a c) :
    hatClasses.GoesTo E W' a c := by
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction T
  exact ClassTheory.GoesTo.of_eqvGen (fun x hx => (hq0 x hx).mono fun y hy =>
    (congrArg (-·) hy).trans (neg_sub _ _)) hw hpos (IsTubeSide.eqvGen_isTubeStep hw hq hq0 hqT hW
      hW') (hW.isBelow hw hq hq0 hqT) h (hW'.isBelow hw hq hq0 hqT)

end RefinedNotions
