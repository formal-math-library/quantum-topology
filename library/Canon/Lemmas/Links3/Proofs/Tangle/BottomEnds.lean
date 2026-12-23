/-
The ends of bottom tangles and the curls on their components: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Published3.Tangle.StandardDiagrams

/-!
# The ends of bottom tangles and curls on their components

The ends of a bottom tangle with `n` components of one colour are the same, for every `n`.  The curl
on the right one of two neighbouring ends is the official curl of a strand that runs upwards, with a
vertical strand on its left, for both signs.
-/

namespace Published3.Links.BottomEnds

/-- The ends of a bottom tangle with `n` components are the same. -/
theorem bottomEnds_eq (n : ℕ) :
    Canon.BottomTangleDiagram.bottomEnds n = bottomEnds (List.replicate n ()) := by
  simp [bottomEnds, List.flatMap_def]

/-- The curl on the right one of two neighbouring ends is the curl of the strand that runs upwards
there. -/
theorem slicedTangleEquiv_curl (pos : Bool) :
    slicedTangleEquiv (Canon.BottomTangleDiagram.curl pos) =
      (SlicedTangle.curl ((), true) pos).whiskerLeft [((), false)] :=
  rfl

end Published3.Links.BottomEnds
