import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CloseEnds
import Canon.Published3.Tangle.Closure

/-!
# The first strand of a sliced diagram closed up

The word `Canon.SlicedTangle.closeFirst` is that of the official partial left closure of a diagram
at its first strand.

## Main results

* `Published3.Links.slicedTangleEquiv_closeFirst`
-/

open Diagram.Layered

namespace Published3.Links

variable {κ : Type} {a : TangleEnd κ} {s : List (TangleEnd κ)}

/-- **The first strand closed up.**  A diagram with its first strand closed up on the left is the
official partial left closure at this strand. -/
theorem slicedTangleEquiv_closeFirst
    (T : Canon.SlicedTangle κ (Canon.SlicedTangle.NoCoupon κ) (a :: s) (a :: s)) :
    slicedTangleEquiv ⟨Canon.SlicedTangle.closeFirst a s T.slices,
        Canon.SlicedTangle.isPath_closeFirst T.isPath⟩ =
      SlicedTangle.partialLeftClosure (s := s) (t := s) [a] (slicedTangleEquiv T) := by
  refine Subtype.ext ?_
  change List.map simpleEquiv (_ :: (_ ++ [_])) =
    ((SlicedTangle.cupsWord (dualEnds [a])).map (Layer.whisker [] s) ++
      (T.slices.map simpleEquiv).map (Layer.whisker (dualEnds [a]) [])) ++
        (SlicedTangle.capsWord [a]).map (Layer.whisker [] s)
  simp [simpleEquiv, elementaryEquiv, SlicedTangle.cupsWord, SlicedTangle.capsWord, dualEnds,
    Layer.whisker, Function.comp_def, Canon.SlicedTangle.Slice.whisker]
  exact ⟨rfl, fun _ _ => rfl⟩

end Published3.Links
