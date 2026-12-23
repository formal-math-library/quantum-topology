import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Published3.Tangle.Closure

/-!
# Closures of sliced diagrams

The words `Canon.SlicedTangle.leftClosure` and `Canon.SlicedTangle.rightClosure` are those of the
closures `Published3.SlicedTangle.leftClosure` and `Published3.SlicedTangle.rightClosure`.
-/

open Diagram.Layered

namespace Published3.Links

/-- No strands beside the simple tangles of a word. -/
private theorem map_whisker_nil {I K : Type*} (w : List (SimpleTangle I K)) :
    w.map (Layer.whisker [] []) = w :=
  (List.map_congr_left fun l _ => by simp [Layer.whisker]).trans (List.map_id w)

variable {I : Type} {s : List (TangleEnd I)}
  (T : Canon.SlicedTangle I (Canon.SlicedTangle.NoCoupon I) s s)

/-- Vertical strands beside the simple tangles of a diagram. -/
private theorem map_simpleEquiv_whisker (p q : List (TangleEnd I)) :
    (T.slices.map (Canon.SlicedTangle.Slice.whisker · p q)).map simpleEquiv =
      (T.slices.map simpleEquiv).map (Layer.whisker p q) := by
  simp only [List.map_map]
  rfl

/-- **The left closure** of a diagram is the same. -/
theorem map_leftClosure : (Canon.SlicedTangle.leftClosure s T.slices).map simpleEquiv =
    (slicedTangleEquiv T).leftClosure.1 := by
  have hd : Canon.SlicedTangle.dualEnds s = dualEnds s := rfl
  change _ = ((SlicedTangle.cupsWord (dualEnds s)).map (Layer.whisker [] []) ++
    (T.slices.map simpleEquiv).map (Layer.whisker (dualEnds s) [])) ++
      (SlicedTangle.capsWord s).map (Layer.whisker [] [])
  rw [Canon.SlicedTangle.leftClosure, hd, List.map_append, List.map_append,
    map_simpleEquiv_cupsWord, map_simpleEquiv_whisker, map_simpleEquiv_capsWord, dualEnds_dualEnds,
    map_whisker_nil, map_whisker_nil, List.append_assoc]

/-- **The right closure** of a diagram is the same. -/
theorem map_rightClosure : (Canon.SlicedTangle.rightClosure s T.slices).map simpleEquiv =
    (slicedTangleEquiv T).rightClosure.1 := by
  have hd : Canon.SlicedTangle.dualEnds s = dualEnds s := rfl
  change _ = ((SlicedTangle.cupsWord s).map (Layer.whisker [] []) ++
    (T.slices.map simpleEquiv).map (Layer.whisker [] (dualEnds s))) ++
      (SlicedTangle.capsWord (dualEnds s)).map (Layer.whisker [] [])
  rw [Canon.SlicedTangle.rightClosure, hd, List.map_append, List.map_append,
    map_simpleEquiv_cupsWord, map_simpleEquiv_whisker, map_simpleEquiv_capsWord, map_whisker_nil,
    map_whisker_nil, List.append_assoc]

end Published3.Links
