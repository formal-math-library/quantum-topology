/-
The sliced diagram of a closed braid word with downward strands.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureSlices
import Canon.Published3.Tangle.BraidClosure

/-!
# The sliced diagram of a closed braid

`Canon.BraidWord.closureSlices` draws the closure of a braid word with downward strands: nested
minima, the letters from the last to the first, and nested maxima.  It is the official
`Published3.closedBraidDiagram` of the reversed word on a row of downward ends.

## Main results

* `Published3.Links.map_closureSlices`: the two diagrams have the same simple tangles.
-/

open Diagram.Layered

namespace Published3.Links

variable {n : ℕ}

/-- The slice of a letter between downward strands, beside the return strands, is the official
simple tangle of this letter beside the dual row. -/
theorem simpleEquiv_closureLetterSlice (a : Fin (n - 1) × Bool) :
    simpleEquiv (Canon.BraidWord.closureLetterSlice n a) =
      Layer.whisker [] (dualEnds (List.replicate n ((), false)))
        (braidLetterTangle (fun _ : Fin n => ((), false)) a) := by
  have h : (n - 2 - (a.1 : ℕ)) = n - (a.1 + 2) := by omega
  have h' : min (a.1 : ℕ) n = a.1 := by omega
  simp [simpleEquiv, elementaryEquiv, Canon.BraidWord.closureLetterSlice, Layer.whisker,
    braidLetterTangle, dualEnds, TangleEnd.flip, h, h']

/-- **The closures agree.**  The slices of the closure of a braid word are the simple tangles of the
official closed diagram of the reversed word, for strands that run downwards. -/
theorem map_closureSlices (w : Canon.BraidWord n) :
    (Canon.BraidWord.closureSlices w).map simpleEquiv =
      (closedBraidDiagram (fun k : CouponName (Canon.SlicedTangle.NoCoupon Unit) => k.1)
        (fun k => k.2.1) w.reverse (fun _ => ((), false)) rfl).1 := by
  have hw : ∀ w : List (Fin (n - 1) × Bool), (w.map (Canon.BraidWord.closureLetterSlice n)).map
      simpleEquiv = (braidTangles w fun _ : Fin n => ((), false)).map
        (Layer.whisker [] (dualEnds (List.replicate n ((), false)))) := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.map_cons, List.map_cons, simpleEquiv_closureLetterSlice, ih]
      rfl
  have h0 : ∀ l : List (SimpleTangle Unit (CouponName (Canon.SlicedTangle.NoCoupon Unit))),
      l.map (Layer.whisker [] []) = l := fun l =>
    (List.map_congr_left fun x _ => by simp [Layer.whisker]).trans l.map_id
  change List.map simpleEquiv (_ ++ (_ ++ _)) =
    ((SlicedTangle.cupsWord (List.ofFn fun _ : Fin n => ((), false))).map (Layer.whisker [] []) ++
      (braidTangles w.reverse fun _ : Fin n => ((), false)).map
        (Layer.whisker [] (dualEnds (List.ofFn fun _ : Fin n => ((), false))))) ++
      (SlicedTangle.capsWord (dualEnds (List.ofFn fun _ : Fin n => ((), false)))).map
        (Layer.whisker [] [])
  rw [List.map_append, List.map_append, map_simpleEquiv_cupsWord, map_simpleEquiv_capsWord, hw, h0,
    h0, List.ofFn_const, List.append_assoc]

end Published3.Links
