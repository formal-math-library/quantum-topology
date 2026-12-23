import Canon.Lemmas.Links3.Proofs.Tangle.BraidDiagram
import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Published3.Tangle.Closure

/-!
# The partial closure of a braid

A coloured braid closed up on the right except for its first strand is a tangle with one end below
and one end above. The diagram `Canon.BraidWord.cutClosure` is the official partial right closure of
the diagram of the braid word.

## Main results

* `Published3.Links.BraidDiagram.slicedTangleEquiv_cutClosure`
-/

universe u v

namespace Published3.Links.BraidDiagram

open Braid Diagram.Layered

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {n : ℕ}

/-- **The partial closures of a braid agree.** The braid closed up except for its first strand is
the official partial closure of its diagram at all the other strands, for colours that agree on the
bottom and the top. -/
theorem slicedTangleEquiv_cutClosure (c : Fin (n + 1) → κ) (w : Canon.BraidWord (n + 1))
    (h : Canon.BraidWord.topColours c w = c) :
    slicedTangleEquiv (Canon.BraidWord.cutClosure (Coupon := Coupon) c w h) =
      SlicedTangle.partialRightClosure (s := [(c 0, true)]) (t := [(c 0, true)])
        (List.ofFn fun i => (Fin.tail c i, true))
        ((braidDiagram (n := n + 1) (fun k : CouponName Coupon => k.1) (fun k => k.2.1) w
          fun i => (c i, true)).copy List.ofFn_succ (by
            rw [← upEnds_topColours, h, Canon.BraidWord.upEnds_eq_ofFn]
            exact List.ofFn_succ)) := by
  refine Subtype.ext ?_
  change List.map simpleEquiv (_ ++ (_ ++ _)) =
    ((SlicedTangle.cupsWord (List.ofFn fun i => (Fin.tail c i, true))).map
      (Layer.whisker [(c 0, true)] []) ++
      (braidTangles (n := n + 1) w fun i => (c i, true)).map
        (Layer.whisker [] (dualEnds (List.ofFn fun i => (Fin.tail c i, true))))) ++
      (SlicedTangle.capsWord (dualEnds (List.ofFn fun i => (Fin.tail c i, true)))).map
        (Layer.whisker [(c 0, true)] [])
  rw [← map_simpleEquiv_wordSlices, ← map_simpleEquiv_cupsWord, ← map_simpleEquiv_capsWord,
    ← Canon.BraidWord.upEnds_eq_ofFn]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

end Published3.Links.BraidDiagram
