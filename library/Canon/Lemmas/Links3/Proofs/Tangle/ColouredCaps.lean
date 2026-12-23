/-
Coloured maxima side by side are the official trivial bottom tangle.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.NestedArcs
import Canon.Lemmas.Links3.Tangle.WordEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PlatClosure
import Canon.Published3.Tangle.StandardDiagrams

/-!
# Coloured maxima side by side

The diagram `Canon.BottomTangleDiagram.colouredCaps` consists of maxima side by side.  It draws the
right ones below the left ones, and the official trivial bottom tangle
`Published3.SlicedTangle.trivialBottom` draws them the other way round.  So the two diagrams differ
by moves that exchange the heights of two elementary tangles side by side, and by no others.

## Main results

* `Published3.Links.ColouredCaps.pairEnds_eq`: the two rows of ends are equal.
* `Published3.Links.ColouredCaps.wordEquivalent_colouredCaps`: the two diagrams.
-/

open Diagram.Layered

namespace Published3.Links.ColouredCaps

variable {κ : Type} {k : ℕ}

/-- The rows of ends below the two diagrams are equal. -/
theorem pairEnds_eq (c : Fin k → κ) :
    Canon.BottomTangleDiagram.pairEnds c = bottomEnds (List.ofFn c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Canon.BottomTangleDiagram.pairEnds, ih, List.ofFn_succ]
    rfl

/-- The move that exchanges the heights of two elementary tangles side by side. -/
def IsExchange (M M' : List (SimpleTangle κ (CouponName (Canon.SlicedTangle.NoCoupon κ)))) :
    Prop :=
  ∃ (g h : ElementaryTangle κ (CouponName (Canon.SlicedTangle.NoCoupon κ)))
    (m : List (TangleEnd κ)),
    M = [([], g, m ++ h.bottom fun k => k.1), ((g.top fun k => k.2.1) ++ m, h, [])] ∧
    M' = [((g.bottom fun k => k.1) ++ m, h, []), ([], g, m ++ h.top fun k => k.2.1)]

/-- **Maxima side by side are the official trivial bottom tangle**, up to the heights of the
maxima. -/
theorem wordEquivalent_colouredCaps (c : Fin k → κ) :
    WordEquivalent IsExchange (fun k => k.1) (fun k => k.2.1) (bottomEnds (List.ofFn c))
      (SlicedTangle.trivialBottom (bot := fun k : CouponName (Canon.SlicedTangle.NoCoupon κ) => k.1)
        (top := fun k => k.2.1) (List.ofFn c)).1
      ((Canon.BottomTangleDiagram.colouredCaps c).map simpleEquiv) [] := by
  induction k with
  | zero => exact .refl rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    let T (l : List κ) := SlicedTangle.trivialBottom
      (bot := fun k : CouponName (Canon.SlicedTangle.NoCoupon κ) => k.1) (top := fun k => k.2.1) l
    let s : List (TangleEnd κ) := [(c 0, false), (c 0, true)]
    have h1 := WordEquivalent.interchange (R := IsExchange) (fun g h m => ⟨g, h, m, rfl, rfl⟩)
      (s := s) (w := [([], .cap (c 0, true), [])]) (t := []) ⟨rfl, rfl⟩
      (T (List.ofFn fun i => c i.succ)).2
    have h2 := ((ih fun i => c i.succ).whisker s []).append (t := s)
      (WordEquivalent.refl (w := [([], .cap (c 0, true), [])]) (t := []) ⟨rfl, rfl⟩)
    have h3 : (Canon.BottomTangleDiagram.colouredCaps c).map simpleEquiv =
        ((Canon.BottomTangleDiagram.colouredCaps fun i => c i.succ).map simpleEquiv).map
          (Layer.whisker s []) ++ [([], .cap (c 0, true), [])] := by
      rw [Canon.BottomTangleDiagram.colouredCaps, List.map_append, List.map_map, List.map_map]
      rfl
    rw [h3]
    rw [List.append_nil] at h2
    exact WordEquivalent.trans h1 h2

end Published3.Links.ColouredCaps
