/-
Sliced diagrams of coloured braid words.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Published3.Tangle.BraidDiagram

/-!
# The tangle diagram of a braid word

A braid word with coloured strands that all point upwards has the sliced diagram with one crossing
for each letter.  The diagrams `Canon.BraidWord.tangle` and `Published3.braidDiagram` have the same
ends and the same simple tangles, also the same crossings.

## Main results

* `Published3.Links.BraidDiagram.upEnds_topColours`: the ends on the top agree.
* `Published3.Links.BraidDiagram.slicedTangleEquiv_tangle`: the diagrams agree.
-/

universe u v

namespace Published3.Links.BraidDiagram

open Braid

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {n : ℕ}

/-- The simple tangles of a letter agree. -/
private theorem simpleEquiv_letterSlice (c : Fin (n + 1) → κ) (a : Fin n × Bool) :
    simpleEquiv (Canon.BraidWord.letterSlice (Coupon := Coupon) c a) =
      braidLetterTangle (n := n + 1) (fun i => (c i, true)) a := by
  simp only [simpleEquiv, Canon.BraidWord.letterSlice, Canon.BraidWord.upEnds_eq_ofFn]
  rfl

/-- The simple tangles of a braid word agree. -/
theorem map_simpleEquiv_wordSlices (c : Fin (n + 1) → κ) (w : Canon.BraidWord (n + 1)) :
    (Canon.BraidWord.wordSlices (Coupon := Coupon) c w).map simpleEquiv =
      braidTangles (n := n + 1) w fun i => (c i, true) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih => exact congrArg₂ List.cons (simpleEquiv_letterSlice c a) (ih _)

/-- The ends on the top agree: the colours are carried along the strands. -/
theorem upEnds_topColours (c : Fin (n + 1) → κ) (w : Canon.BraidWord (n + 1)) :
    Canon.BraidWord.upEnds (Canon.BraidWord.topColours c w) =
      List.ofFn (braidEnds (BraidGroup.mk (n + 1) (FreeGroup.mk w)) fun i => (c i, true)) := by
  induction w generalizing c with
  | nil =>
    rw [Canon.BraidWord.topColours_nil, Canon.BraidWord.upEnds_eq_ofFn, braidEnds,
      ← FreeGroup.one_eq_mk, map_one, map_one]
    rfl
  | cons a w ih =>
    rw [Canon.BraidWord.topColours_cons, ih, braidEnds, braidEnds, BraidGroup.toPerm_mk_cons]
    rfl

/-- **The diagrams of a braid word agree.**  The sliced diagram of a braid word with upward strands
coloured by `c` on the bottom is its diagram on the row of upward ends with these colours. -/
theorem slicedTangleEquiv_tangle (c : Fin (n + 1) → κ) (w : Canon.BraidWord (n + 1)) :
    (slicedTangleEquiv (Canon.BraidWord.tangle (Coupon := Coupon) c w)).1 =
      (braidDiagram (n := n + 1) (fun k : CouponName Coupon => k.1) (fun k => k.2.1) w
        fun i => (c i, true)).1 :=
  map_simpleEquiv_wordSlices c w

end Published3.Links.BraidDiagram
