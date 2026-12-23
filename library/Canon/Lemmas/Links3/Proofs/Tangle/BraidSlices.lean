/-
The sliced diagrams of braid words, read from the top and from the bottom.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Published3.Tangle.BraidDiagram

/-!
# Sliced diagrams of braid words

`Canon.SlicedTangle.braidSlices` draws the first letter of a braid word on top, and the official
`Published3.braidDiagram` draws it at the bottom.  So the diagram of a word of the one kind is the
diagram of the reversed word of the other, with the same crossings and the same rows of ends.

## Main results

* `Published3.Links.BraidSlices.map_crossingAt`: the simple tangle of a letter.
* `Published3.Links.BraidSlices.braidEnds_eq`: the row of ends above a braid.
* `Published3.Links.BraidSlices.map_braidSlices`: the diagram of a braid word.
-/

open Diagram.Layered Braid

namespace Published3.Links.BraidSlices

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {n : ℕ}

/-- Exchanging two neighbours after a row of others. -/
theorem swapAt_append {α : Type*} (l r : List α) (a b : α) :
    Canon.SlicedTangle.swapAt (l ++ [a, b] ++ r) l.length = l ++ [b, a] ++ r := by
  have h := Canon.SlicedTangle.swapAt_append_left l (a :: b :: r) 0
  simpa [Canon.SlicedTangle.swapAt] using h

/-- The row of ends above a letter is the row below it, permuted by the transposition of the two
strands that cross. -/
theorem swapAt_ofFn {α : Type*} (s : Fin n → α) (i : Fin (n - 1)) :
    Canon.SlicedTangle.swapAt (List.ofFn s) i = List.ofFn (s ∘ BraidGroup.adjSwap n i) := by
  have h : ((List.ofFn s).take i).length = i := by simp; omega
  rw [ofFn_comp_adjSwap, ← swapAt_append, ← ofFn_eq_take_append, h]

/-- **Letters.**  The slice of a letter of a braid word on a row of ends is the official simple
tangle of this letter. -/
theorem map_crossingAt (s : Fin n → TangleEnd κ) (a : Fin (n - 1) × Bool) :
    (Canon.SlicedTangle.crossingAt (Coupon := Coupon) (List.ofFn s) a.1 a.2).map simpleEquiv =
      [braidLetterTangle s a] := by
  have h : ((List.ofFn s).take a.1).length = a.1 := by simp; omega
  have h' := Canon.SlicedTangle.crossingAt_append_left (Coupon := Coupon) ((List.ofFn s).take a.1)
    (s ⟨a.1, by omega⟩ :: s ⟨a.1 + 1, by omega⟩ :: (List.ofFn s).drop (a.1 + 2)) 0 a.2
  have hs := ofFn_eq_take_append s a.1
  rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hs
  rw [← hs, h, add_zero] at h'
  rw [h']
  simp [Canon.SlicedTangle.crossingAt, Canon.SlicedTangle.Slice.whisker, simpleEquiv,
    elementaryEquiv, braidLetterTangle]

/-- The permutation of a braid word whose last letter is split off. -/
theorem toPerm_mk_append (w : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool) :
    BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk (w ++ [a]))) =
      BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) * BraidGroup.adjSwap n a.1 := by
  induction w with
  | nil => simp [BraidGroup.toPerm_mk_cons, ← FreeGroup.one_eq_mk]
  | cons b w ih =>
    rw [List.cons_append, BraidGroup.toPerm_mk_cons, ih, BraidGroup.toPerm_mk_cons, mul_assoc]

/-- **Ends.**  The row of ends above a braid word drawn from the top is the official row of ends
above the braid of the reversed word. -/
theorem braidEnds_eq (s : Fin n → TangleEnd κ) (w : Canon.BraidWord n) :
    Canon.SlicedTangle.braidEnds (List.ofFn s) w =
      List.ofFn (braidEnds (BraidGroup.mk n (FreeGroup.mk w.reverse)) s) := by
  induction w with
  | nil => simp [Canon.SlicedTangle.braidEnds, braidEnds, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [Canon.SlicedTangle.braidEnds, ih, swapAt_ofFn, List.reverse_cons, braidEnds, braidEnds,
      toPerm_mk_append, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- The simple tangles of a braid word whose last letter is split off. -/
theorem braidTangles_append {K : Type*} (w : List (Fin (n - 1) × Bool)) (a : Fin (n - 1) × Bool)
    (s : Fin n → TangleEnd κ) :
    braidTangles (K := K) (w ++ [a]) s = braidTangles w s ++
      [braidLetterTangle (braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s) a] := by
  induction w generalizing s with
  | nil => simp [braidTangles, braidEnds, ← FreeGroup.one_eq_mk]
  | cons b w ih =>
    rw [List.cons_append, braidTangles, ih, braidTangles, List.cons_append, braidEnds, braidEnds,
      BraidGroup.toPerm_mk_cons, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- **Diagrams of braid words.**  The slices of a braid word drawn from the top are the simple
tangles of the official diagram of the reversed word. -/
theorem map_braidSlices (s : Fin n → TangleEnd κ) (w : Canon.BraidWord n) :
    (Canon.SlicedTangle.braidSlices (Coupon := Coupon) (List.ofFn s) w).map simpleEquiv =
      (braidDiagram (fun k : CouponName Coupon => k.1) (fun k => k.2.1) w.reverse s).1 := by
  change _ = braidTangles w.reverse s
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Canon.SlicedTangle.braidSlices, List.map_append, ih, braidEnds_eq, map_crossingAt,
      List.reverse_cons, braidTangles_append]

end Published3.Links.BraidSlices
