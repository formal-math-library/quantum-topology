/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Fits

/-!
# Parts of a sliced diagram

The pieces of a sliced diagram are those of its lower and its upper part, and vertical strands next
to some slices do not change the pieces that end at these slices.

## Main definitions

* `WFoamB.SKTG.Sliced.whisk`: slices with further vertical strands on both sides.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

theorem row_append (L : List Foot) (V W : List (SimpleTangle I ℕ × ℕ)) :
    row L (V ++ W) = row (row L V) W :=
  List.foldl_append

theorem pieces_append (L : List Foot) (V W : List (SimpleTangle I ℕ × ℕ)) :
    pieces L (V ++ W) = pieces L V ++ pieces (row L V) W := by
  induction V generalizing L with
  | nil => rfl
  | cons l V ih =>
    rw [List.cons_append, pieces, ih, pieces, List.append_assoc]
    rfl

theorem signs_append (V W : List (SimpleTangle I ℕ × ℕ)) : signs (V ++ W) = signs V ++ signs W :=
  List.filterMap_append

theorem minima_append (V W : List (SimpleTangle I ℕ × ℕ)) :
    minima (V ++ W) = minima V ++ minima W :=
  List.filterMap_append

/-- The upper part of a sliced diagram fits onto the pieces that come out of its lower part. -/
theorem Fits.append {V : List (SimpleTangle I ℕ × ℕ)} (h : Fits L (V ++ W)) : Fits (row L V) W := by
  induction V generalizing L with
  | nil => exact h
  | cons l V ih => exact ih h.tail

theorem Fits.left {V : List (SimpleTangle I ℕ × ℕ)} (h : Fits L (V ++ W)) : Fits L V := by
  induction V generalizing L with
  | nil => exact .nil L
  | cons l V ih =>
    cases h with
    | node h hW => exact .node h (ih hW)
    | cap h hab hW => exact .cap h hab (ih hW)
    | cup h hW => exact .cup h (ih hW)
    | cross h ha hb hW => exact .cross h ha hb (ih hW)

/-- Numbered simple tangles with further vertical strands on both sides. -/
def whisk (p q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    List (SimpleTangle I ℕ × ℕ) :=
  M.map (Prod.map (Layer.whisker p q) id)

theorem names_whisk (p q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    (whisk p q M).map Prod.snd = M.map Prod.snd := by
  rw [whisk, List.map_map]
  rfl

/-- The pieces at slices with further vertical strands. -/
theorem row_whisk {P : List Foot} {p : List (TangleEnd I)} (h : P.length = p.length) (L : List Foot)
    (q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    row (P ++ L) (whisk p q M) = P ++ row L M ∧ pieces (P ++ L) (whisk p q M) = pieces L M := by
  have h1 : ∀ (L : List Foot) (l : SimpleTangle I ℕ × ℕ),
      next (P ++ L) (Prod.map (Layer.whisker p q) id l) = P ++ next L l := fun L l => by
    simp [next, Layer.whisker, ← h, List.take_length_add_append, List.drop_length_add_append]
  induction M generalizing L with
  | nil => exact ⟨rfl, rfl⟩
  | cons l M ih =>
    obtain ⟨h2, h3⟩ := ih (next L l)
    rw [whisk, List.map_cons, ← whisk, row, List.foldl_cons, h1, ← row, h2, pieces, h1, h3]
    refine ⟨rfl, ?_⟩
    simp [pieces, Layer.whisker, ← h, List.drop_length_add_append]

theorem coloured_whisk (p q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    (whisk p q M).flatMap coloured = M.flatMap coloured := by
  rw [whisk, List.flatMap_map]
  rfl

theorem signs_whisk (p q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    signs (whisk p q M) = signs M := by
  rw [signs, whisk, List.filterMap_map]
  rfl

theorem minima_whisk (p q : List (TangleEnd I)) (M : List (SimpleTangle I ℕ × ℕ)) :
    minima (whisk p q M) = minima M := by
  rw [minima, whisk, List.filterMap_map]
  rfl

end WFoamB.SKTG.Sliced
