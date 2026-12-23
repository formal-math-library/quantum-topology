/-
Change of labels and the operations on tangles.
-/
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.PlanarAlgebra.Operations

/-!
# Change of labels and the operations on tangles

Changing labels commutes with adding a string, with the two closings and keeps the tangles
`E i` and the boxes; closing the first string commutes with adding a string on the right.
-/

namespace PlanarAlgebraB.TangleB

universe u v

variable {L : ℕ → Type u} {L' : ℕ → Type v} {s : Bool} {k : ℕ}

/-- Changing the label of a box. -/
theorem relabel_box (f : ∀ k, L k → L' k) (x : L k) :
    relabel f (box x) = box (f k x) :=
  rfl

/-- Changing labels keeps the tangles `E i`. -/
theorem relabel_jonesE (f : ∀ k, L k → L' k) (i : ℕ) :
    relabel f (jonesE k i : TangleB L s k k) = jonesE k i := by
  unfold jonesE
  split <;> rfl

/-- Changing labels commutes with adding a string on the right. -/
theorem relabel_addStrand (f : ∀ k, L k → L' k) {a b : ℕ} (T : TangleB L s a b) :
    relabel f T.addStrand = (relabel f T).addStrand := by
  obtain ⟨w, hw⟩ := T
  rfl

/-- A slice moved to the right and then relabelled. -/
theorem map_shift_relabel (f : ∀ k, L k → L' k) (p : ℕ) (w : List (Slice L)) :
    (w.map (Slice.shift p)).map (Slice.relabel f) =
      (w.map (Slice.relabel f)).map (Slice.shift p) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨i, c | x⟩ <;> rfl

/-- Changing labels commutes with closing the last string. -/
theorem relabel_closeRight (f : ∀ k, L k → L' k) {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    relabel f T.closeRight = (relabel f T).closeRight := by
  obtain ⟨w⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show (Slice.cap a :: (w.1 ++ [Slice.cup b])).map (Slice.relabel f) =
    Slice.cap a :: (w.1.map (Slice.relabel f) ++ [Slice.cup b])
  simp [Slice.relabel_cap, Slice.relabel_cup]

/-- Changing labels commutes with closing the first string behind a new one. -/
theorem relabel_capLeft (f : ∀ k, L k → L' k) {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    relabel f T.capLeft = (relabel f T).capLeft := by
  obtain ⟨w⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show (Slice.cap 1 :: (w.1.map (Slice.shift 2) ++ [Slice.cup 1])).map (Slice.relabel f) =
    Slice.cap 1 :: ((w.1.map (Slice.relabel f)).map (Slice.shift 2) ++ [Slice.cup 1])
  rw [List.map_cons, List.map_append, map_shift_relabel]
  rfl

/-- Closing the first string commutes with adding a string on the right. -/
theorem capLeft_addStrand {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    T.addStrand.capLeft = T.capLeft.addStrand := by
  obtain ⟨w, hw⟩ := T
  rfl

end PlanarAlgebraB.TangleB
