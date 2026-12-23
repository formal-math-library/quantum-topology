/-
Isotopies of lists of slices inside longer lists.
-/
import Canon.PlanarAlgebra.Operations

/-!
# Isotopies of lists of slices in context

Isotopic lists of slices stay isotopic between two fixed lists of slices; a zigzag inside a valid
list may be removed; and a slice on the right of a block of slices that starts at the far left
may be moved from below the block to above it.
-/

universe u

namespace PlanarAlgebraB

section Isotopy

variable {L : ℕ → Type u}

/-- Isotopic lists of slices stay isotopic below a list of slices. -/
theorem IsotopicB.append_left {s : Bool} {n a b : ℕ} {u w w' : List (Slice L)}
    (hu : Valid s n u a) (h : IsotopicB s a b w w') : IsotopicB s n b (u ++ w) (u ++ w') := by
  induction h with
  | rel x y h =>
    exact Relation.EqvGen.rel _ _ ⟨hu.append h.1, hu.append h.2.1, h.2.2.append_left u⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Isotopic lists of slices stay isotopic above a list of slices. -/
theorem IsotopicB.append_right {s : Bool} {a b m : ℕ} {v w w' : List (Slice L)}
    (h : IsotopicB s a b w w') (hv : Valid s b v m) : IsotopicB s a m (w ++ v) (w' ++ v) := by
  induction h with
  | rel x y h =>
    exact Relation.EqvGen.rel _ _ ⟨h.1.append hv, h.2.1.append hv, h.2.2.append_right v⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A zigzag does not change the number of end points: if it is valid from `c` to `c'` end
points, then so is the empty list. -/
theorem Snake.valid {s : Bool} {c c' : ℕ} {l : List (Slice L)} (h : Snake l)
    (hl : Valid s c l c') : Valid s c ([] : List (Slice L)) c' := by
  obtain ⟨i, rfl | rfl⟩ := h
  · obtain ⟨h₁, h₂, h₃⟩ := hl
    have h₁' : i ≤ c := h₁
    have h₃' : c - 0 + 2 - 2 + 0 = c' := h₃
    show c = c'
    omega
  · obtain ⟨h₁, h₂, h₃⟩ := hl
    have h₁' : i + 1 ≤ c := h₁
    have h₃' : c - 0 + 2 - 2 + 0 = c' := h₃
    show c = c'
    omega

/-- A zigzag inside a valid list of slices may be removed. -/
theorem IsotopicB.of_snake {s : Bool} {a b : ℕ} {u v l : List (Slice L)} (h : Snake l)
    (hw : Valid s a (u ++ l ++ v) b) : IsotopicB s a b (u ++ l ++ v) (u ++ v) := by
  have hv : Valid s a (u ++ [] ++ v) b := hw.context fun _ _ => h.valid
  rw [List.append_nil] at hv
  exact Relation.EqvGen.rel _ _ ⟨hw, hv, u, v, l, [], rfl, by rw [List.append_nil],
    Or.inl ⟨h, rfl⟩⟩

/-- A list of slices moved by no string is the list. -/
theorem map_shift_zero (w : List (Slice L)) : w.map (Slice.shift 0) = w := by
  rw [List.map_congr_left (g := id) fun g _ => ?_, List.map_id]
  rcases g with ⟨i, t⟩
  show (0 + i, t) = (i, t)
  rw [Nat.zero_add]

/-- A cup on the right of a block of slices may be moved from below the block to above it. -/
theorem IsotopicB.block_cup {s : Bool} {c : ℕ} {t : List (Slice L)} (ht : Valid s c t c)
    (d : ℕ) : IsotopicB s (c + d + 2) (c + d + 2) (t ++ [Slice.cup (c + d), Slice.cap (c + d)])
      (Slice.cup (c + d) :: (t ++ [Slice.cap (c + d)])) := by
  have hv : Valid s (c + d + 2) ([] ++ (t.map (Slice.shift 0) ++ [(0 + c + d, Sum.inl false)]) ++
      [Slice.cap (c + d)]) (c + d + 2) := by
    rw [map_shift_zero, Nat.zero_add, List.nil_append, List.append_assoc]
    exact (ht.add_right (d + 2)).append (valid_cup_cap s (Nat.le_refl _))
  have h := IsotopicB.block_up t 0 d (Sum.inl false) ht [] [Slice.cap (c + d)] hv
  rw [map_shift_zero, Nat.zero_add, List.nil_append, List.nil_append, List.append_assoc] at h
  exact h

/-- A slice on the right of a block of slices that starts at the far left may be moved from
below the block to above it. -/
theorem IsotopicB.block_up_zero {s s' : Bool} {a b c : ℕ} {t : List (Slice L)}
    (ht : Valid s' c t c) (d : ℕ) (κ : Bool ⊕ Sigma L) (u v : List (Slice L))
    (hw : Valid s a (u ++ (t ++ [(c + d, κ)]) ++ v) b) :
    IsotopicB s a b (u ++ (t ++ [(c + d, κ)]) ++ v) (u ++ ((c + d, κ) :: t) ++ v) := by
  have h := IsotopicB.block_up t 0 d κ ht u v (by rwa [map_shift_zero, Nat.zero_add])
  rwa [map_shift_zero, Nat.zero_add] at h

end Isotopy

end PlanarAlgebraB
