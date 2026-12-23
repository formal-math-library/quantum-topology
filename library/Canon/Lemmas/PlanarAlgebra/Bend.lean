/-
Isotopies of lists of slices: a zigzag through a whole list, at the far right or the far left.
-/
import Canon.Lemmas.PlanarAlgebra.Isotopy
import Canon.Lemmas.PlanarAlgebra.AnnularOps

/-!
# Zigzags around a list of slices

An end point of a tangle may be led around a side of the rectangle, from the top edge to the
bottom edge or back.  Leading it around and back is a zigzag with the whole tangle between its
cap and its cup; moving the tangle out of the zigzag, slice by slice, removes it.  This file
proves the four isotopies of lists of slices, two on the right side and two on the left side.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- A slice on the right of a block of slices that starts at the far left may be moved from
below the block to above it, whatever the numbers of end points of the block are. -/
theorem IsotopicB.block_up_left {s s' : Bool} {a b a' b' : ℕ} {t : List (Slice L)}
    (ht : Valid s' a' t b') (d : ℕ) (κ : Bool ⊕ Sigma L) (u v : List (Slice L))
    (hw : Valid s a (u ++ (t ++ [(b' + d, κ)]) ++ v) b) :
    IsotopicB s a b (u ++ (t ++ [(b' + d, κ)]) ++ v) (u ++ ((a' + d, κ) :: t) ++ v) := by
  have h := IsotopicB.block_up t 0 d κ ht u v (by rwa [map_shift_zero, Nat.zero_add])
  rwa [map_shift_zero, Nat.zero_add, Nat.zero_add] at h

/-- A cap at the far right above a list of slices, and below the list a cup that joins the
right leg of the cap to the next string: when the left leg of the cap is the last string that
enters the list, the whole is isotopic to the list. -/
theorem IsotopicB.cap_append_cup {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s (a + 1) w b) :
    IsotopicB s (a + 1) b (Slice.cap a :: (w ++ [Slice.cup b])) w := by
  have hv' : Valid s (a + 1) ([Slice.cap a] ++ (w ++ [(b + 0, Sum.inl false)]) ++ []) b := by
    rw [List.append_nil]
    exact ⟨Nat.le_succ a, (hw.add_right 2).append ⟨Nat.le_refl (b + 2), rfl⟩⟩
  have h₁ := IsotopicB.block_up_left hw 0 (Sum.inl false) [Slice.cap a] [] hv'
  have hv₁ : Valid s (a + 1) ([] ++ [Slice.cap a, Slice.cup (a + 1)] ++ w) b := by
    have := (IsotopicB.valid_iff h₁).1 hv'
    rw [List.append_nil] at this
    exact this
  have h₂ := IsotopicB.of_snake ⟨a, Or.inl rfl⟩ hv₁
  rw [List.append_nil, List.append_nil] at h₁
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A cap at the far right above a list of slices, and below the list a cup that joins the
left leg of the cap to the last string that leaves the list: the whole is isotopic to the
list. -/
theorem IsotopicB.cap_append_cup_last {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w (b + 1)) :
    IsotopicB s a (b + 1) (Slice.cap a :: (w ++ [Slice.cup b])) w := by
  have hv₀ : Valid s a (w ++ [Slice.cap (b + 1), Slice.cup b] ++ []) (b + 1) := by
    rw [List.append_nil]
    refine hw.append ⟨Nat.le_refl _, ?_, ?_⟩
    · show b + 2 ≤ b + 1 - 0 + 2
      omega
    · show b + 1 - 0 + 2 - 2 + 0 = b + 1
      omega
  have hv' : Valid s a ([] ++ (w ++ [(b + 1 + 0, Sum.inl true)]) ++ [Slice.cup b]) (b + 1) := by
    rw [List.nil_append, List.append_assoc]
    rw [List.append_nil] at hv₀
    exact hv₀
  have h₁ := IsotopicB.block_up_left hw 0 (Sum.inl true) [] [Slice.cup b] hv'
  have h₂ := IsotopicB.of_snake ⟨b, Or.inr rfl⟩ hv₀
  rw [List.nil_append, List.nil_append, List.append_assoc] at h₁
  rw [List.append_nil, List.append_nil] at h₂
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂

/-- Moving a list of slices one string to the right twice moves it two strings. -/
theorem map_shift_one_map_shift_one (w : List (Slice L)) :
    (w.map (Slice.shift 1)).map (Slice.shift 1) = w.map (Slice.shift 2) := by
  rw [List.map_map]
  exact List.map_congr_left fun g _ => Slice.shift_shift 1 1 g

/-- A cap behind the first string above a list of slices moved two strings to the right, and
below the list a cup that joins the first string to the left leg of the cap: when the right leg
of the cap is the first string that enters the list, the whole is isotopic to the list. -/
theorem IsotopicB.cap_shift_cup {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s (a + 1) w b) :
    IsotopicB s (a + 1) b
      (Slice.cap 1 :: ((w.map (Slice.shift 1)).map (Slice.shift 1) ++ [Slice.cup 0])) w := by
  have hv₀ : Valid s (a + 1) ([] ++ [Slice.cap (0 + 1), Slice.cup 0] ++ w) b := by
    refine ⟨Nat.le_add_left 1 a, ?_, ?_⟩
    · show 0 + 2 ≤ a + 1 - 0 + 2
      omega
    · have e : a + 1 - 0 + 2 - 2 + 0 = a + 1 := by omega
      show Valid s (a + 1 - 0 + 2 - 2 + 0) w b
      rw [e]
      exact hw
  have hv' : Valid s (a + 1)
      ([Slice.cap 1] ++ (Slice.cup 0 :: w.map (Slice.shift 0)) ++ []) b := by
    rw [map_shift_zero, List.append_nil]
    exact hv₀
  have h₁ : IsotopicB s (a + 1) b ([Slice.cap 1] ++ (Slice.cup 0 :: w.map (Slice.shift 0)) ++ [])
      ([Slice.cap 1] ++ (w.map (Slice.shift 2) ++ [Slice.cup 0]) ++ []) :=
    IsotopicB.block_down w (Slice.cup 0) 0 [Slice.cap 1] [] hv'
  have h₂ := IsotopicB.of_snake ⟨0, Or.inr rfl⟩ hv₀
  rw [map_shift_zero, List.append_nil, List.append_nil] at h₁
  rw [map_shift_one_map_shift_one]
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂

/-- A cap at the far left above a list of slices moved two strings to the right, and below the
list a cup that joins the right leg of the cap to the first string that leaves the list: the
whole is isotopic to the list. -/
theorem IsotopicB.cap_shift_cup_first {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s a w (b + 1)) :
    IsotopicB s a (b + 1)
      (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]).map (Slice.shift 1)) w := by
  have hv' : Valid s a
      ([] ++ (Slice.cap 0 :: w.map (Slice.shift 2)) ++ [Slice.cup 1]) (b + 1) := by
    refine ⟨Nat.zero_le a, (valid_shift_two hw).append ⟨?_, rfl⟩⟩
    show 1 + 2 ≤ b + 1 + 2
    omega
  have h₁ : IsotopicB s a (b + 1) ([] ++ (Slice.cap 0 :: w.map (Slice.shift 2)) ++ [Slice.cup 1])
      ([] ++ (w.map (Slice.shift 0) ++ [Slice.cap 0]) ++ [Slice.cup 1]) :=
    IsotopicB.block_down w (Slice.cap 0) 0 [] [Slice.cup 1] hv'
  have hv₁ : Valid s a (w ++ [Slice.cap 0, Slice.cup (0 + 1)] ++ []) (b + 1) := by
    have := (IsotopicB.valid_iff h₁).1 hv'
    rw [map_shift_zero, List.nil_append, List.append_assoc] at this
    rw [List.append_nil]
    exact this
  have h₂ := IsotopicB.of_snake ⟨0, Or.inl rfl⟩ hv₁
  rw [map_shift_zero, List.nil_append, List.nil_append, List.append_assoc] at h₁
  rw [List.append_nil, List.append_nil] at h₂
  have e : Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]).map (Slice.shift 1) =
      Slice.cap 0 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]) := by
    rw [List.map_append, map_shift_one_map_shift_one]
    rfl
  rw [e]
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

end PlanarAlgebraB
