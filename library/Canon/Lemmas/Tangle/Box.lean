import Canon.Tangle.Basic

/-!
# The position of a tangle in its box

Coordinate bounds for the points of a tangle: every point lies strictly between the two side
faces `x = 0` and `x = width`, the heights lie in `[0, height]`, and a point of an arc lies on
the bottom or the top face only if it is an end point of the arc.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- A point of `[0, 1]` is `0`, `1` or an interior point. -/
theorem eq_zero_or_eq_one_or_mem_Ioo {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

/-- The first coordinate of a point of an arc lies strictly between `0` and the width. -/
theorem arc_fst_mem_Ioo (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arc i t).1 ∈ Ioo (0 : ℝ) T.width := by
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
  · exact ⟨(T.arc_zero_mem i).1, (T.arc_zero_mem i).2.1⟩
  · exact ⟨(T.arc_one_mem i).1, (T.arc_one_mem i).2.1⟩
  · exact ⟨(T.arc_mem_openBox i t h).1, (T.arc_mem_openBox i t h).2.1⟩

/-- The height of a point of an arc lies between `0` and the height of the box. -/
theorem arc_snd_snd_mem_Icc (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arc i t).2.2 ∈ Icc (0 : ℝ) T.height := by
  have hpos := T.height_pos
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
  · rcases (T.arc_zero_mem i).2.2.2 with h0 | h0 <;> rw [h0] <;> constructor <;> linarith
  · rcases (T.arc_one_mem i).2.2.2 with h0 | h0 <;> rw [h0] <;> constructor <;> linarith
  · exact ⟨(T.arc_mem_openBox i t h).2.2.2.2.1.le, (T.arc_mem_openBox i t h).2.2.2.2.2.le⟩

/-- A point of an arc on the bottom face is an end point of the arc. -/
theorem eq_zero_or_eq_one_of_arc_snd_snd_eq_zero (T : TangleB a c) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : (T.arc i t).2.2 = 0) : t = 0 ∨ t = 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hz (T.arc_mem_openBox i t h).2.2.2.2.1.ne'

/-- A point of an arc on the top face is an end point of the arc. -/
theorem eq_zero_or_eq_one_of_arc_snd_snd_eq_height (T : TangleB a c) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : (T.arc i t).2.2 = T.height) : t = 0 ∨ t = 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hz (T.arc_mem_openBox i t h).2.2.2.2.2.ne

/-- The first coordinate of a point of a closed curve lies strictly between `0` and the
width. -/
theorem circle_fst_mem_Ioo (T : TangleB a c) (j : Fin c) (t : ℝ) :
    (T.circle j t).1 ∈ Ioo (0 : ℝ) T.width :=
  ⟨(T.circle_mem_openBox j t).1, (T.circle_mem_openBox j t).2.1⟩

/-- The height of a point of a closed curve lies strictly between `0` and the height of the
box. -/
theorem circle_snd_snd_mem_Ioo (T : TangleB a c) (j : Fin c) (t : ℝ) :
    (T.circle j t).2.2 ∈ Ioo (0 : ℝ) T.height :=
  ⟨(T.circle_mem_openBox j t).2.2.2.2.1, (T.circle_mem_openBox j t).2.2.2.2.2⟩

end TangleB
