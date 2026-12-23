import Mathlib.Analysis.InnerProductSpace.PiL2

namespace CornerChart

/-- For `a, c` real: `2 min a c + |a - c| = a + c`.
No source quoted: support lemma.
-/
theorem two_min_add_abs (a c : ℝ) : 2 * min a c + |a - c| = a + c := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- `max a 0 + max (-a) 0 = |a|`.
No source quoted: support lemma.
-/
theorem max_add_max_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
    ring

/-- `min a c + max (a - c) 0 = a` and `min a c + max (-(a - c)) 0 = c`.
No source quoted: support lemma.
-/
theorem min_add_max_sub (a c : ℝ) :
    min a c + max (a - c) 0 = a ∧ min a c + max (-(a - c)) 0 = c := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> ring
  · rw [min_eq_right h, max_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> ring

/-- `min (p + max a 0) (p + max (-a) 0) = p` and the difference of the two is `a`.
No source quoted: support lemma.
-/
theorem min_max_fold (p a : ℝ) :
    min (p + max a 0) (p + max (-a) 0) = p ∧ p + max a 0 - (p + max (-a) 0) = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    exact ⟨by rw [min_eq_right (by linarith)]; ring, by ring⟩
  · rw [max_eq_right h, max_eq_left (by linarith)]
    exact ⟨by rw [min_eq_left (by linarith)]; ring, by ring⟩

/-- The coordinate functions of `ℝ⁴` are continuous.
No source quoted: support lemma.
-/
theorem continuous_coord4 (l : Fin 4) : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y l :=
  (EuclideanSpace.proj l).continuous

/-- The coordinate functions of `ℝ²` are continuous.
No source quoted: support lemma.
-/
theorem continuous_coord2 (l : Fin 2) : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y l :=
  (EuclideanSpace.proj l).continuous

end CornerChart
