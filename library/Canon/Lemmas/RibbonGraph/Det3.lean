/-
Elementary identities for the determinant of three vectors of space.
-/
import Canon.RibbonGraph.Boundary

/-!
# The determinant of three vectors

Sign changes, additivity and homogeneity of `RibbonGraphB.det3`.
-/

namespace RibbonGraphB

/-- The determinant changes sign with its second argument. -/
theorem det3_neg_middle (a b c : ℝ × ℝ × ℝ) : det3 a (-b) c = -det3 a b c := by
  simp only [det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The determinant is unchanged when its first two arguments both change sign. -/
theorem det3_neg_neg (a b c : ℝ × ℝ × ℝ) : det3 (-a) (-b) c = det3 a b c := by
  simp only [det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- The determinant changes sign when its first two arguments are exchanged. -/
theorem det3_swap (a b c : ℝ × ℝ × ℝ) : det3 b a c = -det3 a b c := by
  simp only [det3]
  ring

/-- The determinant is linear in its last argument. -/
theorem det3_smul_right (a b c : ℝ × ℝ × ℝ) (t : ℝ) : det3 a b (t • c) = t * det3 a b c := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant is additive in its last argument. -/
theorem det3_add_right (a b c c' : ℝ × ℝ × ℝ) : det3 a b (c + c') = det3 a b c + det3 a b c' := by
  simp only [det3, Prod.fst_add, Prod.snd_add]
  ring

/-- The determinant of two vectors and a combination of them vanishes. -/
theorem det3_combination (a b : ℝ × ℝ × ℝ) (x y : ℝ) : det3 a b (x • a + y • b) = 0 := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant of three vectors multiplied by the same number. -/
theorem det3_smul_smul_smul (a b c : ℝ × ℝ × ℝ) (t : ℝ) :
    det3 (t • a) (t • b) (t • c) = t ^ 3 * det3 a b c := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant vanishes when its first argument does. -/
theorem det3_zero_left (b c : ℝ × ℝ × ℝ) : det3 0 b c = 0 := by
  simp [det3]

end RibbonGraphB
