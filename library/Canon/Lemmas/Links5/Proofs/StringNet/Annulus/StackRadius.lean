/-
The change of radius between the stacks of the two annuli.
-/
import Canon.Lemmas.Published5.StringNet.Squeeze
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.RadialMap

/-!
# The radii of two stacks

In the stack of two graphs on the plane annulus and in that of the corresponding graphs on the
cylinder the parts are in rings of different widths. A change of radius carries the former to the
latter.

## Main definitions

* `Links5.StringNet.stackRadius`: the change of radius.
-/

open Set Published5.StringNet

noncomputable section

namespace Links5.StringNet

open Canon.StringNet (IsRadiusChange innerRadius outerRadius)

/-- The change of radius from the stack of graphs on the plane annulus to that of graphs on the
cylinder. -/
def stackRadius (r : ℝ) : ℝ :=
  min (max r (3 * r - 5 / 2)) (max (min (max (3 / 4 * r + 3 / 8) (5 / 6 * r + 1 / 4))
    (max (1 / 6 * r + 4 / 3) (1 / 4 * r + 19 / 16))) (4 * r - 6))

theorem isRadiusChange_stackRadius : IsRadiusChange stackRadius where
  continuous := by
    unfold stackRadius
    fun_prop
  strictMono x y h := by
    refine min_lt_min (max_lt_max h (by linarith)) (max_lt_max (min_lt_min (max_lt_max ?_ ?_)
      (max_lt_max ?_ ?_)) ?_) <;> linarith
  map_zero := by norm_num [stackRadius]

theorem stackRadius_one : stackRadius 1 = 1 := by norm_num [stackRadius]

theorem stackRadius_two : stackRadius 2 = 2 := by norm_num [stackRadius]

theorem stackRadius_three_halves : stackRadius (3 / 2) = 3 / 2 := by norm_num [stackRadius]

theorem stackRadius_seven_quarters : stackRadius (7 / 4) = 13 / 8 := by norm_num [stackRadius]

/-- The first graph, pushed inwards. -/
theorem stackRadius_innerRadius {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 2) :
    stackRadius (innerRadius ((5 - y) / 3)) = (5 - squeezeUp y) / 3 := by
  obtain ⟨h1, h2⟩ := hy
  have hr : innerRadius ((5 - y) / 3) ≤ 3 / 2 := (min_le_right _ _).trans (by linarith)
  have h : ∀ r : ℝ, r ≤ 3 / 2 →
      stackRadius r = min (max r (3 * r - 5 / 2)) (3 / 4 * r + 3 / 8) := fun r hr => by
    have h₁ : max (3 / 4 * r + 3 / 8) (5 / 6 * r + 1 / 4) = 3 / 4 * r + 3 / 8 :=
      max_eq_left (by linarith)
    have h₂ : 3 / 4 * r + 3 / 8 ≤ max (1 / 6 * r + 4 / 3) (1 / 4 * r + 19 / 16) :=
      le_max_of_le_left (by linarith)
    have h₃ : 4 * r - 6 ≤ 3 / 4 * r + 3 / 8 := by linarith
    rw [stackRadius, h₁, min_eq_left h₂, max_eq_left h₃]
  rw [h _ hr, squeezeUp_apply]
  simp only [innerRadius, max_def, min_def]
  split_ifs <;> linarith

/-- The second graph, squeezed outwards. -/
theorem stackRadius_outerRadius {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 2) :
    stackRadius (outerRadius ((5 - y) / 3)) = (5 - squeezeDown (squeezeDown y)) / 3 := by
  obtain ⟨h1, h2⟩ := hy
  have hr : outerRadius ((5 - y) / 3) = ((5 - y) / 3 + 6) / 4 := min_eq_right (by linarith)
  have h : ∀ r : ℝ, 7 / 4 ≤ r → r ≤ 2 →
      stackRadius r = max (1 / 4 * r + 19 / 16) (4 * r - 6) := fun r hr hr' => by
    have h₁ : max (1 / 6 * r + 4 / 3) (1 / 4 * r + 19 / 16) = 1 / 4 * r + 19 / 16 :=
      max_eq_right (by linarith)
    have h₂ : 1 / 4 * r + 19 / 16 ≤ max (3 / 4 * r + 3 / 8) (5 / 6 * r + 1 / 4) :=
      le_max_of_le_right (by linarith)
    have h₃ : max (1 / 4 * r + 19 / 16) (4 * r - 6) ≤ max r (3 * r - 5 / 2) :=
      le_max_of_le_right (max_le (by linarith) (by linarith))
    rw [stackRadius, h₁, min_eq_right h₂, min_eq_right h₃]
  rw [hr, h _ (by linarith) (by linarith), squeezeDown_apply, squeezeDown_apply]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The strands above the nodes. -/
theorem stackRadius_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stackRadius (3 / 2 + t / 8) = 3 / 2 + 5 * t / 48 := by
  obtain ⟨h1, h2⟩ := ht
  have h : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 13 / 8 → stackRadius r = 5 / 6 * r + 1 / 4 := fun r hr hr' => by
    have h₁ : max (3 / 4 * r + 3 / 8) (5 / 6 * r + 1 / 4) = 5 / 6 * r + 1 / 4 :=
      max_eq_right (by linarith)
    have h₂ : 5 / 6 * r + 1 / 4 ≤ max (1 / 6 * r + 4 / 3) (1 / 4 * r + 19 / 16) :=
      le_max_of_le_left (by linarith)
    have h₃ : 4 * r - 6 ≤ 5 / 6 * r + 1 / 4 := by linarith
    have h₄ : 5 / 6 * r + 1 / 4 ≤ max r (3 * r - 5 / 2) := le_max_of_le_right (by linarith)
    rw [stackRadius, h₁, min_eq_left h₂, max_eq_left h₃, min_eq_right h₄]
  rw [h _ (by linarith) (by linarith)]
  ring

/-- The strands below the nodes. -/
theorem stackRadius_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stackRadius (7 / 4 - t / 8) = 13 / 8 - t / 48 := by
  obtain ⟨h1, h2⟩ := ht
  have h : ∀ r : ℝ, 13 / 8 ≤ r → r ≤ 7 / 4 → stackRadius r = 1 / 6 * r + 4 / 3 := fun r hr hr' => by
    have h₁ : max (1 / 6 * r + 4 / 3) (1 / 4 * r + 19 / 16) = 1 / 6 * r + 4 / 3 :=
      max_eq_left (by linarith)
    have h₂ : 1 / 6 * r + 4 / 3 ≤ max (3 / 4 * r + 3 / 8) (5 / 6 * r + 1 / 4) :=
      le_max_of_le_right (by linarith)
    have h₃ : 4 * r - 6 ≤ 1 / 6 * r + 4 / 3 := by linarith
    have h₄ : 1 / 6 * r + 4 / 3 ≤ max r (3 * r - 5 / 2) := le_max_of_le_right (by linarith)
    rw [stackRadius, h₁, min_eq_right h₂, max_eq_left h₃, min_eq_right h₄]
  rw [h _ (by linarith) (by linarith)]
  ring

end Links5.StringNet

end
