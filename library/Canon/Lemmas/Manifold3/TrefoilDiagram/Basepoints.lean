/-
The two basepoints of the genus one diagram of the trefoil.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.Knot
import Canon.Lemmas.Manifold3.TrefoilDiagram.Profile

/-!
# The basepoints of the trefoil diagram

The points of the knot `Manifold3.TrefoilDiagram.knot` with the parameters `2 π / 5` and
`-2 π / 5` lie on the Clifford torus.  These two points are different and lie off the two
circles of the diagram.

## Main results

* `Manifold3.TrefoilDiagram.knot_two_pi_div_five_mem`,
  `Manifold3.TrefoilDiagram.knot_neg_two_pi_div_five_mem`: the basepoints lie on the Clifford
  torus, off both circles.
* `Manifold3.TrefoilDiagram.knot_two_pi_div_five_ne`: the basepoints are different.
-/

open Real Metric Set Topology Knot

namespace Manifold3

namespace TrefoilDiagram

/-- The basepoint where the knot leaves the solid torus `|z₁| ≤ |z₂|` lies on the Clifford
torus, off both circles. -/
theorem knot_two_pi_div_five_mem :
    knot 0 (2 * π / 5) ∈
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}) \
        (range lowerCircle ∪ range upperCircle) := by
  have hπ := pi_pos
  rw [knot_two_pi_div_five]
  refine ⟨cliffordAngles_mem_inter _ _, ?_⟩
  rintro (h | h)
  · obtain ⟨k, hk⟩ := cliffordAngles_mem_range_lowerCircle_iff.1 h
    have h1 := lower_avoid (t := 2 * π / 5) (by rw [abs_of_nonneg (by positivity)]) k
    have e2 : 2 * (2 * π / 5) = 4 * π / 5 := by ring
    have e3 : 3 * (2 * π / 5) = 6 * π / 5 := by ring
    rw [e2, e3] at h1
    exact h1 hk
  · obtain ⟨k, hk⟩ := cliffordAngles_mem_range_upperCircle_iff.1 h
    have h1 := upper_avoid (t := 2 * π / 5) le_rfl (by linarith) k
    have e2 : 2 * (2 * π / 5) = 4 * π / 5 := by ring
    have e3 : 3 * (2 * π / 5) = 6 * π / 5 := by ring
    rw [e2, e3] at h1
    exact h1 hk

/-- The basepoint where the knot enters the solid torus `|z₁| ≤ |z₂|` lies on the Clifford
torus, off both circles. -/
theorem knot_neg_two_pi_div_five_mem :
    knot 0 (-(2 * π / 5)) ∈
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}) \
        (range lowerCircle ∪ range upperCircle) := by
  have hπ := pi_pos
  rw [knot_neg_two_pi_div_five]
  refine ⟨cliffordAngles_mem_inter _ _, ?_⟩
  rintro (h | h)
  · obtain ⟨k, hk⟩ := cliffordAngles_mem_range_lowerCircle_iff.1 h
    have h1 := lower_avoid (t := -(2 * π / 5))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]) k
    have e2 : 2 * -(2 * π / 5) = -(4 * π / 5) := by ring
    have e3 : 3 * -(2 * π / 5) = -(6 * π / 5) := by ring
    rw [e2, e3] at h1
    exact h1 hk
  · obtain ⟨k, hk⟩ := cliffordAngles_mem_range_upperCircle_iff.1 h
    have h1 := upper_avoid (t := 8 * π / 5) (by linarith) le_rfl (k + 2)
    have e2 : 2 * (8 * π / 5) = -(4 * π / 5) + 2 * (2 * π) := by ring
    have e3 : 3 * (8 * π / 5) = -(6 * π / 5) + 3 * (2 * π) := by ring
    have e4 : sin (-(6 * π / 5) + 3 * (2 * π)) = sin (-(6 * π / 5)) := by
      have := sin_add_int_mul_two_pi (-(6 * π / 5)) 3
      simpa using this
    rw [e2, e3, e4] at h1
    apply h1
    push_cast
    linarith

/-- The two basepoints are different points. -/
theorem knot_two_pi_div_five_ne : knot 0 (2 * π / 5) ≠ knot 0 (-(2 * π / 5)) := by
  have hπ := pi_pos
  rw [knot_two_pi_div_five, knot_neg_two_pi_div_five, Ne, cliffordAngles_eq_iff]
  rintro ⟨⟨k, hk⟩, -⟩
  have h1 : (k : ℝ) * 5 = 4 := by
    have h2 : (k : ℝ) * (2 * π) * 5 = 4 * (2 * π) := by linarith
    have h3 : (2 * π) * ((k : ℝ) * 5 - 4) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  have h5 : k * 5 = 4 := by exact_mod_cast h1
  omega

end TrefoilDiagram

end Manifold3
