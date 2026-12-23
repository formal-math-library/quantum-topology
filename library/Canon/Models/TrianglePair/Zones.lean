import Canon.Models.TrianglePair.Circles
import Canon.Models.TrianglePair.Twist

open Real

namespace TrianglePair

/-- The top circle turned by `θ₀` is the circle about `(7/5, -24/5)`. -/
lemma onCirc_rot_turn {q : ℝ × ℝ} (hq : OnCirc (0, -5) q) :
    OnCirc (7 / 5, -24 / 5) (rot2 turnAngle q) := by
  unfold OnCirc rot2 at *
  rw [cos_turnAngle, sin_turnAngle]
  linear_combination hq

/-- The angles of the twist: for `0 ≤ a ≤ 1`, `cos (θ₀ a) ≥ 24/25` and `0 ≤ sin (θ₀ a) ≤ 7/25`. -/
lemma cos_sin_turn {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    24 / 25 ≤ cos (turnAngle * a) ∧ 0 ≤ sin (turnAngle * a) ∧ sin (turnAngle * a) ≤ 7 / 25 := by
  have hθ := turnAngle_pos
  have hθ' := turnAngle_lt
  have ha0 : 0 ≤ turnAngle * a := mul_nonneg hθ.le h0
  have ha1 : turnAngle * a ≤ turnAngle := mul_le_of_le_one_right hθ.le h1
  refine ⟨?_, sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [pi_pos]), ?_⟩
  · rw [← cos_turnAngle]
    exact cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [pi_pos]) ha1
  · rw [← sin_turnAngle]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ'.le ha1

/-- On the annulus the turned top strand misses the circle about `(-43/10, -13/10)`. -/
lemma annulus_not_onCirc0 {q : ℝ × ℝ} {c s : ℝ} (hq : OnCirc (0, -5) q)
    (hlo : 49 / 100 ≤ q.1 ^ 2 + q.2 ^ 2) (hhi : q.1 ^ 2 + q.2 ^ 2 ≤ 81 / 100) (hc : 24 / 25 ≤ c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 7 / 25) (hcs : s ^ 2 + c ^ 2 = 1) :
    ¬ OnCirc (-43 / 10, -13 / 10) (q.1 * c - q.2 * s, q.1 * s + q.2 * c) := by
  intro h
  unfold OnCirc at hq h
  have hq2 : q.2 = -(q.1 ^ 2 + q.2 ^ 2) / 10 := by linear_combination hq / 10
  have hc1 : c ≤ 1 := by nlinarith
  have key : q.1 * (43 / 5 * c + 13 / 5 * s) + q.2 * (13 / 5 * c - 43 / 5 * s) =
      241 / 50 - (q.1 ^ 2 + q.2 ^ 2) := by
    linear_combination h / 1 - (q.1 ^ 2 + q.2 ^ 2) * hcs
  have hlo2 : -81 / 1000 ≤ q.2 := by rw [hq2]; linarith
  have hhi2 : q.2 ≤ -49 / 1000 := by rw [hq2]; linarith
  have hQ0 : 0 ≤ 13 / 5 * c - 43 / 5 * s := by linarith
  rcases le_or_gt 0 q.1 with h1 | h1
  · have h69 : 69 / 100 ≤ q.1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h69) (by linarith : (0 : ℝ) ≤ 43 / 5 * c + 13 / 5 * s -
      8256 / 1000), mul_nonneg (by linarith : (0 : ℝ) ≤ q.2 + 81 / 1000) hQ0]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -q.1) (by linarith : (0 : ℝ) ≤ 43 / 5 * c +
      13 / 5 * s), mul_nonneg (by linarith : (0 : ℝ) ≤ -q.2) hQ0]

/-- On the annulus the turned top strand misses the circle about `(53/10, -13/10)`. -/
lemma annulus_not_onCirc1 {q : ℝ × ℝ} {c s : ℝ} (hq : OnCirc (0, -5) q)
    (hlo : 49 / 100 ≤ q.1 ^ 2 + q.2 ^ 2) (hhi : q.1 ^ 2 + q.2 ^ 2 ≤ 81 / 100) (hc : 24 / 25 ≤ c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 7 / 25) (hcs : s ^ 2 + c ^ 2 = 1) :
    ¬ OnCirc (53 / 10, -13 / 10) (q.1 * c - q.2 * s, q.1 * s + q.2 * c) := by
  intro h
  unfold OnCirc at hq h
  have hq2 : q.2 = -(q.1 ^ 2 + q.2 ^ 2) / 10 := by linear_combination hq / 10
  have hc1 : c ≤ 1 := by nlinarith
  have key : -q.1 * (53 / 5 * c - 13 / 5 * s) + q.2 * (53 / 5 * s + 13 / 5 * c) =
      -239 / 50 - (q.1 ^ 2 + q.2 ^ 2) := by
    linear_combination h / 1 - (q.1 ^ 2 + q.2 ^ 2) * hcs
  have hlo2 : -81 / 1000 ≤ q.2 := by rw [hq2]; linarith
  have hhi2 : q.2 ≤ -49 / 1000 := by rw [hq2]; linarith
  have hQ0 : 0 ≤ 53 / 5 * s + 13 / 5 * c := by linarith
  have hQ1 : 53 / 5 * s + 13 / 5 * c ≤ 5568 / 1000 := by linarith
  rcases le_or_gt 0 q.1 with h1 | h1
  · have h69 : 69 / 100 ≤ q.1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h69) (by linarith : (0 : ℝ) ≤ 53 / 5 * c - 13 / 5 * s -
      9448 / 1000), mul_nonneg (by linarith : (0 : ℝ) ≤ -q.2) hQ0]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -q.1) (by linarith : (0 : ℝ) ≤ 53 / 5 * c -
      13 / 5 * s), mul_nonneg (by linarith : (0 : ℝ) ≤ q.2 + 81 / 1000)
      (by linarith : (0 : ℝ) ≤ 5568 / 1000 - (53 / 5 * s + 13 / 5 * c))]

end TrianglePair
