import Canon.Models.TangleStacking.InterchangePoints

open Set

noncomputable section

namespace TangleStacking

/-- A combination with nonnegative weights adding up to one of three numbers, each positive where
its weight is not zero, is positive. -/
theorem weighted_pos {a b c P Q R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) (hP : a ≠ 0 → 0 < P) (hQ : b ≠ 0 → 0 < Q) (hR : c ≠ 0 → 0 < R) :
    0 < a * P + b * Q + c * R := by
  have t1 : 0 ≤ a * P := by
    rcases eq_or_ne a 0 with h | h
    · rw [h, zero_mul]
    · exact (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (hP h)).le
  have t2 : 0 ≤ b * Q := by
    rcases eq_or_ne b 0 with h | h
    · rw [h, zero_mul]
    · exact (mul_pos (lt_of_le_of_ne hb (Ne.symm h)) (hQ h)).le
  have t3 : 0 ≤ c * R := by
    rcases eq_or_ne c 0 with h | h
    · rw [h, zero_mul]
    · exact (mul_pos (lt_of_le_of_ne hc (Ne.symm h)) (hR h)).le
  rcases eq_or_ne a 0 with h | h
  · rcases eq_or_ne b 0 with h' | h'
    · have hc1 : c ≠ 0 := by intro e; rw [h, h', e] at habc; norm_num at habc
      have := mul_pos (lt_of_le_of_ne hc (Ne.symm hc1)) (hR hc1)
      linarith
    · have := mul_pos (lt_of_le_of_ne hb (Ne.symm h')) (hQ h')
      linarith
  · have := mul_pos (lt_of_le_of_ne ha (Ne.symm h)) (hP h)
    linarith

/-- Two seam blends compare at a point when their ingredients compare where they are used. -/
theorem seamBlend_lt_seamBlend {f f' G G' : ℝ × ℝ → ℝ} {n m η x x' h : ℝ} (hη : 0 < η)
    (hlow : h < 1 / 2 - η → f (x, 2 * h) < G (x', 2 * h))
    (hhigh : 1 / 2 + η < h → f' (x, 2 * h - 1) < G' (x', 2 * h - 1))
    (hmid : 1 / 2 - 2 * η < h → h < 1 / 2 + 2 * η → x + n < x' + m) :
    seamBlend f f' n η (x, h) < seamBlend G G' m η (x', h) := by
  set a := 1 - seamLow η h with ha
  set b := 1 - seamHigh η h with hb
  set c := seamLow η h + seamHigh η h - 1 with hc
  have hlo : seamLow η h ≤ 1 := cutoff_le_one _ _
  have hhi : seamHigh η h ≤ 1 := cutoff_le_one _ _
  have hsum := one_le_seamLow_add_seamHigh hη h
  have hlo0 : 0 ≤ seamLow η h := cutoff_nonneg _ _
  have hhi0 : 0 ≤ seamHigh η h := cutoff_nonneg _ _
  have key : 0 < a * (G (x', 2 * h) - f (x, 2 * h)) +
      b * (G' (x', 2 * h - 1) - f' (x, 2 * h - 1)) + c * ((x' + m) - (x + n)) := by
    refine weighted_pos (by linarith) (by linarith) (by linarith) (by rw [ha, hb, hc]; ring)
      (fun hne => sub_pos.2 (hlow ?_)) (fun hne => sub_pos.2 (hhigh ?_))
      (fun hne => sub_pos.2 (hmid ?_ ?_))
    · by_contra hcon
      push Not at hcon
      exact hne (by rw [ha, show seamLow η h = 1 from cutoff_of_le hη (by linarith)]; ring)
    · by_contra hcon
      push Not at hcon
      exact hne (by rw [hb, show seamHigh η h = 1 from cutoff_of_le hη (by linarith)]; ring)
    · by_contra hcon
      push Not at hcon
      have h0 : seamLow η h = 0 := cutoff_of_ge hη (by linarith)
      have h1 : seamHigh η h = 1 := cutoff_of_le hη (by linarith)
      exact hne (by rw [hc, h0, h1]; ring)
    · by_contra hcon
      push Not at hcon
      have h0 : seamHigh η h = 0 := cutoff_of_ge hη (by linarith)
      have h1 : seamLow η h = 1 := cutoff_of_le hη (by linarith)
      exact hne (by rw [hc, h0, h1]; ring)
  have e : seamBlend G G' m η (x', h) - seamBlend f f' n η (x, h) =
      a * (G (x', 2 * h) - f (x, 2 * h)) + b * (G' (x', 2 * h - 1) - f' (x, 2 * h - 1)) +
        c * ((x' + m) - (x + n)) := by
    simp only [seamBlend, ha, hb, hc]
    ring
  linarith

/-- A separating curve for seam blends: the seam blend of two curves and a constant. -/
def seamCurve (g g' : C(ℝ, ℝ)) (m η : ℝ) : C(ℝ, ℝ) :=
  ⟨fun h => seamBlend (fun p => g p.2) (fun p => g' p.2) m η (0, h), by
    unfold seamBlend seamLow seamHigh
    have hc := (contDiff_cutoff η).continuous
    have hg := g.continuous
    have hg' := g'.continuous
    fun_prop⟩

/-- The separating curve at a height. -/
theorem seamCurve_apply (g g' : C(ℝ, ℝ)) (m η h : ℝ) :
    seamCurve g g' m η h = seamBlend (fun p => g p.2) (fun p => g' p.2) m η (0, h) := rfl

end TangleStacking
