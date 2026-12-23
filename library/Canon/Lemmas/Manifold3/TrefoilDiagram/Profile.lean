/-
The trapezoid wave of the genus one diagram of the trefoil: values and the inequalities that
keep the arcs of the knot off the circles.
-/
import Canon.Lemmas.Manifold3.TrefoilDiagram.Defs

/-!
# The trapezoid wave of the trefoil diagram

Values of `Manifold3.TrefoilDiagram.profile` on sines, and the three facts about the circles
of the diagram that are statements about real numbers:

* `Manifold3.TrefoilDiagram.lower_avoid`: the torus knot `θ₁ = 2 t`, `θ₂ = 3 t` misses the lower
  circle for `|t| ≤ 2 π / 5`;
* `Manifold3.TrefoilDiagram.upper_avoid`: it misses the upper circle for
  `2 π / 5 ≤ t ≤ 8 π / 5`;
* `Manifold3.TrefoilDiagram.crossing_eq`: the two circles meet in three points only.
-/

open Real Set

namespace Manifold3

namespace TrefoilDiagram

/-- The clamped arcsine is continuous. -/
theorem continuous_profile : Continuous profile :=
  continuous_const.max (continuous_const.min (continuous_const.mul continuous_arcsin))

/-- The clamped arcsine is odd. -/
theorem profile_neg (v : ℝ) : profile (-v) = -profile v := by
  unfold profile
  rw [arcsin_neg, mul_neg]
  rcases le_total (8 / (3 * π) * arcsin v) (-1) with h | h
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ -(8 / (3 * π) * arcsin v)),
      min_eq_right (by linarith : 8 / (3 * π) * arcsin v ≤ 1), max_eq_left h,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), neg_neg]
  · rcases le_total (8 / (3 * π) * arcsin v) 1 with h' | h'
    · rw [min_eq_right (by linarith : -(8 / (3 * π) * arcsin v) ≤ 1), min_eq_right h',
        max_eq_right (by linarith : (-1 : ℝ) ≤ -(8 / (3 * π) * arcsin v)), max_eq_right h]
    · rw [min_eq_right (by linarith : -(8 / (3 * π) * arcsin v) ≤ 1), min_eq_left h',
        max_eq_left (by linarith : -(8 / (3 * π) * arcsin v) ≤ -1),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

/-- The clamped arcsine takes values in `[-1, 1]`. -/
theorem abs_profile_le_one (v : ℝ) : |profile v| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The linear part of the trapezoid wave, of slope `8 / (3 π)`, reaches `1` at `3 π / 8`. -/
theorem slope_mul_eq_one : 8 / (3 * π) * (3 * π / 8) = 1 := by
  field_simp

/-- The trapezoid wave on `[0, π / 2]`: it rises with slope `8 / (3 π)` up to `1`. -/
theorem profile_sin_of_le_pi_div_two {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ π / 2) :
    profile (sin x) = min 1 (8 / (3 * π) * x) := by
  have hc : 0 < 8 / (3 * π) := by positivity
  unfold profile
  rw [arcsin_sin (by linarith) h₁]
  exact max_eq_right (le_min (by norm_num) (by linarith [mul_nonneg hc.le h₀]))

/-- The trapezoid wave is linear, of slope `8 / (3 π)`, for `|θ| ≤ 3 π / 8`. -/
theorem profile_sin_eq_mul {θ : ℝ} (h : |θ| ≤ 3 * π / 8) :
    profile (sin θ) = 8 / (3 * π) * θ := by
  have hc : 0 < 8 / (3 * π) := by positivity
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * π / 8 → profile (sin x) = 8 / (3 * π) * x := by
    intro x hx0 hx1
    rw [profile_sin_of_le_pi_div_two hx0 (by linarith [pi_pos])]
    exact min_eq_right
      (by linarith [mul_le_mul_of_nonneg_left hx1 hc.le, slope_mul_eq_one])
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rcases le_total 0 θ with h0 | h0
  · exact key θ h0 hr
  · have h' := key (-θ) (by linarith) (by linarith)
    rw [sin_neg, profile_neg] at h'
    linarith

/-- The trapezoid wave is constant `1` for `3 π / 8 ≤ θ ≤ 5 π / 8`. -/
theorem profile_sin_eq_one {θ : ℝ} (h₁ : 3 * π / 8 ≤ θ) (h₂ : θ ≤ 5 * π / 8) :
    profile (sin θ) = 1 := by
  have hc : 0 < 8 / (3 * π) := by positivity
  have key : ∀ x : ℝ, 3 * π / 8 ≤ x → x ≤ π / 2 → profile (sin x) = 1 := by
    intro x hx0 hx1
    rw [profile_sin_of_le_pi_div_two (by linarith [pi_pos]) hx1]
    exact min_eq_left
      (by linarith [mul_le_mul_of_nonneg_left hx0 hc.le, slope_mul_eq_one])
  rcases le_total θ (π / 2) with h | h
  · exact key θ h₁ h
  · rw [← sin_pi_sub]
    exact key (π - θ) (by linarith) (by linarith)

/-- The trapezoid wave on `[0, π]`: it rises with slope `8 / (3 π)`, stays at `1`, and falls
with the same slope. -/
theorem profile_sin_eq_min {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    profile (sin θ) = min 1 (8 / (3 * π) * min θ (π - θ)) := by
  rcases le_total θ (π / 2) with h | h
  · rw [min_eq_left (by linarith : θ ≤ π - θ)]
    exact profile_sin_of_le_pi_div_two h₀ h
  · rw [min_eq_right (by linarith : π - θ ≤ θ), ← sin_pi_sub]
    exact profile_sin_of_le_pi_div_two (by linarith) (by linarith)

/-- The shear angle is odd. -/
theorem shearAngle_neg (v : ℝ) : shearAngle (-v) = -shearAngle v := by
  unfold shearAngle
  rw [profile_neg, mul_neg]

/-- The shear angle is at most `π / 2` in absolute value. -/
theorem abs_shearAngle_le_pi_div_two (v : ℝ) : |shearAngle v| ≤ π / 2 := by
  unfold shearAngle
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
  have h := mul_le_mul_of_nonneg_left (abs_profile_le_one v) (by positivity : (0 : ℝ) ≤ π / 2)
  linarith

/-- The shear angle of the trapezoid wave on `[0, π]` is the least of `π / 2`, `4 θ / 3` and
`4 (π - θ) / 3`. -/
theorem shearAngle_sin_eq_min {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    shearAngle (sin θ) = min (π / 2) (4 / 3 * min θ (π - θ)) := by
  unfold shearAngle
  rw [profile_sin_eq_min h₀ h₁, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ π / 2), mul_one]
  congr 1
  field_simp
  ring

/-- On `[0, π]` a number that is at most `π / 2`, `4 θ / 3` and `4 (π - θ) / 3` is at most the
shear angle of the trapezoid wave at `θ`. -/
theorem le_shearAngle_sin {θ m : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) (hm : m ≤ π / 2)
    (hm₁ : m ≤ 4 / 3 * θ) (hm₂ : m ≤ 4 / 3 * (π - θ)) : m ≤ shearAngle (sin θ) := by
  rw [shearAngle_sin_eq_min h₀ h₁]
  refine le_min hm ?_
  rcases le_total θ (π - θ) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-- On `[0, π]` the shear angle of the trapezoid wave is at most `4 θ / 3`. -/
theorem shearAngle_sin_le_left {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    shearAngle (sin θ) ≤ 4 / 3 * θ := by
  rw [shearAngle_sin_eq_min h₀ h₁]
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

/-- On `[0, π]` the shear angle of the trapezoid wave is at most `4 (π - θ) / 3`. -/
theorem shearAngle_sin_le_right {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    shearAngle (sin θ) ≤ 4 / 3 * (π - θ) := by
  rw [shearAngle_sin_eq_min h₀ h₁]
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

/-- A real number strictly between two consecutive integer multiples of `2 π` is not an
integer multiple of `2 π`. -/
theorem ne_int_mul_two_pi_of_lt_of_lt {x : ℝ} {m : ℤ} (h₁ : m * (2 * π) < x)
    (h₂ : x < (m + 1) * (2 * π)) (k : ℤ) : x ≠ k * (2 * π) := by
  intro h
  rw [h] at h₁ h₂
  have hpos : (0 : ℝ) ≤ 2 * π := by positivity
  have l₁ : (m : ℝ) < k := lt_of_mul_lt_mul_right h₁ hpos
  have l₂ : (k : ℝ) < m + 1 := lt_of_mul_lt_mul_right h₂ hpos
  have l₁' : m < k := by exact_mod_cast l₁
  have l₂' : k < m + 1 := by exact_mod_cast l₂
  omega

/-- For `|x| ≤ 4 π / 5` the shear angle of the trapezoid wave at `x` differs from `3 x / 2` by
less than `π`. -/
theorem abs_shearAngle_sin_sub_lt {x : ℝ} (hx : |x| ≤ 4 * π / 5) :
    |shearAngle (sin x) - 3 / 2 * x| < π := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 4 * π / 5 → |shearAngle (sin y) - 3 / 2 * y| < π := by
    intro y hy0 hy1
    have hpi := pi_pos
    have hyπ : y ≤ π := by linarith
    have hup := (abs_le.1 (abs_shearAngle_le_pi_div_two (sin y))).2
    rw [abs_lt]
    constructor
    · rcases le_total y (5 * π / 8) with h | h
      · have h0 := le_shearAngle_sin (m := 0) hy0 hyπ (by linarith) (by linarith)
          (by linarith)
        linarith
      · have h0 := le_shearAngle_sin (m := 4 * π / 15) hy0 hyπ (by linarith) (by linarith)
          (by linarith)
        linarith
    · linarith
  obtain ⟨hl, hr⟩ := abs_le.1 hx
  rcases le_total 0 x with h0 | h0
  · exact key x h0 hr
  · have h' := key (-x) (by linarith) (by linarith)
    rw [sin_neg, shearAngle_neg] at h'
    rw [← abs_neg]
    convert h' using 2
    ring

/-- The torus knot `θ₁ = 2 t`, `θ₂ = 3 t` misses the lower circle
`θ₂ = π + shearAngle (sin θ₁)` for `|t| ≤ 2 π / 5`. -/
theorem lower_avoid {t : ℝ} (ht : |t| ≤ 2 * π / 5) (k : ℤ) :
    3 * t - (π + shearAngle (sin (2 * t))) ≠ k * (2 * π) := by
  have hx : |2 * t| ≤ 4 * π / 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h := abs_lt.1 (abs_shearAngle_sin_sub_lt hx)
  refine ne_int_mul_two_pi_of_lt_of_lt (m := -1) ?_ ?_ k
  · push_cast
    linarith [h.2]
  · push_cast
    linarith [h.1]

/-- For `|y| ≤ 9 π / 5` the shear angle of the trapezoid wave at `y` plus `2 y / 3` is less
than `π` in absolute value. -/
theorem abs_two_thirds_add_shearAngle_sin_lt {y : ℝ} (hy : |y| ≤ 9 * π / 5) :
    |2 / 3 * y + shearAngle (sin y)| < π := by
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 9 * π / 5 → |2 / 3 * z + shearAngle (sin z)| < π := by
    intro z hz0 hz1
    have hpi := pi_pos
    rw [abs_lt]
    rcases le_total z π with hzπ | hzπ
    · -- the first half period, where the wave is nonnegative
      have hlow := le_shearAngle_sin (m := 0) hz0 hzπ (by linarith) (by linarith) (by linarith)
      have hup := (abs_le.1 (abs_shearAngle_le_pi_div_two (sin z))).2
      have hl := shearAngle_sin_le_left hz0 hzπ
      have hr := shearAngle_sin_le_right hz0 hzπ
      refine ⟨by linarith, ?_⟩
      rcases le_total z (3 * π / 8) with h | h
      · linarith
      · rcases le_total z (5 * π / 8) with h' | h'
        · linarith
        · linarith
    · -- the second half period, where the wave is the negative of the wave at `z - π`
      have hw0 : 0 ≤ z - π := by linarith
      have hwπ : z - π ≤ π := by linarith
      have hsin : sin z = -sin (z - π) := by
        rw [sin_sub_pi, neg_neg]
      rw [hsin, shearAngle_neg]
      have hup := (abs_le.1 (abs_shearAngle_le_pi_div_two (sin (z - π)))).2
      refine ⟨by linarith, ?_⟩
      rcases le_total (z - π) (3 * π / 8) with h | h
      · have h0 := le_shearAngle_sin (m := 4 / 3 * (z - π)) hw0 hwπ (by linarith) le_rfl
          (by linarith)
        linarith
      · rcases le_total (z - π) (5 * π / 8) with h' | h'
        · have h0 := le_shearAngle_sin (m := π / 2) hw0 hwπ le_rfl (by linarith) (by linarith)
          linarith
        · have h0 := le_shearAngle_sin (m := 4 / 3 * (π - (z - π))) hw0 hwπ (by linarith)
            (by linarith) le_rfl
          linarith
  obtain ⟨hl, hr⟩ := abs_le.1 hy
  rcases le_total 0 y with h0 | h0
  · exact key y h0 hr
  · have h' := key (-y) (by linarith) (by linarith)
    rw [sin_neg, shearAngle_neg] at h'
    rw [← abs_neg]
    convert h' using 2
    ring

/-- The torus knot `θ₁ = 2 t`, `θ₂ = 3 t` misses the upper circle
`θ₁ = π + shearAngle (sin θ₂)` for `2 π / 5 ≤ t ≤ 8 π / 5`. -/
theorem upper_avoid {t : ℝ} (h₁ : 2 * π / 5 ≤ t) (h₂ : t ≤ 8 * π / 5) (k : ℤ) :
    2 * t - (π + shearAngle (sin (3 * t))) ≠ k * (2 * π) := by
  have hy : |3 * (t - π)| ≤ 9 * π / 5 := by
    rw [abs_le]
    constructor <;> linarith
  have h := abs_lt.1 (abs_two_thirds_add_shearAngle_sin_lt hy)
  have hsin : sin (3 * t) = -sin (3 * (t - π)) := by
    have e : 3 * t = 3 * (t - π) + π + 2 * π := by ring
    rw [e, sin_add_two_pi, sin_add_pi]
  rw [hsin, shearAngle_neg]
  refine ne_int_mul_two_pi_of_lt_of_lt (m := 0) ?_ ?_ k
  · push_cast
    linarith [h.1]
  · push_cast
    linarith [h.2]

/-- The sine of the shear angle is odd. -/
theorem sin_shearAngle_neg (v : ℝ) : sin (shearAngle (-v)) = -sin (shearAngle v) := by
  rw [shearAngle_neg, sin_neg]

/-- The sine of the shear angle at `1` is `1`. -/
theorem sin_shearAngle_one : sin (shearAngle 1) = 1 := by
  have hpi := pi_pos
  have h : profile 1 = 1 := by
    unfold profile
    rw [arcsin_one, min_eq_left, max_eq_right (by norm_num)]
    have e : 8 / (3 * π) * (π / 2) = 4 / 3 := by
      field_simp
      ring
    rw [e]
    norm_num
  unfold shearAngle
  rw [h, mul_one, sin_pi_div_two]

/-- The sine of the shear angle at `0` is `0`. -/
theorem sin_shearAngle_zero : sin (shearAngle 0) = 0 := by
  have h : profile 0 = 0 := by
    unfold profile
    rw [arcsin_zero, mul_zero, min_eq_right (by norm_num), max_eq_right (by norm_num)]
  unfold shearAngle
  rw [h, mul_zero, sin_zero]

/-- Strictly between `0` and `1` the sine of the shear angle is larger than the identity. -/
theorem lt_sin_shearAngle {v : ℝ} (h₀ : 0 < v) (h₁ : v < 1) : v < sin (shearAngle v) := by
  have hpi := pi_pos
  have ha0 : 0 < arcsin v := arcsin_pos.2 h₀
  have ha1 : arcsin v < π / 2 := arcsin_lt_pi_div_two.2 h₁
  have hc : 0 < 8 / (3 * π) := by positivity
  have hprof : profile v = min 1 (8 / (3 * π) * arcsin v) :=
    max_eq_right (le_min (by norm_num) (by linarith [mul_pos hc ha0]))
  have hshear : shearAngle v = min (π / 2) (4 / 3 * arcsin v) := by
    unfold shearAngle
    rw [hprof, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ π / 2), mul_one]
    congr 1
    field_simp
    ring
  have hlt : arcsin v < shearAngle v := by
    rw [hshear]
    exact lt_min ha1 (by linarith)
  have hle : shearAngle v ≤ π / 2 := by
    rw [hshear]
    exact min_le_left _ _
  have hmono := strictMonoOn_sin (⟨by linarith, ha1.le⟩ : arcsin v ∈ Icc (-(π / 2)) (π / 2))
    (⟨by linarith, hle⟩ : shearAngle v ∈ Icc (-(π / 2)) (π / 2)) hlt
  rwa [sin_arcsin (by linarith) h₁.le] at hmono

/-- A number of `[0, 1]` fixed by the sine of the shear angle applied twice is `0` or `1`. -/
theorem eq_zero_or_one_of_sin_shearAngle_twice {v : ℝ} (h₀ : 0 ≤ v)
    (h : v = sin (shearAngle (sin (shearAngle v)))) : v = 0 ∨ v = 1 := by
  have hle : v ≤ 1 := h ▸ sin_le_one _
  rcases eq_or_lt_of_le h₀ with h0 | h0
  · exact Or.inl h0.symm
  rcases eq_or_lt_of_le hle with h1 | h1
  · exact Or.inr h1
  exfalso
  have hq := lt_sin_shearAngle h0 h1
  rcases eq_or_lt_of_le (sin_le_one (shearAngle v)) with hq1 | hq1
  · rw [hq1, sin_shearAngle_one] at h
    linarith
  · have hqq := lt_sin_shearAngle (h0.trans hq) hq1
    linarith

/-- The equations of a common point of the two circles, in the imaginary parts `s` and `r` of
its two parameters, have three solutions only. -/
theorem crossing_eq {s r : ℝ} (hs : s = -sin (shearAngle r)) (hr : r = -sin (shearAngle s)) :
    (s = 0 ∧ r = 0) ∨ (s = 1 ∧ r = -1) ∨ (s = -1 ∧ r = 1) := by
  have hfix : s = sin (shearAngle (sin (shearAngle s))) := by
    have h := hs
    rw [hr, sin_shearAngle_neg, neg_neg] at h
    exact h
  rcases le_total 0 s with h0 | h0
  · rcases eq_zero_or_one_of_sin_shearAngle_twice h0 hfix with h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [hr, h, sin_shearAngle_zero, neg_zero]
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [hr, h, sin_shearAngle_one]
  · have hfix' : -s = sin (shearAngle (sin (shearAngle (-s)))) := by
      rw [sin_shearAngle_neg, sin_shearAngle_neg, ← hfix]
    rcases eq_zero_or_one_of_sin_shearAngle_twice (by linarith) hfix' with h | h
    · have hs0 : s = 0 := by linarith
      refine Or.inl ⟨hs0, ?_⟩
      rw [hr, hs0, sin_shearAngle_zero, neg_zero]
    · have hs1 : s = -1 := by linarith
      refine Or.inr (Or.inr ⟨hs1, ?_⟩)
      rw [hr, hs1, sin_shearAngle_neg, sin_shearAngle_one, neg_neg]

end TrefoilDiagram

end Manifold3
