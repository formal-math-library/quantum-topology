/-
Where the lines of positive slope meet the arcs of the sweep.
-/
import Canon.Lemmas.Walker.Sweep.Angle

/-!
# The end of the moving arc

At time `1` the moving arc of the sweep runs close to two sides of a square.  So a line of positive
slope meets it on the side that it meets first, unless it runs to the corner.

## Main results

* `ComparisonTheorems.Walker.Sweep.arc_end`, `ComparisonTheorems.Walker.Sweep.eventually_arc_end`
-/

open Real Set Filter Topology

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {δ e s t θ : ℝ}

/-! ### Sliding by one -/

/-- Sliding by `1` takes all angles but `π` to `0`. -/
theorem slideAngle_one (h : |θ| < π) : slideAngle 1 θ = 0 := by
  have h1 := abs_lt.1 h
  have hc : cos (θ / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h2 : 1 * sin θ / (1 + 1 * cos θ) = tan (θ / 2) := by
    have e1 : θ = 2 * (θ / 2) := by ring
    rw [one_mul, one_mul, tan_eq_sin_div_cos]
    nth_rw 1 [e1]
    nth_rw 2 [e1]
    rw [sin_two_mul, cos_two_mul]
    field_simp
    ring
  rw [slideAngle, h2, arctan_tan (by linarith) (by linarith)]
  ring

/-- Sliding to the other side. -/
theorem slideAngle_neg (t θ : ℝ) : slideAngle (-t) θ = π - slideAngle t (π - θ) := by
  rw [slideAngle, slideAngle, sin_pi_sub, cos_pi_sub, neg_mul, neg_div, arctan_neg,
    show 1 + -t * cos θ = 1 + t * -cos θ by ring]
  ring

/-- Bending to the other side. -/
theorem bendAngle_neg_right (δ e s θ : ℝ) : bendAngle δ (-e) s θ = π - bendAngle δ e s (π - θ) := by
  have h1 : -(-e * bendTime δ s (-e * cos θ)) = -(-(e * bendTime δ s (e * cos (π - θ)))) := by
    rw [cos_pi_sub, mul_neg, neg_mul, neg_mul]
  rw [bendAngle, h1, slideAngle_neg, bendAngle]

/-! ### The end of the arc -/

/-- At time `1` the second angle is `0` for small angles. -/
theorem bendAngle_neg_one_one (h : |θ| ≤ π / 3) : bendAngle δ (-1) 1 θ = 0 := by
  have h1 : 1 / 2 ≤ cos θ := by
    rw [← cos_pi_div_three, ← cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos]) h
  rw [bendAngle, bendTime_one, bend_of_le (by linarith), mul_one, neg_neg]
  exact slideAngle_one (h.trans_lt (by linarith [pi_pos]))

/-- At time `1` the first angle is `π` for angles near `π`. -/
theorem bendAngle_one_one (h : |π - θ| ≤ π / 3) : bendAngle δ 1 1 θ = π := by
  have h1 := bendAngle_neg_right δ (-1) 1 θ
  rwa [neg_neg, bendAngle_neg_one_one h, sub_zero] at h1

/-- The distance between the arc and the corner is small for small `δ`. -/
theorem tendsto_bendAngle_corner :
    Tendsto (fun δ => bendAngle δ (-1) 1 (2 * π / 3)) (𝓝 0) (𝓝 0) := by
  have hc : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    norm_num
  have h1 : (fun δ => bendAngle δ (-1) 1 (2 * π / 3)) =
      fun δ => slideAngle (1 - δ) (2 * π / 3) := by
    funext δ
    rw [bendAngle, bendTime_one, hc, bend_of_ge (by norm_num), neg_one_mul, neg_neg]
  have h2 : slideAngle (1 - 0) (2 * π / 3) = 0 := by
    rw [sub_zero]
    exact slideAngle_one (by rw [abs_of_pos (by positivity)]; linarith [pi_pos])
  have h3 : ContinuousAt (fun δ : ℝ => 1 - δ) 0 := by fun_prop
  have h4 : ContinuousAt (fun δ => slideAngle (1 - δ) (2 * π / 3)) 0 := by
    refine continuousAt_const.sub (continuousAt_const.mul (continuous_arctan.continuousAt.comp
      ((h3.mul continuousAt_const).div (continuousAt_const.add (h3.mul continuousAt_const)) ?_)))
    rw [hc]
    norm_num
  have h5 := h4.tendsto
  rwa [h2, ← h1] at h5

/-- **The end of the arc.**  A line of positive slope meets the arc of time `1` at a point over the
first side of the square, at one over the second side, or near the corner; here `r` is the distance
between the arc and the corner. -/
theorem arc_end {p q y T r : ℝ} (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : bendAngle δ (-1) 1 (2 * π / 3) = 2 * π * r) (hθ : |θ| ≤ π) (hy : 0 ≤ y)
    (h₁ : bendAngle δ 1 1 θ = 2 * π * (y + p * T))
    (h₂ : bendAngle δ (-1) 1 θ = 2 * π * (y - q * T)) :
    (T = y / q ∧ y < q / (2 * (p + q))) ∨ (T = (1 / 2 - y) / p ∧ q / (2 * (p + q)) < y) ∨
      (|y - q / (2 * (p + q))| ≤ r ∧ T < 1 / (2 * (p + q)) ∧
        1 / (2 * (p + q)) - 2 * r / (p + q) ≤ T) := by
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hm := monotone_bendAngle hδ hδ' h1 1
  have hm' := monotone_bendAngle hδ hδ' h1' 1
  have hπ := pi_pos
  have hpq : 0 < p + q := by positivity
  have hpos := bendAngle_pos_of_eq_pi (θ := θ) (s := 1) hδ hδ' h1
  rw [h₁, h₂] at hpos
  have hpos' : 1 / 2 = y + p * T → 0 < y - q * T := fun h => by
    have h3 := hpos (by rw [← h]; ring)
    exact pos_of_mul_pos_right h3 (by positivity)
  -- the first angle is at most `π`
  have hA : y + p * T ≤ 1 / 2 := by
    have h3 := hm (abs_le.1 hθ).2
    rw [h₁, bendAngle_pi] at h3
    nlinarith
  rcases le_or_gt θ 0 with h0 | h0
  · have h3 := hm h0
    have h4 := hm' h0
    rw [h₁, bendAngle_zero] at h3
    rw [h₂, bendAngle_zero] at h4
    have h5 : y + p * T ≤ 0 := by
      by_contra h
      nlinarith [mul_pos (mul_pos two_pos hπ) (not_le.1 h)]
    have h6 : y - q * T ≤ 0 := by
      by_contra h
      nlinarith [mul_pos (mul_pos two_pos hπ) (not_le.1 h)]
    have h7 : T = 0 := by nlinarith
    have h8 : y = 0 := by nlinarith
    left
    rw [h7, h8, zero_div]
    exact ⟨rfl, by positivity⟩
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rcases le_or_gt θ (π / 3) with h3 | h3
  · -- the second angle is `0`
    have h4 : y - q * T = 0 := by
      have h5 := bendAngle_neg_one_one (δ := δ) (θ := θ) (by rwa [abs_of_pos h0])
      rw [h₂] at h5
      exact (mul_eq_zero.1 h5).resolve_left h2π.ne'
    have h5 : T = y / q := by
      rw [eq_div_iff hq.ne']
      linarith
    refine .inl ⟨h5, ?_⟩
    have h6 : y + p * T < 1 / 2 := lt_of_le_of_ne hA fun h => (hpos' h.symm).ne' h4
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  rcases le_or_gt (2 * π / 3) θ with h4 | h4
  · -- the first angle is `π`
    have h5 : y + p * T = 1 / 2 := by
      have h6 := bendAngle_one_one (δ := δ) (θ := θ)
        (by rw [abs_of_nonneg (by linarith [(abs_le.1 hθ).2])]; linarith)
      rw [h₁] at h6
      exact mul_left_cancel₀ h2π.ne' (by linarith)
    refine .inr (.inl ⟨by rw [eq_div_iff hp.ne']; linarith, ?_⟩)
    have h6 := hpos' h5.symm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · -- near the corner
    have h5 : 0 ≤ y - q * T := by
      have h6 := hm' h0.le
      rw [h₂, bendAngle_zero] at h6
      exact nonneg_of_mul_nonneg_right h6 h2π
    have h6 : y - q * T ≤ r := by
      have h7 := hm' h4.le
      rw [h₂, hr] at h7
      exact le_of_mul_le_mul_left h7 h2π
    have h7 : 1 / 2 - r ≤ y + p * T := by
      have h8 := hm h3.le
      have h9 := bendAngle_neg_right δ (-1) 1 (π / 3)
      rw [neg_neg, show π - π / 3 = 2 * π / 3 by ring, hr] at h9
      rw [h₁, h9] at h8
      exact le_of_mul_le_mul_left (by linarith) h2π
    have h8 : (p + q) * T < 1 / 2 := by
      rcases hA.lt_or_eq with h9 | h9
      · linarith
      · linarith [hpos' h9.symm]
    refine .inr (.inr ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩)
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hp.le h5, mul_le_mul_of_nonneg_left h7 hq.le]
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h6 hp.le, mul_le_mul_of_nonneg_left hA hq.le]
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · rw [show 1 / (2 * (p + q)) - 2 * r / (p + q) = (1 / 2 - 2 * r) / (p + q) by field_simp,
        div_le_iff₀ hpq]
      linarith

/-- **The end of the arc, if the sides are bent far enough.**  A line of positive slope meets the
arc of time `1` where it meets two sides of a square, or near the corner. -/
theorem eventually_arc_end {p q r : ℝ} (hpq : 0 < p * q) (hr : 0 < r) (y : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ η ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ T,
      bendAngle δ 1 1 (2 * π * η) / (2 * π) = y + p * T →
      bendAngle δ (-1) 1 (2 * π * η) / (2 * π) = y - q * T →
      ∀ θ, |y + p * θ| ≤ 1 / 2 → 0 ≤ (y + p * θ) * (y - q * θ) →
        (y - q * θ = 0 → |y + p * θ| ≠ 1 / 2 → T = θ) ∧
        (|y + p * θ| = 1 / 2 → y - q * θ ≠ 0 → T = θ) ∧
        (|y + p * θ| = 1 / 2 → y - q * θ = 0 → T ≠ θ ∧ |T - θ| < r) := by
  have hodd : ∀ δ e η, bendAngle δ e 1 (2 * π * -η) / (2 * π) =
      -(bendAngle δ e 1 (2 * π * η) / (2 * π)) :=
    fun δ e t => by rw [mul_neg, bendAngle_neg, neg_div]
  wlog hp : 0 < p generalizing p q
  · have hp' : 0 < -p := neg_pos.2 ((not_lt.1 hp).lt_of_ne fun h => by simp [h] at hpq)
    filter_upwards [this (p := -p) (q := -q) (by linarith) hp'] with δ h η hη T e1 e2 θ h1 h2
    have h3 := h η hη (-T) (by linarith) (by linarith) (-θ) (by rwa [neg_mul_neg])
      (by rwa [neg_mul_neg, neg_mul_neg])
    rw [neg_mul_neg, neg_mul_neg, neg_inj, neg_sub_neg, abs_sub_comm] at h3
    exact ⟨h3.1, h3.2.1, fun h4 h5 => ⟨fun h6 => (h3.2.2 h4 h5).1 (by rw [h6]), (h3.2.2 h4 h5).2⟩⟩
  have hq : 0 < q := pos_of_mul_pos_right hpq hp.le
  wlog hy : 0 ≤ y generalizing y
  · filter_upwards [this (-y) (by linarith)] with δ h η hη T e1 e2 θ h1 h2
    have a1 : -y + p * -θ = -(y + p * θ) := by ring
    have a2 : -y - q * -θ = -(y - q * θ) := by ring
    have h3 := h (-η) ⟨by linarith [hη.2], by linarith [hη.1]⟩ (-T)
      (by rw [hodd, e1]; ring) (by rw [hodd, e2]; ring) (-θ) (by rwa [a1, abs_neg])
      (by rwa [a1, a2, neg_mul_neg])
    rw [a1, a2, abs_neg, neg_eq_zero, neg_ne_zero, neg_inj, neg_sub_neg, abs_sub_comm] at h3
    exact ⟨h3.1, h3.2.1, fun h4 h5 => ⟨fun h6 => (h3.2.2 h4 h5).1 (by rw [h6]), (h3.2.2 h4 h5).2⟩⟩
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hr' : Tendsto (fun δ => bendAngle δ (-1) 1 (2 * π / 3) / (2 * π)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_bendAngle_corner.div_const (2 * π)
    rw [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), y ≠ q / (2 * (p + q)) →
      bendAngle δ (-1) 1 (2 * π / 3) / (2 * π) < |y - q / (2 * (p + q))| := by
    by_cases h : y = q / (2 * (p + q))
    · exact Eventually.of_forall fun δ hne => absurd h hne
    · filter_upwards [hr'.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 h))] with δ hδ _ using hδ
  filter_upwards [h1, hr'.eventually_lt_const (show 0 < r * (p + q) / 2 by positivity),
    Ioo_mem_nhdsGT one_pos] with δ h1 h2 hδ η hη T e1 e2 θ hX hXY
  set ρ := bendAngle δ (-1) 1 (2 * π / 3) / (2 * π) with hρ
  have h3 := arc_end hp hq hδ.1 hδ.2.le (mul_div_cancel₀ _ hπ.ne').symm (θ := 2 * π * η) (by
    rw [abs_mul, abs_of_pos hπ]
    have := abs_le.2 hη
    nlinarith [pi_pos]) hy (((div_eq_iff hπ.ne').1 e1).trans (mul_comm _ _))
    (((div_eq_iff hπ.ne').1 e2).trans (mul_comm _ _))
  have hY : y - q * θ = 0 → 0 ≤ y + p * θ := fun h => by
    have : 0 ≤ θ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ q * θ) hq
    positivity
  have hpq' : 0 < p + q := by positivity
  -- the point over the first side of the square, over the second one, and at the corner
  have c1 : y - q * θ = 0 → |y + p * θ| ≠ 1 / 2 → y < q / (2 * (p + q)) := fun h h' => by
    have h4 := lt_of_le_of_ne hX h'
    rw [abs_of_nonneg (hY h)] at h4
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have c2 : |y + p * θ| = 1 / 2 → y - q * θ ≠ 0 →
      q / (2 * (p + q)) < y ∧ y + p * θ = 1 / 2 := fun h h' => by
    rcases eq_or_eq_neg_of_abs_eq h with h4 | h4
    · have h5 : 0 < y - q * θ := lt_of_le_of_ne (by rw [h4] at hXY; linarith) h'.symm
      refine ⟨?_, h4⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have h5 : y - q * θ ≤ 0 := by rw [h4] at hXY; linarith
      have h6 : θ < 0 := neg_of_mul_neg_right (by linarith : p * θ < 0) hp.le
      nlinarith
  have c3 : |y + p * θ| = 1 / 2 → y - q * θ = 0 →
      y = q / (2 * (p + q)) ∧ θ = 1 / (2 * (p + q)) := fun h h' => by
    rw [abs_of_nonneg (hY h')] at h
    have h5 : θ = 1 / (2 * (p + q)) := by
      rw [eq_div_iff (by positivity)]
      linarith
    refine ⟨?_, h5⟩
    rw [sub_eq_zero.1 h', h5, mul_one_div]
  have h4 : ¬ (y ≠ q / (2 * (p + q)) ∧ |y - q / (2 * (p + q))| ≤ ρ) :=
    fun h => (h1 h.1).not_ge h.2
  have h5 : 2 * ρ / (p + q) < r := by
    rw [div_lt_iff₀ hpq']
    linarith
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · have h6 := c1 h h'
    rcases h3 with ⟨e3, -⟩ | ⟨-, e4⟩ | ⟨e3, -⟩
    · rw [e3, sub_eq_zero.1 h, mul_div_cancel_left₀ _ hq.ne']
    · exact absurd e4 h6.not_gt
    · exact absurd ⟨h6.ne, e3⟩ h4
  · obtain ⟨h6, h7⟩ := c2 h h'
    rcases h3 with ⟨-, e4⟩ | ⟨e3, -⟩ | ⟨e3, -⟩
    · exact absurd e4 h6.not_gt
    · rw [e3, ← h7, add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']
    · exact absurd ⟨h6.ne', e3⟩ h4
  · obtain ⟨h6, h7⟩ := c3 h h'
    rcases h3 with ⟨-, e4⟩ | ⟨-, e4⟩ | ⟨-, e4, e5⟩
    · exact absurd h6 e4.ne
    · exact absurd h6 e4.ne'
    · rw [h7]
      exact ⟨e4.ne, abs_lt.2 ⟨by linarith, by linarith⟩⟩

end ComparisonTheorems.Walker.Sweep
