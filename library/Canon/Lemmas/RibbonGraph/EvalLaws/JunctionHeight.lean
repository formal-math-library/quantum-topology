import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The height of a junction

A smooth function with positive derivative that is prescribed, as an affine function, near the
two ends of an interval: the height at which an arc crossing a square is run after its junction
with the two legs outside the square.
-/

open scoped ContDiff

namespace RibbonGraphB

/-- For `lo < hi` and a function `Q` with positive derivative at `lo` and at `hi` there are a
smooth function `H` with positive derivative and a size `room > 0` with `2 * room ≤ hi - lo`
such that `H v = Q' lo * (v - lo)` for `v ≤ lo + room` and `H v = 1 - Q' hi * (hi - v)` for
`hi - room ≤ v`, the two slopes times `room` being at most `1 / 3`. -/
theorem exists_junctionHeight {Q : ℝ → ℝ} {lo hi : ℝ} (h : lo < hi) (h₀ : 0 < deriv Q lo)
    (h₁ : 0 < deriv Q hi) :
    ∃ (H : ℝ → ℝ) (room : ℝ), ContDiff ℝ ∞ H ∧ (∀ v, 0 < deriv H v) ∧ 0 < room ∧
      2 * room ≤ hi - lo ∧ (∀ v, v ≤ lo + room → H v = deriv Q lo * (v - lo)) ∧
      (∀ v, hi - room ≤ v → H v = 1 - deriv Q hi * (hi - v)) ∧ deriv Q lo * room ≤ 1 / 3 ∧
      deriv Q hi * room ≤ 1 / 3 := by
  set a₀ := deriv Q lo
  set a₁ := deriv Q hi
  set room : ℝ := min ((hi - lo) / 3) (min (1 / (3 * a₀)) (1 / (3 * a₁))) with hroom
  have hr0 : 0 < room := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hr1 : room ≤ (hi - lo) / 3 := min_le_left _ _
  have hr2 : room ≤ 1 / (3 * a₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : room ≤ 1 / (3 * a₁) := (min_le_right _ _).trans (min_le_right _ _)
  have ha₀ : a₀ * room ≤ 1 / 3 := by
    have := mul_le_mul_of_nonneg_left hr2 h₀.le
    rwa [show a₀ * (1 / (3 * a₀)) = 1 / 3 by field_simp] at this
  have ha₁ : a₁ * room ≤ 1 / 3 := by
    have := mul_le_mul_of_nonneg_left hr3 h₁.le
    rwa [show a₁ * (1 / (3 * a₁)) = 1 / 3 by field_simp] at this
  have hf : ContDiff ℝ ∞ fun v : ℝ => a₀ * (v - lo) := by fun_prop
  have hg : ContDiff ℝ ∞ fun v : ℝ => 1 - a₁ * (hi - v) := by fun_prop
  have hf' : ∀ v : ℝ, 0 < deriv (fun v : ℝ => a₀ * (v - lo)) v := by
    intro v
    have : HasDerivAt (fun v : ℝ => a₀ * (v - lo)) (a₀ * 1) v :=
      ((hasDerivAt_id v).sub_const lo).const_mul a₀
    rw [this.deriv, mul_one]
    exact h₀
  have hg' : ∀ v : ℝ, 0 < deriv (fun v : ℝ => 1 - a₁ * (hi - v)) v := by
    intro v
    have : HasDerivAt (fun v : ℝ => 1 - a₁ * (hi - v)) (0 - a₁ * (0 - 1)) v :=
      (hasDerivAt_const v (1 : ℝ)).sub
        (((hasDerivAt_const v hi).sub (hasDerivAt_id v)).const_mul a₁)
    rw [this.deriv]
    linarith
  obtain ⟨H, hH, hH', hHl, hHr⟩ := exists_smooth_increasing_glue hf hg hf' hg'
    (a := lo + room) (b := hi - room) (by linarith)
    (by
      have e₁ : a₀ * (lo + room - lo) = a₀ * room := by ring
      have e₂ : 1 - a₁ * (hi - (hi - room)) = 1 - a₁ * room := by ring
      simp only [e₁, e₂]
      linarith)
  exact ⟨H, room, hH, hH', hr0, by linarith, hHl, hHr, ha₀, ha₁⟩

end RibbonGraphB
