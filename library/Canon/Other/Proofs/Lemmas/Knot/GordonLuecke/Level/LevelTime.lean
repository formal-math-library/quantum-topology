import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelChart

/-!
# The time of a level

The height of a level chart is a homeomorphism from the times onto the heights other than the
poles', with the logarithmic radius as inverse.

## Main definitions

* `Canon.GordonLuecke.logRadius`, `Canon.GordonLuecke.levelHeightHomeomorph`
-/

noncomputable section

open Set

namespace Canon.GordonLuecke

open ThinPosition

/-- The logarithmic radius of the level of height `r`. -/
def logRadius (r : ℝ) : ℝ := Real.log ((1 + r) / (1 - r)) / 2

theorem levelHeight_logRadius {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    levelHeight (logRadius r) = r := by
  have h1 : (0 : ℝ) < 1 - r := by linarith [hr.2]
  have h2 : (0 : ℝ) < (1 + r) / (1 - r) := div_pos (by linarith [hr.1]) h1
  rw [levelHeight, logRadius, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h2]
  field_simp
  ring

/-- The height of a level chart as a function of the time, onto the open interval of the heights
other than the poles'. -/
def levelHeightHomeomorph : OpenPartialHomeomorph ℝ ℝ where
  toFun := levelHeight
  invFun := logRadius
  source := univ
  target := Ioo (-1) 1
  map_source' y _ := by
    have h1 : (0 : ℝ) < 2 / (Real.exp (2 * y) + 1) := by positivity
    have h2 : 2 / (Real.exp (2 * y) + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Real.exp_pos (2 * y)]
    constructor <;> simp only [levelHeight] <;> linarith
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    have h : (1 + levelHeight y) / (1 - levelHeight y) = Real.exp (2 * y) := by
      have := Real.exp_pos (2 * y)
      simp only [levelHeight]
      field_simp
      ring
    simp [logRadius, h]
  right_inv' _ ha := levelHeight_logRadius ha
  open_source := isOpen_univ
  open_target := isOpen_Ioo
  continuousOn_toFun := contDiff_levelHeight.continuous.continuousOn
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun a : ℝ => (1 + a) / (1 - a)) (Ioo (-1 : ℝ) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun a ha => (sub_pos.2 ha.2).ne'
    exact (h1.log fun a ha =>
      (div_pos (by linarith [ha.1] : 0 < 1 + a) (sub_pos.2 ha.2)).ne').div_const 2

end Canon.GordonLuecke

end
