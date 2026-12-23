import Canon.Models.TangleStacking.StraightZone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The smooth transition is symmetric: `σ x + σ (1 - x) = 1`. -/
theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self (Real.smoothTransition.pos_denom x).ne']

/-- The smooth transition has mean `½` on `[0, 1]`. -/
theorem integral_smoothTransition : ∫ x in (0 : ℝ)..1, Real.smoothTransition x = 1 / 2 := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hc' : Continuous fun x : ℝ => Real.smoothTransition (1 - x) :=
    hc.comp (continuous_const.sub continuous_id)
  have h1 : ∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x) =
      ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => Real.smoothTransition x) 1]
    norm_num
  have h2 : ∫ x in (0 : ℝ)..1, (Real.smoothTransition x + Real.smoothTransition (1 - x)) = 1 := by
    simp only [smoothTransition_add_one_sub]
    simp
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
    h1] at h2
  linarith

/-- The smoothed corner `x ↦ ∫₀ˣ σ(t / w) dt`. -/
def corner (w x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.smoothTransition (t / w)

/-- The rescaled smooth transition is continuous. -/
theorem continuous_smoothTransition_div (w : ℝ) :
    Continuous fun t : ℝ => Real.smoothTransition (t / w) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const w)

/-- The derivative of the smoothed corner is `σ(x / w)`. -/
theorem hasDerivAt_corner (w x : ℝ) :
    HasDerivAt (corner w) (Real.smoothTransition (x / w)) x :=
  ((continuous_smoothTransition_div w).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The derivative of the smoothed corner, as a function. -/
theorem deriv_corner (w : ℝ) : deriv (corner w) = fun x => Real.smoothTransition (x / w) :=
  funext fun x => (hasDerivAt_corner w x).deriv

/-- The smoothed corner is smooth. -/
theorem contDiff_corner (w : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (corner w) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_corner w x).differentiableAt, ?_⟩
  rw [deriv_corner]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const w)

/-- The smoothed corner vanishes on `x ≤ 0`. -/
theorem corner_of_nonpos {w x : ℝ} (hw : 0 < w) (hx : x ≤ 0) : corner w x = 0 := by
  unfold corner
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · intro t ht
    rw [Set.uIcc_of_ge hx] at ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hw.le)

/-- The smoothed corner is `x - w/2` on `x ≥ w`. -/
theorem corner_of_ge {w x : ℝ} (hw : 0 < w) (hx : w ≤ x) : corner w x = x - w / 2 := by
  unfold corner
  have hc := continuous_smoothTransition_div w
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 w)
    (hc.intervalIntegrable w x)]
  have h1 : ∫ t in (0 : ℝ)..w, Real.smoothTransition (t / w) = w / 2 := by
    rw [intervalIntegral.integral_comp_div (f := Real.smoothTransition) hw.ne', zero_div,
      div_self hw.ne', integral_smoothTransition, smul_eq_mul]
    ring
  have h2 : ∫ t in w..x, Real.smoothTransition (t / w) = x - w := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).2 (by linarith [ht.1]))
  rw [h1, h2]
  ring

/-- The slope of the smoothed corner lies in `[0, 1]`. -/
theorem deriv_corner_mem (w x : ℝ) :
    0 ≤ deriv (corner w) x ∧ deriv (corner w) x ≤ 1 := by
  rw [deriv_corner]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end TangleStacking
