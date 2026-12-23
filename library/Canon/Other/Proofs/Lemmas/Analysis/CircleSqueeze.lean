import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-!
# Squeezing every circle about the origin towards a point

On the circle of radius `r` the squeeze by `α : ℝ → ℂ`, `‖α‖ < 1`, is the automorphism of the
disc with parameter `α r`. It keeps the norm and is undone by the squeeze by `-α`.

## Main definitions

* `Canon.circleSqueeze`

## Main results

* `Canon.circleSqueeze_neg_circleSqueeze`, `Canon.contDiff_circleSqueeze`,
  `Canon.bijective_fderiv_circleSqueeze`, `Canon.norm_circleSqueeze_add_le`
-/

noncomputable section

open Complex Filter Topology Set Function
open scoped ComplexConjugate ContDiff

namespace Canon

/-- The point `w` moved along its circle by the automorphism of the disc with parameter
`α ‖w‖`. -/
def circleSqueeze (α : ℝ → ℂ) (w : ℂ) : ℂ :=
  ‖w‖ * ((w - α ‖w‖ * ‖w‖) / (‖w‖ - conj (α ‖w‖) * w))

variable {α : ℝ → ℂ}

@[simp]
theorem circleSqueeze_zero : circleSqueeze α 0 = 0 := by simp [circleSqueeze]

/-- The denominator of the squeeze has no zero but the origin. -/
theorem circleSqueeze_denom_ne_zero (hα : ∀ r, ‖α r‖ < 1) {w : ℂ} (hw : w ≠ 0) :
    (‖w‖ : ℂ) - conj (α ‖w‖) * w ≠ 0 := fun h => by
  have h' := congrArg (‖·‖) (sub_eq_zero.1 h)
  simp only [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg w)] at h'
  nlinarith [hα ‖w‖, norm_pos_iff.2 hw]

/-- The squeeze keeps the norm. -/
theorem norm_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) (w : ℂ) : ‖circleSqueeze α w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hd := circleSqueeze_denom_ne_zero hα hw
  set a := α ‖w‖
  set r := ‖w‖ with hr
  have hww : conj w * w = (r : ℂ) * r := by
    rw [conj_mul', sq]
  have hnum : ‖w - a * r‖ * r = ‖(r : ℂ) - conj a * w‖ * r := by
    have e : conj w * (w - a * r) = conj ((r : ℂ) - conj a * w) * r := by
      simp only [map_sub, map_mul, conj_conj, conj_ofReal]
      linear_combination hww
    have h' := congrArg (‖·‖) e
    simp only [norm_mul, norm_conj, norm_real, Real.norm_of_nonneg (norm_nonneg w), hr] at h'
    rw [mul_comm] at h'
    rw [hr]
    exact h'
  rw [circleSqueeze, norm_mul, norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg w),
    mul_right_cancel₀ (norm_ne_zero_iff.2 hw) hnum, div_self (norm_ne_zero_iff.2 hd), mul_one]

/-- Where the parameter vanishes the squeeze is the identity. -/
theorem circleSqueeze_eq_self {w : ℂ} (h : α ‖w‖ = 0) : circleSqueeze α w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [circleSqueeze, h, zero_mul, sub_zero, map_zero, zero_mul, sub_zero,
    mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]

/-- The squeeze by the opposite parameter undoes the squeeze. -/
theorem circleSqueeze_neg_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) (w : ℂ) :
    circleSqueeze (-α) (circleSqueeze α w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hd := circleSqueeze_denom_ne_zero hα hw
  have hn := norm_circleSqueeze hα w
  conv_lhs => rw [circleSqueeze, hn]
  rw [circleSqueeze]
  set a := α ‖w‖ with ha
  set r := ‖w‖
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have ha1 : (1 : ℂ) - conj a * a ≠ 0 := fun h => by
    rw [conj_mul', sub_eq_zero] at h
    norm_cast at h
    nlinarith [hα r, norm_nonneg a, ha ▸ (rfl : ‖a‖ = ‖α r‖)]
  have e1 : (r : ℂ) * ((w - a * r) / (r - conj a * w)) - -a * r =
      r * (w * (1 - conj a * a)) / (r - conj a * w) := by
    rw [mul_div_assoc', eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  have e2 : (r : ℂ) - conj (-a) * (r * ((w - a * r) / (r - conj a * w))) =
      r * (r * (1 - conj a * a)) / (r - conj a * w) := by
    rw [map_neg, mul_div_assoc', mul_div_assoc', eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  rw [show (-α) r = -a from rfl, e1, e2, div_div_div_cancel_right₀ hd]
  field_simp

/-- The squeeze is injective. -/
theorem injective_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) : Injective (circleSqueeze α) :=
  LeftInverse.injective (g := circleSqueeze (-α)) (circleSqueeze_neg_circleSqueeze hα)

/-- The squeeze is surjective. -/
theorem surjective_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) : Surjective (circleSqueeze α) := fun w =>
  ⟨circleSqueeze (-α) w, by
    simpa using circleSqueeze_neg_circleSqueeze (α := -α) (by simpa using hα) w⟩

/-- If the parameter vanishes near the centre, the squeeze is smooth. -/
theorem contDiff_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) (hc : ContDiff ℝ ∞ α) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ r ≤ ε, α r = 0) : ContDiff ℝ ∞ (circleSqueeze α) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with v hv
    exact circleSqueeze_eq_self (h0 _ (by simpa using (mem_ball_zero_iff.1 hv).le))
  have hr : ContDiffAt ℝ ∞ (fun v : ℂ => (‖v‖ : ℂ)) w :=
    ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  have ha : ContDiffAt ℝ ∞ (fun v : ℂ => α ‖v‖) w :=
    hc.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  exact hr.mul ((contDiffAt_id.sub (ha.mul hr)).mul
    ((hr.sub ((conjCLE.contDiff.contDiffAt.comp w ha).mul contDiffAt_id)).inv
      (circleSqueeze_denom_ne_zero hα hw)))

/-- If the parameter vanishes near the centre, the differential of the squeeze is bijective. -/
theorem bijective_fderiv_circleSqueeze (hα : ∀ r, ‖α r‖ < 1) (hc : ContDiff ℝ ∞ α) {ε : ℝ}
    (hε : 0 < ε) (h0 : ∀ r ≤ ε, α r = 0) (w : ℂ) :
    Bijective (fderiv ℝ (circleSqueeze α) w) := by
  have hd := (contDiff_circleSqueeze hα hc hε h0).differentiable (by simp) w
  have hd' := (contDiff_circleSqueeze (α := -α) (by simpa using hα) hc.neg hε
    fun r hr => by simp [h0 r hr]).differentiable (by simp) (circleSqueeze α w)
  have hid : circleSqueeze (-α) ∘ circleSqueeze α = id :=
    funext (circleSqueeze_neg_circleSqueeze hα)
  have h := fderiv_comp w hd' hd
  rw [hid, fderiv_id] at h
  have hinj : Injective (fderiv ℝ (circleSqueeze α) w) := fun u v huv => by
    have hu := DFunLike.congr_fun h u
    have hv := DFunLike.congr_fun h v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [hu, hv, huv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
    (f := (fderiv ℝ (circleSqueeze α) w : ℂ →ₗ[ℝ] ℂ))).1 hinj⟩

/-- A squeeze by almost the unit `η` takes the directions away from `η` close to `-η`. -/
theorem norm_circleSqueeze_add_le (hα : ∀ r, ‖α r‖ < 1) {η : ℂ} (hη : ‖η‖ = 1) {s c : ℝ}
    (hs : s ≤ 1) (hsc : 1 - s ≤ c) {w : ℂ} (hw : w ≠ 0) (hαw : α ‖w‖ = s * η)
    (hfar : 2 * c * ‖w‖ ≤ ‖w - η * ‖w‖‖) :
    c * ‖circleSqueeze α w + η * ‖w‖‖ ≤ 2 * (1 - s) * ‖w‖ := by
  have hd := circleSqueeze_denom_ne_zero hα hw
  rw [circleSqueeze, hαw] at *
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.2 hw
  have hηη : conj η * η = 1 := by rw [conj_mul', hη]; simp
  have hden : c * r ≤ ‖(r : ℂ) - conj ((s : ℂ) * η) * w‖ := by
    have e : η * ((r : ℂ) - conj ((s : ℂ) * η) * w) = -(w - η * r) + (1 - s : ℝ) * w := by
      simp only [map_mul, conj_ofReal, ofReal_sub, ofReal_one]
      linear_combination -((s : ℂ) * w) * hηη
    have h := congrArg (‖·‖) e
    simp only [norm_mul, hη, one_mul] at h
    rw [h]
    have h2 := norm_sub_norm_le (-(w - η * r)) (-((1 - s : ℝ) * w))
    rw [sub_neg_eq_add, norm_neg, norm_neg, norm_mul, norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 hs)] at h2
    nlinarith
  have e : (r : ℂ) * ((w - (s : ℂ) * η * r) / ((r : ℂ) - conj ((s : ℂ) * η) * w)) + η * r =
      (r : ℂ) * ((1 - s : ℝ) * (w + η * r)) / ((r : ℂ) - conj ((s : ℂ) * η) * w) := by
    rw [mul_div_assoc', eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    simp only [map_mul, conj_ofReal, ofReal_sub, ofReal_one]
    linear_combination -((r : ℂ) * s * w) * hηη
  have hnum : ‖w + η * r‖ ≤ 2 * r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hη, one_mul, norm_real, Real.norm_of_nonneg hr.le]
    linarith
  rw [e, norm_div, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (sub_nonneg.2 hs), ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 hd)]
  calc c * (r * ((1 - s) * ‖w + η * r‖)) ≤ c * (r * ((1 - s) * (2 * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnum (by linarith)) hr.le) (by linarith)
    _ = 2 * (1 - s) * r * (c * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by have := sub_nonneg.2 hs; positivity)

end Canon

end
