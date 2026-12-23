/-
A radial map of the plane that opens a hole at the origin and is the identity away from it.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Opening a hole at the origin of the plane

The map `openHole` multiplies a point `z ≠ 0` so that its norm `r` becomes `holeRadius r`, a
strictly increasing function which is `1 / 5 + r / 2` for `r ≤ 9 / 20` and `r` for `r ≥ 4 / 5`.
It sends the punctured plane injectively, with bijective derivative, outside the closed disc of
radius `1 / 5`, and fixes the points of norm at least `4 / 5`.  The map `openHoleFill η` agrees
with it outside the disc of radius `η` and is linear inside, so that it is a continuous
injective map of the whole plane.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QuantumRep.TorusPush

/-- The weight `1` up to `9 / 20`, `0` from `4 / 5` on, decreasing and smooth between. -/
def holeWeight (r : ℝ) : ℝ :=
  Real.smoothTransition ((4 / 5 - r) / (7 / 20))

/-- The new distance from the origin of a point at distance `r`. -/
def holeRadius (r : ℝ) : ℝ :=
  r + holeWeight r * (1 / 5 - r / 2)

/-- The radial map of the punctured plane with the radius function `holeRadius`; it is `0` at
`0`. -/
def openHole (z : ℂ) : ℂ :=
  (holeRadius ‖z‖ / ‖z‖) • z

/-- The map `openHole` with the disc of radius `η` filled by a linear map. -/
def openHoleFill (η : ℝ) (z : ℂ) : ℂ :=
  (holeRadius (max η ‖z‖) / max η ‖z‖) • z

/-- The weight is smooth. -/
theorem contDiff_holeWeight : ContDiff ℝ ∞ holeWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The weight is antitone. -/
theorem antitone_holeWeight : Antitone holeWeight := fun _ _ h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))

/-- The weight is `1` up to `9 / 20`. -/
theorem holeWeight_of_le {r : ℝ} (h : r ≤ 9 / 20) : holeWeight r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The weight is `0` from `4 / 5` on. -/
theorem holeWeight_of_ge {r : ℝ} (h : 4 / 5 ≤ r) : holeWeight r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by norm_num))

/-- Near the origin the radius function is affine. -/
theorem holeRadius_of_le {r : ℝ} (h : r ≤ 9 / 20) : holeRadius r = 1 / 5 + r / 2 := by
  rw [holeRadius, holeWeight_of_le h]
  ring

/-- Far from the origin the radius is kept. -/
theorem holeRadius_of_ge {r : ℝ} (h : 4 / 5 ≤ r) : holeRadius r = r := by
  rw [holeRadius, holeWeight_of_ge h, zero_mul, add_zero]

/-- The radius function is strictly increasing. -/
theorem strictMono_holeRadius : StrictMono holeRadius := by
  have low : ∀ x y : ℝ, x < y → y ≤ 9 / 20 → holeRadius x < holeRadius y := by
    intro x y hxy hy
    rw [holeRadius_of_le hy, holeRadius_of_le (hxy.le.trans hy)]
    linarith
  have high : ∀ x y : ℝ, x < y → 9 / 20 ≤ x → holeRadius x < holeRadius y := by
    intro x y hxy hx
    have h1 : holeWeight y ≤ holeWeight x := antitone_holeWeight hxy.le
    have h2 : holeWeight y ≤ 1 := Real.smoothTransition.le_one _
    have h3 : 0 ≤ (holeWeight x - holeWeight y) * (x / 2 - 1 / 5) :=
      mul_nonneg (sub_nonneg.2 h1) (by linarith)
    have h4 : holeWeight y * (y - x) ≤ 1 * (y - x) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    unfold holeRadius
    linarith
  intro x y hxy
  rcases le_or_gt y (9 / 20) with hy | hy
  · exact low x y hxy hy
  rcases le_or_gt (9 / 20) x with hx | hx
  · exact high x y hxy hx
  exact (low x _ hx le_rfl).trans (high _ y hy le_rfl)

/-- The radius function is more than `1 / 5` at positive radii. -/
theorem one_fifth_lt_holeRadius {r : ℝ} (h : 0 < r) : 1 / 5 < holeRadius r := by
  have h0 := holeRadius_of_le (show (0 : ℝ) ≤ 9 / 20 by norm_num)
  rw [zero_div, add_zero] at h0
  exact h0 ▸ strictMono_holeRadius h

/-- The radius function is smooth. -/
theorem contDiff_holeRadius : ContDiff ℝ ∞ holeRadius :=
  contDiff_id.add (contDiff_holeWeight.mul (contDiff_const.sub (contDiff_id.div_const _)))

/-- The radius function has positive derivative. -/
theorem deriv_holeRadius_pos (r : ℝ) : 0 < deriv holeRadius r := by
  rcases lt_or_ge r (9 / 20) with h | h
  · have he : holeRadius =ᶠ[𝓝 r] fun x => 1 / 5 + x / 2 := by
      filter_upwards [Iio_mem_nhds h] with x hx using holeRadius_of_le hx.le
    rw [he.deriv_eq]
    simp
  · have hw : HasDerivAt holeWeight (deriv holeWeight r) r :=
      (contDiff_holeWeight.differentiable (by simp) r).hasDerivAt
    have hw0 : deriv holeWeight r ≤ 0 := antitone_holeWeight.deriv_nonpos
    have hd : HasDerivAt holeRadius
        (1 + (deriv holeWeight r * (1 / 5 - r / 2) + holeWeight r * (-(1 / 2)))) r :=
      (hasDerivAt_id r).add (hw.mul (((hasDerivAt_id r).div_const 2).const_sub (1 / 5)))
    rw [hd.deriv]
    have h2 : holeWeight r ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hw0 (show 1 / 5 - r / 2 ≤ 0 by linarith)]

/-- The radius of the image of a point. -/
theorem norm_openHole {z : ℂ} (hz : z ≠ 0) : ‖openHole z‖ = holeRadius ‖z‖ := by
  have h := norm_pos_iff.2 hz
  have h' := one_fifth_lt_holeRadius h
  rw [openHole, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h.le),
    div_mul_cancel₀ _ h.ne']

/-- Points of norm at least `4 / 5` are fixed. -/
theorem openHole_of_ge {z : ℂ} (h : 4 / 5 ≤ ‖z‖) : openHole z = z := by
  rw [openHole, holeRadius_of_ge h, div_self (by linarith), one_smul]

/-- Outside the disc of radius `η` the filled map is `openHole`. -/
theorem openHoleFill_of_le {η : ℝ} {z : ℂ} (h : η ≤ ‖z‖) : openHoleFill η z = openHole z := by
  rw [openHoleFill, openHole, max_eq_right h]

/-- The filled map is continuous. -/
theorem continuous_openHoleFill {η : ℝ} (hη : 0 < η) : Continuous (openHoleFill η) := by
  have hm : Continuous fun z : ℂ => max η ‖z‖ := continuous_const.max continuous_norm
  exact ((contDiff_holeRadius.continuous.comp hm).div hm
    fun z => (lt_max_of_lt_left hη).ne').smul continuous_id

/-- The norm of a value of the filled map. -/
theorem norm_openHoleFill {η : ℝ} (hη : 0 < η) (z : ℂ) :
    ‖openHoleFill η z‖ = holeRadius (max η ‖z‖) / max η ‖z‖ * ‖z‖ := by
  have hm : 0 < max η ‖z‖ := lt_max_of_lt_left hη
  have := one_fifth_lt_holeRadius hm
  rw [openHoleFill, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hm.le)]

/-- The filled map is injective. -/
theorem injective_openHoleFill {η : ℝ} (hη : 0 < η) : Function.Injective (openHoleFill η) := by
  have hmono : ∀ z w : ℂ, ‖z‖ < ‖w‖ → ‖openHoleFill η z‖ < ‖openHoleFill η w‖ := by
    intro z w h
    rw [norm_openHoleFill hη, norm_openHoleFill hη]
    have hη' := one_fifth_lt_holeRadius hη
    rcases le_or_gt ‖w‖ η with hw | hw
    · rw [max_eq_left (h.le.trans hw), max_eq_left hw]
      exact mul_lt_mul_of_pos_left h (div_pos (by linarith) hη)
    rw [max_eq_right hw.le, div_mul_cancel₀ _ (hη.trans hw).ne']
    rcases le_or_gt η ‖z‖ with hz | hz
    · rw [max_eq_right hz, div_mul_cancel₀ _ (hη.trans_le hz).ne']
      exact strictMono_holeRadius h
    · rw [max_eq_left hz.le]
      refine lt_of_lt_of_le ?_ (strictMono_holeRadius.monotone hw.le)
      calc holeRadius η / η * ‖z‖ < holeRadius η / η * η :=
            mul_lt_mul_of_pos_left hz (div_pos (by linarith) hη)
        _ = holeRadius η := div_mul_cancel₀ _ hη.ne'
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by
    rcases lt_trichotomy ‖z‖ ‖w‖ with h1 | h1 | h1
    · exact absurd (congrArg norm h) (hmono z w h1).ne
    · exact h1
    · exact absurd (congrArg norm h) (hmono w z h1).ne'
  have hm : 0 < max η ‖w‖ := lt_max_of_lt_left hη
  have := one_fifth_lt_holeRadius hm
  rw [openHoleFill, openHoleFill, hn] at h
  exact smul_right_injective ℂ (div_pos (by linarith) hm).ne' h

/-- The map `openHole` is smooth away from the origin. -/
theorem contDiffAt_openHole {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ openHole z :=
  ((contDiff_holeRadius.contDiffAt.comp z (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz)
    (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- The derivative of `openHole` away from the origin is bijective. -/
theorem bijective_fderiv_openHole {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (fderiv ℝ openHole z) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ (n := ∞) hz).differentiableAt (by simp)).hasFDerivAt
  have hLz : fderiv ℝ (fun w : ℂ => ‖w‖) z z = ‖z‖ :=
    ((contDiffAt_norm ℝ (n := ∞) hz).differentiableAt (by simp)).fderiv_norm_self
  have hh : HasDerivAt holeRadius (deriv holeRadius ‖z‖) ‖z‖ :=
    (contDiff_holeRadius.differentiable (by simp) _).hasDerivAt
  set d : ℝ := (deriv holeRadius ‖z‖ * ‖z‖ - holeRadius ‖z‖ * 1) / ‖z‖ ^ 2 with hd
  have hg : HasDerivAt (fun r => holeRadius r / r) d ‖z‖ := hh.div (hasDerivAt_id _) hr.ne'
  have hF : HasFDerivAt openHole
      ((holeRadius ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
        (d • fderiv ℝ (fun w : ℂ => ‖w‖) z).smulRight z) z :=
    (hg.comp_hasFDerivAt z hn).smul (hasFDerivAt_id z)
  rw [hF.fderiv]
  have hinj : Function.Injective
      ((holeRadius ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
        (d • fderiv ℝ (fun w : ℂ => ‖w‖) z).smulRight z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hq : holeRadius ‖z‖ / ‖z‖ ≠ 0 :=
      (div_pos (by linarith [one_fifth_lt_holeRadius hr]) hr).ne'
    set L := fderiv ℝ (fun w : ℂ => ‖w‖) z
    have hv' : (holeRadius ‖z‖ / ‖z‖) • v + (d * L v) • z = 0 := by simpa using hv
    have h1 := congrArg L hv'
    rw [map_add, map_smul, map_smul, map_zero, hLz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : deriv holeRadius ‖z‖ * L v = 0 := by
      rw [← h1, hd]
      field_simp
      ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (deriv_holeRadius_pos _).ne'
    · rw [h3, mul_zero, zero_smul, add_zero] at hv'
      exact (smul_eq_zero.1 hv').resolve_left hq
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap)).1 hinj⟩

end QuantumRep.TorusPush
