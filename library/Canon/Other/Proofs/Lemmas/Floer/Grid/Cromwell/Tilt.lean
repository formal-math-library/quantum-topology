import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Annulus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# The timetable of a horizontal segment and the tilt

A horizontal segment is run in the second half of a unit of time, symmetrically about its middle
and at a speed that vanishes nowhere inside. The tilt decreases only strictly inside that half,
so every small enough multiple of it keeps the angle increasing.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Canon.GridDiagram

/-- The fraction of a horizontal segment run by the time `f` of a unit. -/
def horizontalTime (f : ℝ) : ℝ := smoothTransition (2 * f - 1)

theorem horizontalTime_mem (f : ℝ) : horizontalTime f ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem horizontalTime_of_le_half {f : ℝ} (h : f ≤ 1 / 2) : horizontalTime f = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem horizontalTime_of_one_le {f : ℝ} (h : 1 ≤ f) : horizontalTime f = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem horizontalTime_three_quarters : horizontalTime (3 / 4) = 1 / 2 := by
  rw [horizontalTime, show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num, smoothTransition_half]

theorem horizontalTime_flip (f : ℝ) : horizontalTime (3 / 2 - f) = 1 - horizontalTime f := by
  have hd := smoothTransition.pos_denom (2 * f - 1)
  have hd' := smoothTransition.pos_denom (2 * (3 / 2 - f) - 1)
  rw [show (2 : ℝ) * (3 / 2 - f) - 1 = 1 - (2 * f - 1) by ring, sub_sub_cancel] at hd'
  simp only [horizontalTime, smoothTransition,
    show (2 : ℝ) * (3 / 2 - f) - 1 = 1 - (2 * f - 1) by ring, sub_sub_cancel]
  field_simp
  ring

theorem horizontalTime_contDiff : ContDiff ℝ ∞ horizontalTime :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem hasDerivAt_horizontalTime (f : ℝ) :
    HasDerivAt horizontalTime (deriv horizontalTime f) f :=
  (horizontalTime_contDiff.differentiable (by simp) f).hasDerivAt

theorem deriv_horizontalTime (f : ℝ) :
    deriv horizontalTime f = deriv smoothTransition (2 * f - 1) * 2 :=
  (HasDerivAt.comp f ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    (by simpa using ((hasDerivAt_id' f).const_mul (2 : ℝ)).sub_const 1)).deriv

theorem deriv_horizontalTime_nonneg (f : ℝ) : 0 ≤ deriv horizontalTime f := by
  rw [deriv_horizontalTime]
  exact mul_nonneg smoothTransition.monotone.deriv_nonneg two_pos.le

theorem deriv_horizontalTime_pos {f : ℝ} (h₀ : 1 / 2 < f) (h₁ : f < 1) :
    0 < deriv horizontalTime f := by
  rw [deriv_horizontalTime]
  exact mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) two_pos

theorem horizontalTime_strictMonoOn : StrictMonoOn horizontalTime (Icc (1 / 2) 1) :=
  fun a ha b hb h => smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

theorem hasDerivAt_sin_two_pi_mul (f : ℝ) :
    HasDerivAt (fun t => sin (2 * π * t)) (2 * π * cos (2 * π * f)) f := by
  simpa [mul_comm] using ((hasDerivAt_id' f).const_mul (2 * π)).sin

theorem annularTilt_add_int (s : ℝ) (m : ℤ) : annularTilt (s + m) = annularTilt s := by
  have h₁ : cos (2 * π * (s + m)) = cos (2 * π * s) := by
    rw [mul_add, show 2 * π * (m : ℝ) = m * (2 * π) by ring, cos_add_int_mul_two_pi]
  have h₂ : sin (4 * π * (s + m)) = sin (4 * π * s) := by
    rw [mul_add, show 4 * π * (m : ℝ) = (2 * m : ℤ) * (2 * π) by push_cast; ring,
      sin_add_int_mul_two_pi]
  simp only [annularTilt, h₁, h₂]

theorem annularTilt_fract (s : ℝ) : annularTilt (Int.fract s) = annularTilt s := by
  conv_rhs => rw [← Int.fract_add_floor s, annularTilt_add_int]

theorem annularTilt_one : annularTilt 1 = annularTilt 0 := by
  simpa using annularTilt_add_int 0 1

theorem annularTilt_contDiff : ContDiff ℝ ∞ annularTilt := by
  unfold annularTilt
  fun_prop

/-- A tilt of size at most `1` moves a point less than a fifth of a column. -/
theorem abs_mul_annularTilt_lt {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |κ * annularTilt s| < 1 / 5 := by
  have hp : 0 < π := pi_pos
  have hp' := pi_gt_d2
  have h₁ : |annularTilt s| < 1 / 5 := by
    rw [annularTilt]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_div, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos (by positivity : 0 < 8 * π)]
    calc |cos (2 * π * s)| / (2 * π) + |sin (4 * π * s)| / (8 * π)
        ≤ 1 / (2 * π) + 1 / (8 * π) := by
          gcongr
          · exact abs_cos_le_one _
          · exact abs_sin_le_one _
      _ < 1 / 5 := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity)
            (by norm_num)]
          nlinarith
  rw [abs_mul, abs_of_nonneg hκ.1]
  calc κ * |annularTilt s| ≤ 1 * |annularTilt s| := by gcongr; exact hκ.2
    _ < 1 / 5 := by linarith

theorem hasDerivAt_annularTilt (u : ℝ) :
    HasDerivAt annularTilt (sin (2 * π * u) + cos (4 * π * u) / 2) u := by
  have hp := pi_ne_zero
  have h₁ := (((hasDerivAt_id' u).const_mul (2 * π)).cos.neg).div_const (2 * π)
  have h₂ := (((hasDerivAt_id' u).const_mul (4 * π)).sin).div_const (8 * π)
  refine (h₁.add h₂).congr_deriv ?_
  field_simp
  ring

/-- The tilt climbs as long as the curve is above the plane. -/
theorem tiltSpeed_pos {u : ℝ} (h : 0 ≤ sin (2 * π * u)) :
    0 < sin (2 * π * u) + cos (4 * π * u) / 2 := by
  rw [show 4 * π * u = 2 * (2 * π * u) by ring, cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (2 * π * u), sin_le_one (2 * π * u)]

/-- A small enough tilt keeps the horizontal segments running forwards. -/
theorem exists_isSmallTilt : ∃ κ, IsSmallTilt κ := by
  set g : ℝ → ℝ := fun u => sin (2 * π * u) + cos (4 * π * u) / 2 with hg
  have hcont : Continuous g := by fun_prop
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, g u ≤ 0 → 0 < deriv horizontalTime u := fun u hu hle => by
    refine deriv_horizontalTime_pos (not_le.1 fun hl => ?_) (hu.2.lt_of_ne fun hl => ?_)
    · exact hle.not_gt (tiltSpeed_pos (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg two_pi_pos.le hu.1) (by nlinarith [pi_pos])))
    · exact hle.not_gt (tiltSpeed_pos (by rw [hl, mul_one, sin_two_pi]))
  obtain ⟨m, hm, hle⟩ :=
    (isCompact_Icc.inter_right (isClosed_le hcont continuous_const)).exists_forall_le'
      (horizontalTime_contDiff.continuous_deriv (by simp)).continuousOn
      (fun u hu => hpos u hu.1 hu.2)
  refine ⟨min 1 (m / 2), lt_min one_pos (by positivity), min_le_left _ _, fun u hu => ?_⟩
  rw [show (fun v => smoothTransition (2 * v - 1) + min 1 (m / 2) * annularTilt v) =
    fun v => horizontalTime v + min 1 (m / 2) * annularTilt v from rfl,
    ((hasDerivAt_horizontalTime u).fun_add ((hasDerivAt_annularTilt u).const_mul _)).deriv]
  have hκ : 0 < min 1 (m / 2) := lt_min one_pos (by positivity)
  rcases lt_or_ge 0 (g u) with hgu | hgu
  · exact add_pos_of_nonneg_of_pos (deriv_horizontalTime_nonneg u) (mul_pos hκ hgu)
  have hb : -(3 / 2) ≤ sin (2 * π * u) + cos (4 * π * u) / 2 := by
    linarith [neg_one_le_sin (2 * π * u), neg_one_le_cos (4 * π * u)]
  have := hle u ⟨hu, hgu⟩
  nlinarith [min_le_right 1 (m / 2)]

theorem IsSmallTilt.mem_Icc {κ : ℝ} (hk : IsSmallTilt κ) : κ ∈ Icc (0 : ℝ) 1 :=
  ⟨hk.1.le, hk.2.1⟩

theorem IsSmallTilt.mul_mem_Icc {κ u : ℝ} (hk : IsSmallTilt κ) (hu : u ∈ Icc (0 : ℝ) 1) :
    u * κ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 hk.1.le, mul_le_one₀ hu.2 hk.1.le hk.2.1⟩

/-- A small tilt keeps a segment across one column running forwards. -/
theorem IsSmallTilt.speed_pos {κ u : ℝ} (hk : IsSmallTilt κ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < deriv horizontalTime u + κ * (sin (2 * π * u) + cos (4 * π * u) / 2) := by
  have h := hk.2.2 u hu
  rwa [show (fun v => smoothTransition (2 * v - 1) + κ * annularTilt v) =
    fun v => horizontalTime v + κ * annularTilt v from rfl,
    ((hasDerivAt_horizontalTime u).fun_add ((hasDerivAt_annularTilt u).const_mul κ)).deriv] at h

end Canon.GridDiagram
