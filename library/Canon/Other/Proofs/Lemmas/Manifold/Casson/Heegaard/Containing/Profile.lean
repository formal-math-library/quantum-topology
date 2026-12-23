import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Profiles for shrinking a thickened surface

Two increasing functions of one variable: the first shrinks negative numbers and fixes those
from `1 / 8` on, the second squeezes the line into a small interval. They carry a thickened
surface into a bounded part of itself of small height.

## Main definitions

* `Canon.CassonHeegaard.radialProfile`
* `Canon.CassonHeegaard.heightProfile`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.CassonHeegaard

/-- An increasing function which divides by `8` below `0` and is the identity from `1 / 8` on. -/
def radialProfile (s : ℝ) : ℝ := s / 8 + 7 / 8 * (s * Real.smoothTransition (8 * s))

/-- An increasing function with values of absolute value below `1 / 8`. -/
def heightProfile (h : ℝ) : ℝ := Real.arctan h / 16

theorem contDiff_radialProfile : ContDiff ℝ ∞ radialProfile :=
  (contDiff_id.div_const 8).add (contDiff_const.mul (contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))))

theorem contDiff_heightProfile : ContDiff ℝ ∞ heightProfile :=
  Real.contDiff_arctan.div_const 16

theorem radialProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) : radialProfile s = s / 8 := by
  simp [radialProfile, Real.smoothTransition.zero_of_nonpos (show 8 * s ≤ 0 by linarith)]

theorem radialProfile_of_le {s : ℝ} (hs : 1 / 8 ≤ s) : radialProfile s = s := by
  rw [radialProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

@[simp]
theorem radialProfile_zero : radialProfile 0 = 0 := by simp [radialProfile]

@[simp]
theorem heightProfile_zero : heightProfile 0 = 0 := by simp [heightProfile]

theorem monotone_mul_smoothTransition :
    Monotone fun s : ℝ => s * Real.smoothTransition (8 * s) := by
  intro a b hab
  rcases le_total a 0 with ha | ha
  · simp only [Real.smoothTransition.zero_of_nonpos (show 8 * a ≤ 0 by linarith), mul_zero]
    rcases le_total b 0 with hb | hb
    · simp [Real.smoothTransition.zero_of_nonpos (show 8 * b ≤ 0 by linarith)]
    · exact mul_nonneg hb (Real.smoothTransition.nonneg _)
  · exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (ha.trans hab)

theorem deriv_radialProfile_pos (s : ℝ) : 0 < deriv radialProfile s := by
  have hg : DifferentiableAt ℝ (fun s : ℝ => s * Real.smoothTransition (8 * s)) s :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id))).differentiable (n := ∞) (by simp) s
  have h := ((hasDerivAt_id' s).div_const 8).add (hg.hasDerivAt.const_mul (7 / 8))
  rw [show radialProfile = (fun x : ℝ => x / 8) +
      fun x => 7 / 8 * (x * Real.smoothTransition (8 * x)) from rfl, h.deriv]
  exact add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by norm_num) monotone_mul_smoothTransition.deriv_nonneg)

theorem deriv_heightProfile_pos (h : ℝ) : 0 < deriv heightProfile h := by
  rw [show heightProfile = fun x => Real.arctan x / 16 from rfl,
    ((Real.hasDerivAt_arctan h).div_const 16).deriv]
  positivity

theorem strictMono_radialProfile : StrictMono radialProfile :=
  strictMono_of_deriv_pos deriv_radialProfile_pos

theorem strictMono_heightProfile : StrictMono heightProfile :=
  strictMono_of_deriv_pos deriv_heightProfile_pos

theorem abs_heightProfile_lt (h : ℝ) : |heightProfile h| < 1 / 8 := by
  have h₁ := Real.arctan_lt_pi_div_two h
  have h₂ := Real.neg_pi_div_two_lt_arctan h
  rw [heightProfile, abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  have h₃ : |Real.arctan h| < Real.pi / 2 := abs_lt.2 ⟨h₂, h₁⟩
  linarith [Real.pi_lt_four]

theorem neg_lt_radialProfile {s : ℝ} (hs : -1 < s) : -(1 / 8) < radialProfile s := by
  have h := strictMono_radialProfile hs
  rwa [radialProfile_of_nonpos (by norm_num), show (-1 : ℝ) / 8 = -(1 / 8) by norm_num] at h

end Canon.CassonHeegaard

end
