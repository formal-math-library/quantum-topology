/-
The rate at which the circles behind an edge are squeezed.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SqueezedStrip
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The rate of squeezing

Behind an edge the quarter turns change along the lines that leave the page. We find the rate, which
is constant between the edge and the neck.

## Main definition

* `SeibergWitten.HeegaardPlug.stripRate`: the rate.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The rate at which the quarter turn changes along the lines. -/
def stripRate (ν : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ := turnRate (ν p) (fderiv ℝ ν p (0, 1))

theorem turnRate_real_mul (ν ν' : ℂ) (a : ℝ) : turnRate ν (a * ν') = a * turnRate ν ν' := by
  apply Complex.ext <;> simp [turnRate] <;> ring

theorem contDiffOn_stripRate {ν : ℂ × ℝ → ℂ} {S : Set (ℂ × ℝ)} (hS : IsOpen S)
    (hν : ContDiffOn ℝ ∞ ν S) (h : ∀ p ∈ S, 0 < (ν p).im) : ContDiffOn ℝ ∞ (stripRate ν) S := by
  have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ ν p (0, 1)) S :=
    (hν.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine ((contDiffOn_inv_sqrt.comp hν h).mul ((contDiffOn_turnCoord.comp hν h).clm_apply h1)).congr
    fun p hp => ?_
  simp only [stripRate, turnRate_eq (h p hp), Function.comp, ofReal_inv]

namespace IsSqueezedStrip

variable {w δ k d μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} (H : IsSqueezedStrip w δ k d ν r) {z : ℂ}
  {t : ℝ}

include H

theorem stripRate_left (h1 : IsStripHeight k d μ D r h) (hz : |z.im| < δ)
    (ht : t < D - μ * (d + 1)) :
    stripRate (stripTurn μ ν h) (z, t) = (μ⁻¹ : ℝ) * stripRate ν (z, t / μ) := by
  have h2 : ((0 : ℂ), (1 : ℝ) / μ) = μ⁻¹ • ((0 : ℂ), (1 : ℝ)) := by simp
  rw [stripRate, H.fderiv_stripTurn_left h1 hz ht, H.stripTurn_eq h1 hz ht.le, stripRate, h2,
    map_smul, real_smul, turnRate_real_mul]

theorem stripRate_right (h1 : IsStripHeight k d μ D r h) (ht : μ < t) :
    stripRate (stripTurn μ ν h) (z, t) = (deriv h t / h t : ℝ) * I := by
  have h2 : stripTurn μ ν h (z, t) = h t * I := if_neg (not_lt.2 ht.le)
  rw [stripRate, H.fderiv_stripTurn_right h1 z ht, h2]
  apply Complex.ext <;> simp [turnRate]

theorem stripRate_page (hz : |z.im| < δ) (ht : t < 1 / 8) : stripRate ν (z, t) = 0 := by
  have h1 : (fun s : ℝ => ν ((z, t) + s • ((0 : ℂ), (1 : ℝ)))) =ᶠ[𝓝 0] fun _ => ν (z, 0) := by
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, t + s < 1 / 8 :=
      (Continuous.tendsto' (f := fun s : ℝ => t + s) (by fun_prop) 0 t (by simp)).eventually
        (gt_mem_nhds ht)
    filter_upwards [h2] with s hs
    simpa using H.turn_eq z (t + s) hz hs.le
  have h2 := ((H.contDiffOn_turn.contDiffAt ((isOpen_strip δ).mem_nhds (show (z, t) ∈ _ from
    ⟨hz, trivial⟩))).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt ((0 : ℂ), (1 : ℝ))
  have h3 : fderiv ℝ ν (z, t) (0, 1) = 0 :=
    HasDerivAt.unique h2 ((hasDerivAt_const 0 (ν (z, 0))).congr_of_eventuallyEq h1)
  rw [stripRate, h3]
  simp [turnRate]

theorem stripRate_eq_exp (h1 : IsStripHeight k d μ D r h) (ht : t ∈ Ioo μ (D - μ * (d + 1))) :
    stripRate (stripTurn μ ν h) (z, t) = (-2 / μ : ℝ) * I := by
  have h2 : h =ᶠ[𝓝 t] fun t => k * Real.exp (-2 * t / μ) := by
    filter_upwards [gt_mem_nhds ht.2] with s hs using H.height_eq_exp h1 (le_of_lt hs)
  have h3 : HasDerivAt (fun t => k * Real.exp (-2 * t / μ)) (-2 / μ * h t) t := by
    rw [h2.eq_of_nhds]
    refine ((((hasDerivAt_id t).const_mul (-2)).div_const μ).exp.const_mul k).congr_deriv ?_
    simp
    ring
  rw [H.stripRate_right h1 ht.1, h2.deriv_eq, h3.deriv,
    mul_div_cancel_right₀ _ (H.height_apply_pos h1 t).ne']

theorem exists_stripRate_bound : ∃ C, 1 ≤ C ∧ ∀ z t, |z.im| ≤ δ / 2 → t ∈ Icc 0 1 →
    ∀ a : ℂ, ‖fderiv ℝ (stripRate ν) (z, t) (a, 0)‖ ≤ C * ‖a‖ := by
  have h1 := contDiffOn_stripRate (isOpen_strip δ) H.contDiffOn_turn fun p hp =>
    H.turn_pos p.1 p.2 hp.1
  obtain ⟨C, hC⟩ := exists_norm_le_of_strip H.period_pos H.width_pos
    (h1.continuousOn_fderiv_of_isOpen (isOpen_strip δ) (by simp)) fun z t _ =>
      fderiv_add_period (fun z t => by
        rw [stripRate, stripRate, H.add_period, fderiv_add_period H.add_period]) z t
  refine ⟨max 1 C, le_max_left _ _, fun z t hz ht a => ?_⟩
  refine (ContinuousLinearMap.le_of_opNorm_le _ ((hC z t hz ht).trans
    (le_max_right 1 C)) _).trans ?_
  gcongr
  simp

end IsSqueezedStrip

end SeibergWitten.HeegaardPlug
