/-
First lemmas: the slices of solutions in tubes.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The slices of solutions in tubes: first lemmas
-/

open Complex Set Filter Metric MeasureTheory Topology ContinuousLog StableMappingClass.Moduli
  SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ d : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {g : ℂ → ℝ}

/-- A winding number on an annulus. -/
theorem HasWinding.hasLogOn {m : ℤ} {r r' : ℝ} {α : ℂ → ℂ} (hr : 0 < r) (h : HasWinding m r r' α)
    (hα : ContinuousOn α (annulus r r')) (h0 : ∀ z ∈ annulus r r', α z ≠ 0) :
    HasLogOn (fun z => α z * z ^ (-m)) (annulus r r') := by
  obtain ⟨θ, hθ, h1⟩ := h
  have hz (z : ℂ) (h : z ∈ annulus r r') : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr.trans h.1).ne'
  refine ⟨fun z => Real.log ‖α z‖ - m * Real.log ‖z‖ + I * θ z, ?_, fun z hz' => ?_⟩
  · refine ((continuous_ofReal.comp_continuousOn (hα.norm.log fun z hz => norm_ne_zero_iff.2
      (h0 z hz))).sub (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
        (continuous_norm.continuousOn.log fun z hz => (hr.trans hz.1).ne')))).add
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn
          (hθ.mono fun z hz => ⟨hz.1.le, hz.2⟩)))
  · have h2 := hz z hz'
    have h3 : z ≠ 0 := norm_ne_zero_iff.1 (hr.trans hz'.1).ne'
    rw [exp_add, exp_sub, exp_int_mul, ← ofReal_exp, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h0 z hz')), Real.exp_log (norm_pos_iff.2 h3)]
    have h6 : α z * z ^ (-m) = ‖α z‖ * (z / ‖z‖) ^ m * exp (I * θ z) * z ^ (-m) :=
      congrArg (· * z ^ (-m)) (h1 z hz'.1.le hz'.2)
    refine h6.trans ?_
    rw [div_zpow, zpow_neg]
    have h4 : z ^ m ≠ 0 := zpow_ne_zero m h3
    have h5 : (‖z‖ : ℂ) ^ m ≠ 0 := zpow_ne_zero m h2
    field_simp

end SeibergWitten.VortexLine
