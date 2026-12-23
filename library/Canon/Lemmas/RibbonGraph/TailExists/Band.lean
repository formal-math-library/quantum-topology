/-
The chart of a band ruled along a curve that continues a plaque, for the existence of tails of
the coupons of a ribbon diagram.
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The chart of a ruled band below a plaque

Let `κ` be a map of the plane into space (a plaque), `x₀` a column of the plane, `c` a curve in
space (the core) and `w` a field of vectors along it (the rulings). The ruled strip is
`(q₁, q₂) ↦ c q₂ + (q₁ - x₀) • w q₂`, and for a function `χ` of `q₂` the band chart is
`κ + χ • (ruled strip - κ)`: the plaque where `χ = 0` and the ruled strip where `χ = 1`.

## Main results

* `RibbonGraphB.TailExists.contDiff_bandChart`: the band chart is smooth.
* `RibbonGraphB.TailExists.fderiv_bandChart_core_fst`, `fderiv_bandChart_core_snd`: its partial
  derivatives at a point of the column `x₀`.
* `RibbonGraphB.TailExists.exists_pos_forall_image_band_subset`: a continuous map that sends the
  core segment of the column into an open set sends a thin band around it into that set.
-/

open Set Filter
open scoped Topology ContDiff

namespace RibbonGraphB.TailExists

/-- The strip ruled by the vectors `w` along the curve `c`, around the column `x₀`: the map
`(q₁, q₂) ↦ c q₂ + (q₁ - x₀) • w q₂`. -/
def ruled (x₀ : ℝ) (c w : ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  c q.2 + (q.1 - x₀) • w q.2

/-- The band chart: the map `κ` where the function `χ` of the second coordinate vanishes, the
ruled strip where `χ = 1`, and `κ + χ • (ruled strip - κ)` in general. -/
def bandChart (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (χ : ℝ → ℝ) (x₀ : ℝ) (c w : ℝ → ℝ × ℝ × ℝ)
    (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  κ q + χ q.2 • (ruled x₀ c w q - κ q)

/-- The band of half width `ε` and depth `Λ` around the column `x₀`, in the plane: the rectangle
`[x₀ - ε, x₀ + ε] × [-Λ, 0]`. -/
def band (x₀ ε Λ : ℝ) : Set (ℝ × ℝ) :=
  Icc (x₀ - ε) (x₀ + ε) ×ˢ Icc (-Λ) 0

/-- The core segment of the column `x₀`: the segment `{x₀} × [-Λ, 0]` of the plane. -/
def coreSeg (x₀ Λ : ℝ) : Set (ℝ × ℝ) :=
  {x₀} ×ˢ Icc (-Λ) 0

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {χ : ℝ → ℝ} {x₀ : ℝ} {c w : ℝ → ℝ × ℝ × ℝ}

theorem ruled_core (x₀ : ℝ) (c w : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ruled x₀ c w (x₀, t) = c t := by
  simp [ruled]

theorem bandChart_of_eq_zero {q : ℝ × ℝ} (h : χ q.2 = 0) : bandChart κ χ x₀ c w q = κ q := by
  simp [bandChart, h]

theorem bandChart_of_eq_one {q : ℝ × ℝ} (h : χ q.2 = 1) :
    bandChart κ χ x₀ c w q = ruled x₀ c w q := by
  simp [bandChart, h]

/-- On the column `x₀` the band chart follows the core, where the core lies on the plaque or
`χ = 1`. -/
theorem bandChart_core {t : ℝ} (h : c t = κ (x₀, t) ∨ χ t = 1) :
    bandChart κ χ x₀ c w (x₀, t) = c t := by
  rcases h with h | h
  · simp [bandChart, ruled, h]
  · simp [bandChart, ruled, h]

theorem contDiff_ruled (hc : ContDiff ℝ ∞ c) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (ruled x₀ c w) := by
  unfold ruled
  exact (hc.comp contDiff_snd).add ((contDiff_fst.sub contDiff_const).smul (hw.comp contDiff_snd))

/-- The band chart is smooth when its ingredients are. -/
theorem contDiff_bandChart (hκ : ContDiff ℝ ∞ κ) (hχ : ContDiff ℝ ∞ χ) (hc : ContDiff ℝ ∞ c)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (bandChart κ χ x₀ c w) := by
  unfold bandChart
  exact hκ.add ((hχ.comp contDiff_snd).smul ((contDiff_ruled hc hw).sub hκ))

/-- The derivative of the band chart at a point of the column `x₀`. -/
theorem hasFDerivAt_bandChart_core {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t))
    (hχ : DifferentiableAt ℝ χ t) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t) :
    HasFDerivAt (bandChart κ χ x₀ c w)
      (fderiv ℝ κ (x₀, t) + (χ t • (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv c t) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w t)) - fderiv ℝ κ (x₀, t)) +
        (deriv χ t • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c t - κ (x₀, t)))) (x₀, t) := by
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, t) :=
    hasFDerivAt_snd
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1 - x₀) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, t) :=
    hasFDerivAt_fst.sub_const x₀
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => χ q.2)
      (deriv χ t • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, t) :=
    hχ.hasDerivAt.comp_hasFDerivAt (x₀, t) hsnd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => c q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv c t)) (x₀, t) := by
    refine (hc.hasDerivAt.hasFDerivAt.comp (x₀, t) hsnd).congr_fderiv ?_
    ext <;> simp
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => w q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv w t)) (x₀, t) := by
    refine (hw.hasDerivAt.hasFDerivAt.comp (x₀, t) hsnd).congr_fderiv ?_
    ext <;> simp
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - x₀) • w q.2)
      ((x₀ - x₀) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv w t) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w t)) (x₀, t) := hfst.smul h3
  have h5 : HasFDerivAt (fun q : ℝ × ℝ => ruled x₀ c w q - κ q)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv c t) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w t)) - fderiv ℝ κ (x₀, t)) (x₀, t) := by
    refine ((h2.add h4).sub hκ.hasFDerivAt).congr_fderiv ?_
    rw [sub_self, zero_smul, zero_add]
  have h6 : HasFDerivAt (fun q : ℝ × ℝ => κ q + χ q.2 • (ruled x₀ c w q - κ q))
      (fderiv ℝ κ (x₀, t) + (χ t • (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv c t) +
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w t)) - fderiv ℝ κ (x₀, t)) +
        (deriv χ t • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ruled x₀ c w (x₀, t) - κ (x₀, t)))) (x₀, t) :=
    hκ.hasFDerivAt.add (h1.smul h5)
  rw [ruled_core] at h6
  exact h6

/-- The derivative of the band chart at a point of the column `x₀`, across the column. -/
theorem fderiv_bandChart_core_fst {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t))
    (hχ : DifferentiableAt ℝ χ t) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t) :
    fderiv ℝ (bandChart κ χ x₀ c w) (x₀, t) (1, 0) =
      (1 - χ t) • fderiv ℝ κ (x₀, t) (1, 0) + χ t • w t := by
  rw [(hasFDerivAt_bandChart_core hκ hχ hc hw).fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', zero_smul, one_smul, zero_add,
    smul_zero, smul_sub, sub_smul]
  abel

/-- The derivative of the band chart at a point of the column `x₀`, along the column. -/
theorem fderiv_bandChart_core_snd {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t))
    (hχ : DifferentiableAt ℝ χ t) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t) :
    fderiv ℝ (bandChart κ χ x₀ c w) (x₀, t) (0, 1) =
      (1 - χ t) • fderiv ℝ κ (x₀, t) (0, 1) + χ t • deriv c t +
        deriv χ t • (c t - κ (x₀, t)) := by
  rw [(hasFDerivAt_bandChart_core hκ hχ hc hw).fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', zero_smul, one_smul,
    add_zero, smul_sub, sub_smul, smul_eq_mul, mul_one]
  abel

/-- Along the part of the column where the core follows the plaque, or `χ` is locally constant
equal to `1`, the derivative of the band chart along the column is the velocity of the core. -/
theorem fderiv_bandChart_core_snd_eq_deriv {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t))
    (hχ : DifferentiableAt ℝ χ t) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t)
    (h : (c t = κ (x₀, t) ∧ deriv c t = fderiv ℝ κ (x₀, t) (0, 1)) ∨
      (χ t = 1 ∧ deriv χ t = 0)) :
    fderiv ℝ (bandChart κ χ x₀ c w) (x₀, t) (0, 1) = deriv c t := by
  rw [fderiv_bandChart_core_snd hκ hχ hc hw]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, sub_self, smul_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · rw [h1, h2, sub_self, zero_smul, zero_smul, zero_add, add_zero, one_smul]

theorem isCompact_coreSeg (x₀ Λ : ℝ) : IsCompact (coreSeg x₀ Λ) :=
  isCompact_singleton.prod isCompact_Icc

/-- A band of half width less than `δ` lies in the `δ`-thickening of its core segment. -/
theorem band_subset_thickening {x₀ ε Λ δ : ℝ} (hεδ : ε < δ) :
    band x₀ ε Λ ⊆ Metric.thickening δ (coreSeg x₀ Λ) := by
  rintro ⟨q₁, q₂⟩ ⟨h1, h2⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(x₀, q₂), ⟨rfl, h2⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  have : |q₁ - x₀| ≤ ε := abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  exact max_lt (lt_of_le_of_lt this hεδ) (lt_of_le_of_lt (abs_nonneg _) (lt_of_le_of_lt this hεδ))

/-- A continuous map of the plane that sends the core segment of the column `x₀` into an open set
sends every thin enough band around the column into that set. -/
theorem exists_pos_forall_image_band_subset {X : Type*} [TopologicalSpace X] {K : ℝ × ℝ → X}
    (hK : Continuous K) {x₀ Λ : ℝ} {U : Set X} (hU : IsOpen U)
    (h : ∀ q ∈ coreSeg x₀ Λ, K q ∈ U) :
    ∃ ε₀ > 0, ∀ ε, ε < ε₀ → ∀ q ∈ band x₀ ε Λ, K q ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_coreSeg x₀ Λ).exists_thickening_subset_open
    (hU.preimage hK) h
  exact ⟨δ, hδ, fun ε hε q hq => hsub (band_subset_thickening hε hq)⟩

end RibbonGraphB.TailExists
