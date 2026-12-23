import Canon.Lemmas.Hyperbolic.FrameFlow.Counting
import Canon.Lemmas.SurfaceSubgroups.GoodPants.CountBalanced

/-!
# Decay of correlations in a cocompact lattice

The exponential mixing of the frame flow gives the decay of correlations which the counting of good
pants uses.

## Main results

* `Hyperbolic.GoodPants.hasCorrelationDecay`: the decay of correlations.
-/

open Matrix MatrixGroups MeasureTheory Set
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Hyperbolic.GoodPants

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ))
  [μ.IsHaarMeasure] (Γ : Subgroup SL(2, ℂ))

/-- **Decay of correlations** in a discrete cocompact subgroup of `SL(2, ℂ)`. -/
theorem hasCorrelationDecay [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] :
    HasCorrelationDecay μ Γ := by
  intro K hK
  obtain ⟨F, hF, hfin⟩ := FrameFlow.exists_isFundamentalDomain μ Γ
  obtain ⟨hc, q, C, p, hq, -, h⟩ :=
    FrameFlow.exists_lattice_correlation_bound μ hF hfin hK
  refine ⟨(μ.real F)⁻¹, hc, q, hq, (p : ℝ), C, fun w hw => ?_⟩
  obtain ⟨ρ, hρc, hρk, hρs, hρ0, hρ1, hρ⟩ := h w hw.1 hw.2
  refine ⟨ρ, hρc, hρk, hρs.trans fun g hg i j => ?_, hρ0, hρ1, fun g₀ hg₀ g₁ hg₁ a => ?_⟩
  · exact (norm_entry_le_entrywise_sup_norm (g.1 - 1)).trans hg
  · refine (hρ g₀ hg₀ g₁ hg₁ a).2.trans (le_of_eq ?_)
    rw [Real.rpow_neg hw.1.le, Real.rpow_natCast, inv_pow]

end Hyperbolic.GoodPants
