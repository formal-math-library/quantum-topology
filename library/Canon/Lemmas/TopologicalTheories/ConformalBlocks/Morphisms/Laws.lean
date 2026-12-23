/-
Existence of the frame exponents of carried Lagrangian subgroups.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Composition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearRatio

/-!
# Frame exponents of carried subgroups

Two Lagrangian subgroups have a matrix of periods, so the Lagrangian subgroup which a morphism
carries forward and that of the target have a frame exponent.

## Main results

* `FarTopology.ConformalBlocks.exists_isFrameExponent`: existence.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **The frame exponent of a carried Lagrangian subgroup exists.** -/
theorem exists_isFrameExponent {S T : MarkedSurface} (C : ComplexStructure T.surface)
    (q : Quot (Morphism.Isotopic (S₁ := S) (S₂ := T))) :
    letI := C.chartedSpace
    ∃ Λ, IsFrameExponent T.surface (Morphism.push q S.lagrangian) T.lagrangian Λ := by
  obtain ⟨n, R, hR⟩ := exists_isPeriodRatio C (isCupLagrangian_push q S.isIntegralLagrangian)
    T.isIntegralLagrangian
  exact ⟨frameExponent R, hR.isFrameExponent C (isCupLagrangian_push q S.isIntegralLagrangian)
    T.isIntegralLagrangian⟩

end FarTopology.ConformalBlocks

end
