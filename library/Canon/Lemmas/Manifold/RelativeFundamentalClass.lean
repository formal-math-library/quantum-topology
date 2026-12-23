/-
The fundamental cycles of a compact oriented manifold with boundary represent one class.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# The relative fundamental class

A compact oriented manifold `M` of dimension `n` with boundary has a fundamental class in
`H_n(M, ∂M; ℤ)`: the fundamental cycles are exactly the relative cycles of one class.

## Main results

* `Manifold.existsUnique_forall_isFundamentalCycle_iff`
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- **The fundamental class of a compact oriented manifold with boundary**: exactly one class of
`H_n(M, ∂M; ℤ)` is represented by the fundamental cycles and by no other chain. -/
theorem existsUnique_forall_isFundamentalCycle_iff (o : Orientation (𝓡∂ (m + 1)) M) :
    ∃! κ : relativeHomology ℤ (Set.univ : Set M) ((𝓡∂ (m + 1)).boundary M) (Set.subset_univ _)
        (m + 1),
      ∀ z : singularChain M (m + 1), IsFundamentalCycle o z ↔
        singularChainBoundary M (m + 1) z ∈ singularChainsIn M ((𝓡∂ (m + 1)).boundary M) m ∧
          relChainClass ((𝓡∂ (m + 1)).boundary M) (m + 1) z = κ := by
  obtain ⟨z₀, hz₀⟩ := exists_isFundamentalCycle_halfSpace o
  have : IsManifold (𝓡∂ (m + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨relChainClass _ _ z₀, fun z => ⟨fun hz => ⟨hz.2.1, ?_⟩, fun ⟨hz, h⟩ => ?_⟩,
    fun κ h => ((h z₀).1 hz₀).2.symm⟩
  · exact relChainClass_eq_of_homologousRel (n := m + 1) hz.2.1 (hz.homologousRel_boundary hz₀)
  · obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq (d := m) hz₀.2.1 hz h.symm
    have h' := (hz₀.add_singularChainBoundary w hw.symm).add_of_mem_boundary hu
    rwa [add_assoc, sub_add_cancel, add_sub_cancel] at h'

end Manifold
