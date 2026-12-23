/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Manifold.FundamentalCycleGenerates
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# Fundamental cycles of closed manifolds are locally generating

On a closed smooth manifold a fundamental cycle has boundary zero and generates the local homology
at each point, so it is a locally generating cycle in the sense of controlled duality.

## Main results

* `FarTopology.Rho.isLocallyGenerating_of_isFundamentalCycle`: the statement.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rho

/-- **A fundamental cycle of a closed manifold is locally generating.** -/
theorem isLocallyGenerating_of_isFundamentalCycle {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {o : Manifold.Orientation (𝓡 n) M} {z : singularChain M n}
    (hz : Manifold.IsFundamentalCycle o z) : TopologicalFour.LTwo.IsLocallyGenerating z :=
  ⟨hz.boundary_eq_zero, fun x c hc =>
    (BordismB.ClosedOrientedManifold.exists_homologousRel_zsmul ⟨M, o⟩ hz x c hc).imp
      fun _ hm => hm.symm⟩

end FarTopology.Rho
