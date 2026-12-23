/-
The additivity of the simplicial volume with small boundary along injective tori.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.LowerBound
import Canon.Manifold3.GromovNorm.Proofs.Additivity.RelativeVolume
import Canon.Manifold3.GromovNorm.Proofs.Additivity.UpperBound

/-!
# Additivity along tori

For a compact 3-manifold cut along tori that are injective on fundamental groups, with a
covering with which the norm can be computed, the norm of the manifold is the sum of the norms of
the pieces and also the relative simplicial volume: the chain of inequalities
`m(M) ≤ ∑ m(P) ≤ ‖M, ∂M‖ ≤ m(M)` closes.

## Main results

* `Manifold3.Additivity.smallBoundaryVolume_eq_tsum_of_isNormCover`: the two equations.
-/

open Set Topology TopManifold

noncomputable section

universe u

namespace Manifold3.Additivity

variable {E M : Type u} [TopologicalSpace E] [TopologicalSpace M] {p : C(E, M)} {S N : Set M}

/-- **Additivity with a given covering.**  The simplicial volume with small boundary is the sum
over the pieces, and it is the relative simplicial volume. -/
theorem smallBoundaryVolume_eq_tsum_of_isNormCover [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] [NormalSpace E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hp : IsNormCover p S (manifoldBoundary (2 + 1) M)) (hM : IsTopologicalManifold (2 + 1) M)
    (hbd : HasToroidalBoundary M) {k : ℕ} (eS : S ≃ₜ Fin k × (Circle × Circle))
    (htor : ∀ y ∈ S, IsPi1Injective (connectedComponentIn S y) ∧
      Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle))
    (hN : IsCutAlong S N) (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥(P : Set M))ᶜ) :
    smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) ∧
      smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ) := by
  obtain ⟨c, hc, hc0, hcl, hNdef⟩ := hN
  have hup := smallBoundaryVolume_le_tsum hM hbd eS hc hc0 hcl hNdef hp μ
    (SmallBoundary.smallBoundaryVolume_ne_top hM hbd μ) ν
  have hlow := tsum_smallBoundaryVolume_le_simplicialVolume hp hc hc0 hcl hNdef hM hbd rfl eS
    htor μ ν
  have hrel := ofReal_simplicialVolume_le μ
  exact ⟨le_antisymm hup (hlow.trans hrel), le_antisymm (hup.trans hlow) hrel⟩

end Manifold3.Additivity
