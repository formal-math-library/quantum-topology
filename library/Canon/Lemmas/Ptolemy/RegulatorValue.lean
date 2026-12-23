/-
The regulator of a decorated representation as the value of a flat connection.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Variation
import Canon.Lemmas.Ptolemy.RegulatorComparison
import Canon.Lemmas.Ptolemy.RegulatorCore

/-!
# The regulator of a decorated representation

For a generically decorated representation on an ordered triangulation whose vertices contain the
cone points, the regulator of the element of the extended Bloch group is the Cheeger–Chern–Simons
value of the flat connections of the representation: on a cycle of decorated tetrahedra the
regulator of the classes of coset tuples and the cocycle of `SL(n, ℂ)` agree up to faces, and the
second is the integral of the cubic form over a relative fundamental chain.

## Main results

* `Ptolemy.isFlatConnectionValue_regulatorHom`.
-/

open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace Ptolemy

/-- The regulator of the element of a point is the value of the flat connections of the
representation of a decoration with its coordinates. -/
theorem isFlatConnectionValue_regulatorHom {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {τ : Type v} [Fintype τ] (g : TetrahedralGluing τ)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hord : g.IsOrdered) (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (ε : τ → ℤ)
    (hε : HasSigns o g (g.complementMap h hcone) ε) {x₀ : M} {n : ℕ} (hn : 2 ≤ n)
    {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ)
    (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n) (hco : d.HasCoordinates c) :
    Gauge.IsFlatConnectionValue o d.rep
      (ExtendedBloch.regulatorHom (∑ t, ε t • simplexElement g hc hℓ t)) := by
  obtain ⟨ψ, η, hψ, hψ₀, hη, hR⟩ := exists_comparisonMap hn isPathConstant_chainDefect
  exact regulator_eq_cheegerChernSimons_of_comparison g o hord h hcone ε hε hn hc hℓ d hco
    (CosetChains.boundary_smul n) (CosetChains.exists_boundary_eq n)
    (CosetChains.exists_boundary_eq_of_augmentation n) (CosetChains.ofChain n)
    (CosetChains.ofChain_smul n) (CosetChains.boundary_ofChain n) (CosetChains.point n)
    (CosetChains.point_smul n) (CosetChains.augmentation_point n)
    (CosetChains.ofChain_zero_single n) (CosetChains.ofChain_succ_single_eq_zero n)
    (CosetChains.value n) (CosetChains.value_smul n) (CosetChains.value_boundary n)
    (CosetChains.value_ofChain n) ψ hψ hψ₀ η hη hR

end Ptolemy

end
