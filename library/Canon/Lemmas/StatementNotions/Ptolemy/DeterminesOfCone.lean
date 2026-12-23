/-
The representation determined by a point when every cone point is a vertex.
-/
import Canon.Lemmas.StatementNotions.Ptolemy.ExcludedPoints
import Canon.Ptolemy.Determines

/-!
# Determined representations when every cone point is a vertex

If every cone point is a vertex a point determines exactly the representations of the generic
decorations in the manifold with its coordinates.

## Main results

* `Ptolemy.determines_iff_exists_decoration`: the determined representations.
-/

noncomputable section

open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}

/-- When every cone point is a vertex a point determines exactly the representations of the
generic decorations in the manifold with its coordinates. -/
theorem determines_iff_exists_decoration (g : TetrahedralGluing τ)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) {x₀ : M} {n : ℕ}
    {c : τ → Index n → ℂ} {ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ} :
    Determines g h x₀ c ρ ↔
      ∃ d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n,
        d.IsGeneric ∧ d.HasCoordinates c ∧ d.rep = ρ := by
  refine ⟨fun ⟨z₀, γ, d, hgen, hco, hρ⟩ => ?_, fun ⟨d, hgen, hco, hd⟩ => ?_⟩
  · obtain ⟨d', hg, hc, hr⟩ :=
      DecoratedRepresentation.exists_pushforward_complementMap (hcone := hcone) γ d ρ hρ
    exact ⟨d', hg hgen, hc c hco, hr⟩
  · obtain ⟨z₀, γ, d', hg, hc, hr⟩ := d.exists_pullback_complementMap
    exact ⟨z₀, γ, d', hg hgen, hc c hco, fun p => hd ▸ hr p⟩

end Ptolemy

end
