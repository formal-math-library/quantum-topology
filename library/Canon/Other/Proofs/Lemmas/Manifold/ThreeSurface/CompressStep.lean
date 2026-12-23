import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressLabelling
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressWeight
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion

/-!
# One compression along an interior disc

A labelled surface compressed along an interior disc, whose rim bounds no disc in it, is a smaller
labelled surface that meets the boundary of the manifold where the old one does.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A compression leaves the trace on the boundary as it was. -/
theorem IsCompressionChart.compressed_inter_boundary (he : IsCompressionChart S e) :
    compressed S e ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M := by
  ext x
  refine and_congr_left fun hx => mem_compressed_iff_of_notMem fun hxt => ?_
  rw [manifoldBoundary_eq_boundary] at hx
  exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary (he.target_subset hxt) hx

/-- Compressing along an interior disc makes a labelled surface smaller, given that the closed
components with one homomorphism to `ℤ/2` are spheres. -/
theorem IsLabelledSurface.exists_lt_of_chart [T2Space M] [CompactSpace M] {x₀ : M} {V E : Type*}
    {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → E → E}
    (hL : IsLabelledSurface actV actE S) (he : IsCompressionChart S e)
    (hS' : IsSmoothTwoSidedSurface (compressed S e))
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})))
    (hsphere : ∀ y : compressed S e, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ S', IsLabelledSurface actV actE S' ∧
      S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
      surfaceMeasure S' < surfaceMeasure S := by
  obtain ⟨hS, ⟨Lc⟩, ⟨Ls⟩⟩ := hL
  exact ⟨compressed S e,
    ⟨hS', he.nonempty_labelling_compl Lc, he.nonempty_labelling Ls⟩,
    he.compressed_inter_boundary,
    he.surfaceMeasure_compressed_lt hS hS' hno hsphere⟩

end Canon
