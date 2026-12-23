import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CapCollapse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SphereRecognition

/-!
# A compressible labelled surface can be made smaller

A compressing disc lies either in the interior, with a product neighbourhood, or in the boundary;
compressing along it, or capping over it in a collar of the boundary, gives a smaller labelled
surface that still misses the boundary if the old one did.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A compressible labelled surface gives a smaller one, which misses the boundary if the old one
does. -/
theorem IsLabelledSurface.exists_lt_of_isCompressible [T2Space M] [CompactSpace M] {S : Set M}
    {x₀ : M} {V E : Type*} {actV : FundamentalGroup M x₀ → V → V}
    {actE : FundamentalGroup M x₀ → E → E} (hL : IsLabelledSurface actV actE S)
    (hc : IsCompressibleSurface S) :
    ∃ S', IsLabelledSurface actV actE S' ∧
      (S ∩ manifoldBoundary 3 M = ∅ → S' ∩ manifoldBoundary 3 M = ∅) ∧
      surfaceMeasure S' < surfaceMeasure S := by
  rcases hc with ⟨e, hs, ht, hsm, hsm', hS, hno⟩ | ⟨g, hg, hgb, hgS, -⟩
  · have he : IsCompressionChart S e := ⟨hs, ht, hS⟩
    have hS' := he.isSmoothTwoSidedSurface hL.smooth
      (IsCompressionChart.isCompressionFunction_of_smooth hsm hsm')
    obtain ⟨S₁, h₁, hb, hlt⟩ := hL.exists_lt_of_chart he hS' hno hS'.nonempty_homeomorph_sphere
    exact ⟨S₁, h₁, hb.trans, hlt⟩
  · obtain ⟨hcl, U, f, hU, hf, hSf, hreg⟩ := id hL.smooth
    obtain ⟨c, ρ, τ, -, hc', -⟩ :=
      IsSmoothTwoSidedSurface.exists_boundaryCollar hcl hU hf hSf hreg
    obtain ⟨S', hS', hb, hlt⟩ := hL.exists_lt_of_boundaryDisc ⟨hg, hgb, hgS⟩ hc'
    exact ⟨S', hS', fun h => by rw [hb, h, empty_sdiff], hlt⟩

end Canon

end
