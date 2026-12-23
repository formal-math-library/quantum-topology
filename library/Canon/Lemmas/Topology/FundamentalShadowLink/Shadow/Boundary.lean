/-
The boundary of the thickening of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Spine

/-!
# The thickening as a charted space

The charts of the thickening of a fundamental shadow link make it a manifold with boundary, and the
boundary is the manifold of the link.

## Main definitions

* `FundamentalShadowLink.boundaryHomeo`: the manifold of the link as the boundary.

## Main results

* `FundamentalShadowLink.boundary_thickening`.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

instance : ChartedSpace (EuclideanHalfSpace 4) D.Thickening where
  atlas := range fun x => (D.exists_chart_thickening x).choose
  chartAt x := (D.exists_chart_thickening x).choose
  mem_chart_source x := (D.exists_chart_thickening x).choose_spec.1
  chart_mem_atlas x := mem_range_self x

/-- **The boundary of the thickening** is the image of the manifold of the link. -/
theorem boundary_thickening : (𝓡∂ 4).boundary D.Thickening = range D.toThickening := by
  ext x
  obtain ⟨h1, h2⟩ := (D.exists_chart_thickening x).choose_spec
  rw [← h2 x h1]
  show extChartAt (𝓡∂ 4) x x ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The manifold of the link is the boundary of the thickening. -/
def boundaryHomeo : D.Space ≃ₜ (𝓡∂ 4).boundary D.Thickening :=
  have : CompactSpace D.Space := inferInstanceAs (CompactSpace (Quot D.Glued))
  (D.continuous_toThickening.isClosedEmbedding D.toThickening_injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr D.boundary_thickening.symm)

/-- The homeomorphism is the map into the thickening. -/
theorem boundaryHomeo_apply (x : D.Space) : (D.boundaryHomeo x : D.Thickening) = D.toThickening x :=
  rfl

/-- The spine with the boundary of the charted space. -/
theorem exists_spine_boundary : ∃ h : ↥(D.polyhedronᶜ) ≃ₜ
    ↥((𝓡∂ 4).boundary D.Thickening \ Subtype.val '' (D.boundaryHomeo '' D.link)) ×
      Set.Ico (0 : ℝ) 1,
    ∀ x, (h.symm (x, ⟨0, Set.left_mem_Ico.2 zero_lt_one⟩) : D.Thickening) = x := by
  obtain ⟨h, h0⟩ := D.exists_spine
  have hl : Subtype.val '' (D.boundaryHomeo '' D.link) = D.toThickening '' D.link :=
    image_image _ _ _
  rw [hl, D.boundary_thickening]
  exact ⟨h, h0⟩

end FundamentalShadowLink
