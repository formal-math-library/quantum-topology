import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Charts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze

/-!
# The region of a graph clasper is compact

## Main results

* `Canon.GraphClasper.isCompact_region`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M} (G : GraphClasper o)

/-- The piece of the region of a graph clasper about a constituent is compact. -/
theorem isCompact_image_constituent_region (w : Fin G.numConstituents) :
    IsCompact (G.constituentChart w '' (G.kind w).region) := by
  have hc : IsCompact (G.kind w).region := by
    by_cases hk : G.kind w = .leaf
    · rw [hk]
      exact isCompact_slab.inter_right (isClosed_le continuous_const (by fun_prop))
    · exact ((G.kind w).region_props hk).1
  exact hc.image_of_continuousOn
    ((G.constituentChart_isPositiveEmbeddingOn w).2.1.continuousOn.mono
      (G.kind w).region_subset_domain)

/-- The piece of the region of a graph clasper about an edge is compact. -/
theorem isCompact_image_edgeRegion (e : Fin G.numEdges) :
    IsCompact (G.edgeChart e '' edgeRegion) :=
  edgeRegion_props.1.image (continuousOn_univ.1
    (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn)

/-- The region of a graph clasper is compact. -/
theorem isCompact_region : IsCompact G.region :=
  (isCompact_iUnion G.isCompact_image_constituent_region).union
    (isCompact_iUnion G.isCompact_image_edgeRegion)

end Canon.GraphClasper

end
