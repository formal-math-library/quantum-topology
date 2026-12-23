import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence

/-!
# Local classes of cycles on connected manifolds

A cycle of top degree that is null away from one point of a connected manifold is so away from
every point, so on a closed connected oriented manifold a cycle is a fundamental cycle as soon as
it has the local orientation class at one point.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]

/-- Around every point there is a set on which being null away from one point is being so away
from every point. -/
theorem exists_nhds_isNullAway_iff {z : singularChains M (m + 1)} (hz : IsSingularCycle z)
    (x : M) : ∃ K ∈ 𝓝 x, ∀ y ∈ K, ∀ y' ∈ K, IsNullAway {y} z → IsNullAway {y'} z :=
  exists_nhds_isNullAway_iff_of_mem_source (chartAt (EuclideanSpace ℝ (Fin (m + 1))) x)
    (mem_chart_source _ x) hz

/-- The points away from which a cycle is null form a clopen set. -/
theorem isClopen_setOf_isNullAway {z : singularChains M (m + 1)} (hz : IsSingularCycle z) :
    IsClopen {y : M | IsNullAway {y} z} := by
  constructor
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ ?_)
    obtain ⟨K, hK, hiff⟩ := exists_nhds_isNullAway_iff hz y
    exact mem_of_superset hK fun y' hy' hn ↦ hy (hiff y' hy' y (mem_of_mem_nhds hK) hn)
  · refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
    obtain ⟨K, hK, hiff⟩ := exists_nhds_isNullAway_iff hz y
    exact mem_of_superset hK fun y' hy' ↦ hiff y (mem_of_mem_nhds hK) y' hy' hy

/-- On a connected manifold a cycle null away from one point is so away from every point. -/
theorem IsNullAway.of_preconnected [PreconnectedSpace M] {z : singularChains M (m + 1)}
    (hz : IsSingularCycle z) {x₀ : M} (h : IsNullAway {x₀} z) (x : M) : IsNullAway {x} z :=
  eq_univ_iff_forall.1 ((isClopen_setOf_isNullAway hz).eq_univ ⟨x₀, h⟩) x

variable [IsManifold (𝓡 (m + 1)) 1 M] {o : ManifoldOrientation (𝓡 (m + 1)) M}

omit [T2Space M] in
/-- The local class of a fundamental cycle at each point is that of the orientation. -/
theorem IsFundamentalCycle.hasLocalOrientationClass {c : singularChains M (m + 1)}
    (h : IsFundamentalCycle o c) (x : M) : HasLocalOrientationClass o x c := by
  obtain ⟨σ, s, b, hσ, hb⟩ := h.2 x BoundarylessManifold.isInteriorPoint
  exact ⟨σ, s, hσ, b, hb⟩

/-- On a closed connected oriented manifold a cycle with the local orientation class at one point
is a fundamental cycle. -/
theorem isFundamentalCycle_of_hasLocalOrientationClass [CompactSpace M] [PreconnectedSpace M]
    {c : singularChains M (m + 1)} (hc : IsSingularCycle c) {x₀ : M}
    (h : HasLocalOrientationClass o x₀ c) : IsFundamentalCycle o c := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle (m := m) o
  refine ⟨?_, fun x _ ↦ ?_⟩
  · rw [show (singularChainComplex M).d (m + 1) (m + 1 - 1) c = 0 from hc]
    exact zero_mem _
  · have hcz : IsSingularCycle (c - z) := by
      show (singularChainComplex M).d (m + 1) (m + 1 - 1) (c - z) = 0
      rw [map_sub, show (singularChainComplex M).d (m + 1) (m + 1 - 1) c = 0 from hc,
        show (singularChainComplex M).d (m + 1) (m + 1 - 1) z = 0 from hz.isSingularCycle,
        sub_zero]
    have hnull := IsNullAway.of_preconnected hcz
      (h.isNullAway_sub BoundarylessManifold.isInteriorPoint
        (hz.hasLocalOrientationClass x₀)) x
    obtain ⟨σ, s, hσ, b, hb⟩ := (hz.hasLocalOrientationClass x).congr hnull
    exact ⟨σ, s, b, hσ, hb⟩

end Canon

end
