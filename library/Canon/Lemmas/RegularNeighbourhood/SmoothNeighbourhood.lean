/-
Derived neighbourhoods are isotopic to smooth regular neighbourhoods.
-/
import Canon.Lemmas.RegularNeighbourhood.SmoothModel
import Canon.Lemmas.Surface.Intersection
import Canon.Manifold3.WaldhausenSphere.DerivedNeighbourhood

/-!
# Derived neighbourhoods are isotopic to smooth regular neighbourhoods

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isFullNeighbourhood_of_full`: full subcomplexes.
* `ComparisonTheorems.RegularNeighbourhood.IsDerivedNeighbourhood.exists_smooth`: every derived
  neighbourhood is isotopic to a smooth regular neighbourhood.
-/

open Geometry Geometry.SimplicialComplex Set Topology

namespace ComparisonTheorems.RegularNeighbourhood

/-- The polyhedron of a full subcomplex consists of the points all of whose vertices lie in it. -/
theorem isFullNeighbourhood_of_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hKL : K.space ∈ 𝓝ˢ L.space) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    IsFullNeighbourhood K L.space := by
  refine ⟨hK, hKL, fun x hx => ⟨fun hxL v hv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxL
    exact L.subset_space hs (support_coord_subset (hLK hs) hxs hv)
  · have hs := (coord_spec hx).1
    refine L.convexHull_subset_space (hfull _ hs fun v hvx => ?_) (mem_convexHull_support_coord hx)
    obtain ⟨s, hsL, hvs⟩ := mem_space_iff.1 (hv v hvx)
    have hvK : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.2 hvx) (Finset.singleton_nonempty v)
    exact L.down_closed hsL (Finset.singleton_subset_iff.2
      ((vertex_mem_convexHull_iff hvK (hLK hsL)).1 hvs)) (Finset.singleton_nonempty v)

/-- **Every derived neighbourhood is isotopic to a smooth regular neighbourhood.** -/
theorem IsDerivedNeighbourhood.exists_smooth {X R : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsDerivedNeighbourhood X R) : ∃ N, Manifold3.IsSmoothRegularNeighbourhood X N ∧
      Surface.IsotopicWithCompactSupport N R := by
  obtain ⟨K, L, c, hc, hK, hKX, hLK, rfl, hfull, rfl⟩ := h
  have hfn := isFullNeighbourhood_of_full hK hKX hLK hfull
  obtain ⟨N, hN, hNX⟩ := exists_isSmoothRegularNeighbourhood hfn (hK.subset hLK)
  exact ⟨N, hN, hNX.trans (hfn.isotopic_derived hc ⟨one_half_pos, one_half_lt_one⟩).symm⟩

end ComparisonTheorems.RegularNeighbourhood
