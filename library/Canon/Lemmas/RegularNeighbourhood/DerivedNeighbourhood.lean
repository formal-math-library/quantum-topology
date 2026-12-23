/-
Derived neighbourhoods exist and collapse.
-/
import Canon.Lemmas.RegularNeighbourhood.Collapse
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.Manifold3.WaldhausenSphere.DerivedNeighbourhood

/-!
# Derived neighbourhoods exist and collapse

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_isDerivedNeighbourhood`
* `ComparisonTheorems.RegularNeighbourhood.IsDerivedNeighbourhood.polyhedronCollapses`
-/

open Geometry.SimplicialComplex

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X R : Set E}

/-- **A compact polyhedron has a derived neighbourhood.** -/
theorem exists_isDerivedNeighbourhood [FiniteDimensional ℝ E] (hX : IsCompactPolyhedron X) :
    ∃ R, IsDerivedNeighbourhood X R := by
  obtain ⟨K, L, hK, hXK, hLK, hL, hfull⟩ := exists_full_subcomplex hX
  exact ⟨_, K, L, _, isCentreMap_barycentre K, hK, subset_interior_iff_mem_nhdsSet.1 hXK, hLK, hL,
    hfull, rfl⟩

/-- **A derived neighbourhood collapses onto its polyhedron.** -/
theorem IsDerivedNeighbourhood.polyhedronCollapses (h : IsDerivedNeighbourhood X R) :
    PolyhedronCollapses R X := by
  obtain ⟨K, L, c, hc, hK, -, hLK, rfl, hfull, rfl⟩ := h
  exact polyhedronCollapses_of_full hc hK hLK hfull

end ComparisonTheorems.RegularNeighbourhood
