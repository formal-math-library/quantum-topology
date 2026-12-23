/-
Finite triangulations of compact 3-manifolds.
-/
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.ExistsTriangulation
import Canon.Topology.ThreeManifold.Moise.Proofs.Realisation

/-!
# Finite triangulations of compact 3-manifolds

By Moise's theorem a compact topological 3-manifold is homeomorphic to the space of a finite
simplicial complex.

## Main results

* `Manifold3.nonempty_triangulationB`
-/

open Set Topology TopManifold

namespace Manifold3

/-- A compact topological 3-manifold has a finite triangulation. -/
theorem nonempty_triangulationB {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M) : Nonempty (TriangulationB M) := by
  classical
  obtain ⟨E, _, _, K, -, -, -, ⟨e⟩⟩ := exists_triangulation_proved hM
  have : CompactSpace K.Polyhedron := e.symm.compactSpace
  have hfin : K.faces.Finite :=
    (Geometry.SimplicialComplex.finite_openFace_meet_of_isCompact (K := K) isCompact_univ).subset
      fun r hr => by
        obtain ⟨z, hz⟩ := Canon.openFace_nonempty (K.nonempty_of_mem_faces hr)
        exact ⟨hr, ⟨z, K.convexHull_subset_space hr (Canon.openFace_subset_convexHull r hz)⟩,
          mem_univ _, hz⟩
  let j : K.Polyhedron → K.space := fun z => z
  have hj : Continuous j := continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 (by fun_prop)
  let φ : K.Polyhedron ≃ₜ K.space :=
    hj.homeoOfEquivCompactToT2 (f := Equiv.refl _)
  obtain ⟨T⟩ := TriangulationB.nonempty_of_simplicialComplex K hfin
  exact ⟨{ T with toHomeomorph := T.toHomeomorph.trans (φ.symm.trans e) }⟩

end Manifold3
