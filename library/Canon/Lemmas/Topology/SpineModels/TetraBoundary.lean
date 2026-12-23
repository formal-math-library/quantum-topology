/-
The boundary of a tetrahedron.
-/
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# The boundary of a tetrahedron

The complex of the proper sets of four labels, the weights that form its polyhedron, and its
homeomorphism with the 2-sphere.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Topology Geometry

namespace SpineModels

/-- The proper subsets of four labels. -/
def tetraBoundary : PreAbstractSimplicialComplex (Fin 4) where
  faces := {a | a.Nonempty ∧ a ≠ Finset.univ}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb =>
    ⟨hb, fun h => ha.2 (Finset.univ_subset_iff.1 (h ▸ hba))⟩⟩

/-- The weights on the boundary of the tetrahedron. -/
theorem mem_space_tetraBoundary_iff {x : Fin 4 → ℝ} :
    x ∈ (realise tetraBoundary).space ↔ x ∈ stdSimplex ℝ (Fin 4) ∧ ∃ i, x i = 0 := by
  rw [mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, -, h⟩
    refine ⟨⟨h0, h1⟩, by_contra fun hne => h ?_⟩
    rw [Finset.filter_eq_self]
    exact fun i _ => fun hi => hne ⟨i, hi⟩
  · rintro ⟨⟨h0, h1⟩, i, hi⟩
    refine ⟨h0, h1, ?_, fun h => ?_⟩
    · obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
      exact ⟨j, Finset.mem_filter.2 ⟨hj, hj0⟩⟩
    · have : i ∈ Finset.univ.filter fun j => x j ≠ 0 := by
        rw [h]; exact Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2 hi

/-- The boundary of a tetrahedron and the 2-sphere. -/
def tetraBoundaryHomeomorph : (realise tetraBoundary).space ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Homeomorph.setCongr (Set.ext fun _ => mem_space_tetraBoundary_iff.trans
    Manifold.mem_realization_simplexBoundary_iff.symm)).trans
      (Manifold.simplexBoundaryHomeomorphSphere 2)

end SpineModels

end
