/-
The boundary of a triangle as a simplicial complex in `ℝ³`: its polyhedron is a circle.
-/
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryChains
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Canon.Lemmas.SingularHomology.LocalChart
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The boundary of a triangle: polyhedron and local homology

`Geometry.SimplicialComplex.triangleBoundary` is the boundary of the triangle of `ℝ³` whose
corners are the three basis vectors, as a simplicial complex with three vertices and three
edges.  Its polyhedron is the set of the vectors with nonnegative coordinates of sum `1`, one of
which vanishes (`Geometry.SimplicialComplex.space_triangleBoundary`), and it is homeomorphic to
the unit circle (`Geometry.SimplicialComplex.triangleBoundaryHomeomorphCircle`).  Hence the local
homology `H_i(|K|, |K| ∖ x; ℚ)`, the relative singular homology
`TopCat.relativeSingularHomologyFunctor` of the pair, is `ℚ` for `i = 1` and zero otherwise, at
every point `x`.
-/

open CategoryTheory Limits AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

/-- The boundary of the triangle of `ℝ³` whose corners are the three basis vectors, as a
simplicial complex: its faces are the sets of one or two basis vectors, the corners and the
sides of the triangle. -/
noncomputable def triangleBoundary : SimplicialComplex ℝ (Fin 3 → ℝ) :=
  standardRealization (simplexSphere 1).toPreAbstractSimplicialComplex

/-- The boundary of the triangle realises the complex of the nonempty proper subsets of
`Fin 3` on the basis vectors. -/
theorem isBasisRealization_triangleBoundary :
    IsBasisRealization triangleBoundary (simplexSphere 1).toPreAbstractSimplicialComplex :=
  rfl

/-- The boundary of the triangle has finitely many faces. -/
theorem finite_faces_triangleBoundary : triangleBoundary.faces.Finite :=
  isBasisRealization_triangleBoundary.finite_faces

/-- The polyhedron of the boundary of the triangle: the vectors with nonnegative coordinates of
sum `1`, one of which vanishes. -/
theorem space_triangleBoundary : triangleBoundary.space = triangleBoundaryCoords := by
  ext x
  rw [isBasisRealization_triangleBoundary.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, h0, h1, hzero⟩
    refine ⟨h0, ?_, ?_⟩
    · rw [← h1, ← Fin.sum_univ_three]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hzero i hi).symm
    · by_contra hne
      push Not at hne
      exact hs (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => hne k (hzero k hk))
  · rintro ⟨h0, h1, k, hk⟩
    have hsum : ∑ i ∈ Finset.univ.erase k, x i = 1 := by
      rw [← h1, ← Fin.sum_univ_three, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk,
        zero_add]
    refine ⟨Finset.univ.erase k, ⟨?_, fun h => Finset.notMem_erase k _ (h ▸ Finset.mem_univ k)⟩,
      h0, hsum, fun i hi => ?_⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    · have hik : i = k := by
        by_contra h
        exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
      rw [hik, hk]

/-- The polyhedron of the boundary of the triangle is homeomorphic to the unit circle. -/
noncomputable def triangleBoundaryHomeomorphCircle : triangleBoundary.space ≃ₜ Circle :=
  (Homeomorph.setCongr space_triangleBoundary).trans TriangleBoundary.homeomorphCircle

/-- The local homology of the boundary of the triangle at each of its points is `ℚ` in degree
`1`. -/
theorem nonempty_iso_relativeSingularHomology_triangleBoundary {x : Fin 3 → ℝ}
    (hx : x ∈ triangleBoundary.space) :
    Nonempty ((TopCat.relativeSingularHomologyFunctor ℚ ((1 : ℕ) : ℤ)).obj
      (TopCat.pair (TopCat.of triangleBoundary.space)
        {p : triangleBoundary.space | (p : Fin 3 → ℝ) ≠ x}) ≅ ModuleCat.of ℚ ℚ) := by
  have h := TopCat.nonempty_iso_relativeSingularHomology_of_homeomorph ℚ
    (F := EuclideanSpace ℝ (Fin 1)) triangleBoundaryHomeomorphCircle
    (Set.setOf_val_ne_eq_compl_singleton hx)
  rwa [finrank_euclideanSpace_fin] at h

/-- The local homology of the boundary of the triangle at each of its points vanishes in the
degrees other than `1`. -/
theorem isZero_relativeSingularHomology_triangleBoundary {x : Fin 3 → ℝ}
    (hx : x ∈ triangleBoundary.space) {i : ℕ} (hi : i ≠ 1) :
    IsZero ((TopCat.relativeSingularHomologyFunctor ℚ (i : ℤ)).obj
      (TopCat.pair (TopCat.of triangleBoundary.space)
        {p : triangleBoundary.space | (p : Fin 3 → ℝ) ≠ x})) :=
  TopCat.isZero_relativeSingularHomology_of_homeomorph ℚ
    (F := EuclideanSpace ℝ (Fin 1)) triangleBoundaryHomeomorphCircle
    (Set.setOf_val_ne_eq_compl_singleton hx) (by rwa [finrank_euclideanSpace_fin])

end Geometry.SimplicialComplex
