/-
Boundary tori of topological 3-manifolds, and Dehn fillings along no torus.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.DehnFilling

/-!
# Boundary tori of topological 3-manifolds

* `Manifold3.exists_boundaryTori_of_isTopologicalManifold`: parametrised tori that make up the
  boundary of a topological 3-manifold are boundary tori for some atlas.
* `Manifold3.BoundaryTori.iUnion_range_eq_boundary`: boundary tori make up the boundary of the
  manifold as a topological space.
* `Manifold3.isDehnFilling_isEmpty_iff`: along no torus, the Dehn fillings of a 3-manifold are the
  spaces homeomorphic to it.
-/

open Set Topology

namespace Manifold3

/-- Parametrised tori that are pairwise disjoint and make up the boundary of a topological
3-manifold `N` are its boundary tori, for some atlas of `N` over the half-space. -/
theorem exists_boundaryTori_of_isTopologicalManifold {N : Type*} [TopologicalSpace N]
    (hN : TopManifold.IsTopologicalManifold 3 N) {k : ℕ} (τ : Fin k → Circle × Circle → N)
    (hτ : ∀ i, IsEmbedding (τ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (τ i)))
    (hcov : ⋃ i, range (τ i) = TopManifold.boundary 3 N) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) N) (T : BoundaryTori N k), T.torus = τ := by
  obtain ⟨-, -, ⟨cs⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hN
  exact ⟨cs, ⟨τ, hτ, hdisj, hcov.trans TopManifold.boundary_eq_modelBoundary⟩, rfl⟩

/-- The boundary tori make up the boundary of the manifold as a topological space. -/
theorem BoundaryTori.iUnion_range_eq_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ} (T : BoundaryTori M k) :
    ⋃ i, range (T.torus i) = TopManifold.boundary 3 M :=
  T.iUnion_range.trans TopManifold.boundary_eq_modelBoundary.symm

/-- With no torus to fill along, the Dehn fillings of a 3-manifold `N` are the spaces
homeomorphic to `N`. -/
theorem isDehnFilling_isEmpty_iff {ι : Type*} [IsEmpty ι] {N : Type*} [TopologicalSpace N]
    {T : ι → Set N} {c : ι → Circle → N} {M : Type*} [TopologicalSpace M] :
    IsDehnFilling N T c M ↔ TopManifold.IsTopologicalManifold 3 N ∧ Nonempty (N ≃ₜ M) := by
  constructor
  · rintro ⟨hN, -, j, g, hj, -, -, hcov, -⟩
    have hsurj : Function.Surjective j := by
      rw [← range_eq_univ]
      simpa using hcov
    exact ⟨hN, ⟨hj.isEmbedding.toHomeomorphOfSurjective hsurj⟩⟩
  · rintro ⟨hN, ⟨e⟩⟩
    refine ⟨hN, fun i => isEmptyElim i, e, fun i => isEmptyElim i, e.isClosedEmbedding,
      fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    simp [e.surjective.range_eq]

end Manifold3
