import Canon.Lemmas.Port.Manifold.Punctured.Torus

/-!
# Open subspaces of manifolds

An open subspace of a manifold with boundary is one, and is orientable when the manifold is; so
is a manifold with a local homeomorphism to an orientable manifold.
-/

open Set Topology

namespace Port

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}

/-- An open subspace of a manifold with boundary is a manifold with boundary. -/
theorem IsTopologicalManifoldWithBoundary.of_isOpenEmbedding
    (hN : IsTopologicalManifoldWithBoundary n N) (hf : IsOpenEmbedding f) :
    IsTopologicalManifoldWithBoundary n M := by
  have := hN.t2Space
  have := hN.secondCountable
  refine ⟨hf.isEmbedding.t2Space, hf.isEmbedding.isInducing.secondCountableTopology, fun x => ?_⟩
  obtain ⟨e, he⟩ := hN.exists_chart (f x)
  have : Nonempty M := ⟨x⟩
  exact ⟨(hf.toOpenPartialHomeomorph f).trans e, by simp [he]⟩

/-- An open subspace of an orientable manifold is orientable. -/
theorem IsOrientableManifold.of_isOpenEmbedding [Nonempty M] (hN : IsOrientableManifold n N)
    (hf : IsOpenEmbedding f) : IsOrientableManifold n M :=
  isOrientableManifold_of_partialHomeomorph (hN.1.of_isOpenEmbedding hf) hN
    (hf.toOpenPartialHomeomorph f) (by simp)

end Port
