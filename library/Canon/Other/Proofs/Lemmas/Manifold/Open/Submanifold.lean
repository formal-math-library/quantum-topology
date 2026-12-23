import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Torus

/-!
# Open subspaces of manifolds

An open subspace of a manifold with boundary is one, and is orientable when the manifold is; so
is a manifold with a local homeomorphism to an orientable manifold.
-/

open Set Topology

namespace Canon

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

/-- A manifold with a local homeomorphism to an orientable manifold is orientable. -/
theorem IsOrientableManifold.of_isLocalHomeomorph (hN : IsOrientableManifold n N)
    (hM : IsTopologicalManifoldWithBoundary n M) (hf : IsLocalHomeomorph f) :
    IsOrientableManifold n M := by
  obtain ⟨-, A, hcov, hA⟩ := hN
  refine ⟨hM, {d | ∃ c : OpenPartialHomeomorph M N, ⇑c = f ∧ ∃ e ∈ A, c.trans e = d},
    fun x hx => ?_, ?_⟩
  · obtain ⟨c, hc, hcf⟩ := hf x
    obtain ⟨e, he, hxe⟩ :=
      hcov _ ((OpenPartialHomeomorph.mem_manifoldInterior_iff c hc).1 hx)
    exact ⟨_, ⟨c, hcf.symm, e, he, rfl⟩, hc, hxe⟩
  · rintro _ ⟨c, hcf, e, he, rfl⟩ _ ⟨c', hcf', e', he', rfl⟩ x ⟨hx, hx'⟩
    have hxc : c x = c' x := by rw [hcf, hcf']
    refine HasLocalClass.congr (hA e he e' he' (c x) ⟨hx.2, hxc ▸ hx'.2⟩) ?_
    filter_upwards [(e.symm.continuousAt (e.map_source hx.2)).preimage_mem_nhds
      (c.open_target.mem_nhds (by rw [e.left_inv hx.2]; exact c.map_source hx.1))] with z hz
    show e' (e.symm z) = e' (c' (c.symm (e.symm z)))
    rw [hcf', ← hcf, c.right_inv hz]

end Canon
