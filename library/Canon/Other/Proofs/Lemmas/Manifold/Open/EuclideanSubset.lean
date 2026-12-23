import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Spaces with an open embedding in Euclidean space

Such a space is an orientable manifold, the embedding being a single chart.
-/

noncomputable section

open Set Topology

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A space with an open embedding into `ℝⁿ` is an orientable `n`-manifold. -/
theorem isOrientableManifold_of_isOpenEmbedding {f : M → EuclideanSpace ℝ (Fin n)}
    (hf : IsOpenEmbedding f) : IsOrientableManifold n M := by
  have := hf.isEmbedding.t2Space
  have : SecondCountableTopology M := hf.isEmbedding.isInducing.secondCountableTopology
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨⟨inferInstance, inferInstance, fun x => (IsEmpty.false x).elim⟩, ∅,
      fun x _ => (IsEmpty.false x).elim, by simp⟩
  let e := hf.toOpenPartialHomeomorph f
  have hint : manifoldInterior n M = univ :=
    eq_univ_of_forall fun x => ⟨e, by simp [e]⟩
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint, {e},
    fun x _ => ⟨e, rfl, by simp [e]⟩, ?_⟩
  rintro _ rfl _ rfl x ⟨hx, -⟩
  have hid : HasFDerivAt (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (e x) := by
    simpa using hasFDerivAt_id (e x)
  have h₁ : IsOrientationPreservingAt (id : EuclideanSpace ℝ (Fin n) → _) (e x) :=
    (isOrientationPreservingAt_iff_det_pos hid
      (Filter.Eventually.of_forall fun _ => continuousAt_id)).2 (by simp [ContinuousLinearMap.det])
  refine HasLocalClass.congr h₁ ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  exact (e.right_inv hy).symm

/-- Being an orientable manifold is preserved by homeomorphisms. -/
theorem IsOrientableManifold.of_homeomorph {N : Type*} [TopologicalSpace N]
    (h : IsOrientableManifold n M) (g : M ≃ₜ N) : IsOrientableManifold n N := by
  obtain ⟨hM, A, hcov, hA⟩ := h
  refine ⟨hM.of_homeomorph g, (fun e => g.symm.toOpenPartialHomeomorph.trans e) '' A, ?_, ?_⟩
  · intro y hy
    have hy' : g.symm y ∈ manifoldInterior n M := by
      rw [← image_manifoldInterior g.symm]; exact mem_image_of_mem _ hy
    obtain ⟨e, he, hye⟩ := hcov _ hy'
    exact ⟨_, mem_image_of_mem _ he, by simpa using hye⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ y ⟨hy, hy'⟩
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, univ_inter, mem_preimage] at hy hy'
    refine HasLocalClass.congr (hA e he e' he' (g.symm y) ⟨hy, hy'⟩) ?_
    exact Filter.Eventually.of_forall fun z => by simp

end Canon
