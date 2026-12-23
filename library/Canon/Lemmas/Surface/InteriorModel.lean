import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The interior of a compact surface as a surface over the half-plane

The interior of a compact oriented surface over any model with corners is a surface without
boundary.  It is second countable, so it has a copy whose points lie in the lowest universe, and
this copy is charted over the half-plane model.

## Main statements

* `Manifold.exists_interior_model`: the interior of a compact Hausdorff oriented surface is the
  image, under an open embedding, of a σ-compact Hausdorff oriented surface without boundary over
  the half-plane whose points lie in `Type`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

/-- **The interior as a small oriented surface over the half-plane.**  The interior of a compact
Hausdorff oriented surface over any model with corners is the image, under an open embedding, of
a σ-compact Hausdorff oriented surface without boundary over the half-plane model, whose set of
points lies in `Type`. -/
theorem Manifold.exists_interior_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold J ∞ F] [T2Space F] [CompactSpace F] (o : Manifold.Orientation J F) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 2) M) (_ : IsManifold (𝓡∂ 2) ∞ M)
      (_ : BoundarylessManifold (𝓡∂ 2) M) (_ : Manifold.Orientation (𝓡∂ 2) M) (h : M → F),
      Topology.IsOpenEmbedding h ∧ range h = J.interior F := by
  -- the interior, an open subset without boundary
  let U : TopologicalSpace.Opens F := ⟨J.interior F, J.isOpen_interior (n := ∞) (by simp)⟩
  have hbU : BoundarylessManifold J U :=
    ⟨fun x => J.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  -- the same surface over the half-plane
  obtain ⟨M₁, _, _, _, o₁, Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) hE (o.restrictOpens U)
  -- it is Hausdorff, locally compact, with a countable basis
  have : SecondCountableTopology H := J.secondCountableTopology
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact H F
  have : SecondCountableTopology M₁ := Φ.toHomeomorph.symm.secondCountableTopology
  have : T2Space M₁ := Φ.toHomeomorph.t2Space
  have : LocallyCompactSpace M₁ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  -- a copy in the lowest universe
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M₁
  let e : range f ≃ₜ M₁ := hf.toHomeomorph.symm
  obtain ⟨hc, hm, o₀, Ψ, -, -⟩ := e.exists_orientation_pullback o₁
  have : SecondCountableTopology (range f) := e.secondCountableTopology
  have : LocallyCompactSpace (range f) := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  refine ⟨range f, inferInstance, inferInstance, inferInstance, hc, hm, ⟨fun y => ?_⟩, o₀,
    fun y => ((Φ.symm (Ψ y) : U) : F), ?_, ?_⟩
  · exact (((Ψ.trans Φ.symm).isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      (hbU.isInteriorPoint' _)
  · have h2 : Topology.IsOpenEmbedding (Subtype.val : U → F) :=
      U.isOpen.isOpenEmbedding_subtypeVal
    exact h2.comp (Ψ.trans Φ.symm).toHomeomorph.isOpenEmbedding
  · have h1 : (fun y : range f => ((Φ.symm (Ψ y) : U) : F)) =
        Subtype.val ∘ (Ψ.trans Φ.symm).toHomeomorph := rfl
    rw [h1, range_comp, (Ψ.trans Φ.symm).toHomeomorph.surjective.range_eq, image_univ,
      Subtype.range_coe]
    rfl
