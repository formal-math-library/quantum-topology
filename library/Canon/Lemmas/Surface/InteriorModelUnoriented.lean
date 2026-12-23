/-
The interior of a compact surface as a surface over the half-plane, without orientations.
-/
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The interior of a compact surface as a surface over the half-plane, without orientations

The interior of a compact surface over any model with corners is a surface without boundary.  It
is second countable, so it has a copy whose points lie in the lowest universe, and this copy is
charted over the half-plane model.  No orientation is used; the oriented statement is
`Manifold.exists_interior_model`.

## Main statements

* `Manifold.exists_diffeomorph_overHalfSpace`: a manifold without boundary of dimension `m` over
  any model is diffeomorphic to one over the half-space of dimension `m`.
* `Manifold.connectedSpace_interior`: the interior of a connected compact Hausdorff manifold is
  connected.
* `Manifold.exists_interior_model_unoriented`: the interior of a compact Hausdorff surface is
  the image, under an open embedding, of a σ-compact Hausdorff surface without boundary over the
  half-plane whose points lie in `Type`; the latter is connected when the surface is.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Manifold

universe v

/-- A smooth manifold without boundary over a model with corners on a space of dimension
`m ≠ 0` is diffeomorphic to a smooth manifold over the half-space of dimension `m`: the same
space, each chart being followed by the model with corners, a linear isomorphism onto `ℝ^m` and
the chart of `ℝ^m` onto the open half-space. -/
theorem exists_diffeomorph_overHalfSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {m : ℕ} [NeZero m] (hE : finrank ℝ E = m) :
    ∃ (M' : Type v) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace m) M')
      (_ : IsManifold (𝓡∂ m) ∞ M'), Nonempty (M ≃ₘ^∞⟮I, 𝓡∂ m⟯ M') := by
  -- over the model vector space
  let Φ₁ : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ OverVectorSpace I M := OverVectorSpace.diffeomorph I M ∞
  -- over `ℝ^m`
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  let ψ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin m)) :=
    L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, E) (𝓡 m) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 m) 𝓘(ℝ, E) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have hsrc : ∀ x : OverVectorSpace I M, chartAt E x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 m) ∞ (ModelChange ψ (OverVectorSpace I M) hsrc) :=
    ModelChange.isManifold 𝓘(ℝ, E) (𝓡 m) hψ hψ' _ hsrc
  let Φ₂ : OverVectorSpace I M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 m⟯ ModelChange ψ (OverVectorSpace I M) hsrc :=
    ModelChange.diffeomorph 𝓘(ℝ, E) (𝓡 m) hψ hψ' _ hsrc
  -- over the half-space
  let Φ₃ := OverHalfSpace.diffeomorph m (ModelChange ψ (OverVectorSpace I M) hsrc) ∞
  exact ⟨OverHalfSpace m (ModelChange ψ (OverVectorSpace I M) hsrc), inferInstance, inferInstance,
    inferInstance, ⟨Φ₁.trans (Φ₂.trans Φ₃)⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F]
  [CompactSpace F]

/-- The interior of a connected compact Hausdorff manifold is connected: the manifold is pushed
into its interior by a map homotopic to the identity, through maps that keep the interior. -/
theorem connectedSpace_interior [ConnectedSpace F] : ConnectedSpace (J.interior F) := by
  obtain ⟨e, -, -⟩ := exists_homotopyEquiv_interior (J := J) (F := F)
  obtain ⟨G⟩ := e.left_inv
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  have hA : IsPreconnected (range e.invFun) :=
    (isConnected_range e.invFun.continuous).isPreconnected
  have hpre : IsPreconnected (univ : Set (J.interior F)) := by
    refine isPreconnected_of_forall (e.invFun x₀) fun z _ => ?_
    let γ : Path (e.invFun (e.toFun z)) z :=
      (G.evalAt z).cast (by simp) (by simp)
    refine ⟨range e.invFun ∪ range γ, subset_univ _, Or.inl (mem_range_self x₀),
      Or.inr ⟨1, γ.target⟩, ?_⟩
    exact hA.union (e.invFun (e.toFun z)) (mem_range_self _) ⟨0, γ.source⟩
      (isConnected_range γ.continuous).isPreconnected
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨e.invFun x₀⟩ }

/-- **The interior as a small surface over the half-plane.**  The interior of a compact
Hausdorff surface over any model with corners is the image, under an open embedding, of a
σ-compact Hausdorff surface without boundary over the half-plane model, whose set of points lies
in `Type`.  If the surface is connected, so is the latter. -/
theorem exists_interior_model_unoriented (hE : finrank ℝ E = 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 2) M) (_ : IsManifold (𝓡∂ 2) ∞ M)
      (_ : BoundarylessManifold (𝓡∂ 2) M) (h : M → F),
      Topology.IsOpenEmbedding h ∧ range h = J.interior F ∧
        (ConnectedSpace F → ConnectedSpace M) := by
  -- the interior, an open subset without boundary
  let U : TopologicalSpace.Opens F := ⟨J.interior F, J.isOpen_interior (n := ∞) (by simp)⟩
  have hbU : BoundarylessManifold J U :=
    ⟨fun x => J.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  -- the same surface over the half-plane
  obtain ⟨M₁, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_overHalfSpace (I := J) (m := 2) (M := U) hE
  -- it is Hausdorff, locally compact, with a countable basis
  have : SecondCountableTopology H := J.secondCountableTopology
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact H F
  have : SecondCountableTopology M₁ := Φ.toHomeomorph.symm.secondCountableTopology
  have : T2Space M₁ := Φ.toHomeomorph.t2Space
  have : LocallyCompactSpace M₁ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  -- a copy in the lowest universe
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M₁
  let e : range f ≃ₜ M₁ := hf.toHomeomorph.symm
  let hc : ChartedSpace (EuclideanHalfSpace 2) (range f) := e.chartedSpacePullback
  have hm : IsManifold (𝓡∂ 2) ∞ (range f) := e.isManifold_pullback (𝓡∂ 2) ∞
  let Ψ : range f ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M₁ := e.diffeomorphPullback (𝓡∂ 2) ∞
  have : SecondCountableTopology (range f) := e.secondCountableTopology
  have : LocallyCompactSpace (range f) := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  let k : range f ≃ₜ U := (Ψ.trans Φ.symm).toHomeomorph
  refine ⟨range f, inferInstance, inferInstance, inferInstance, hc, hm, ⟨fun y => ?_⟩,
    fun y => ((k y : U) : F), ?_, ?_, fun hF => ?_⟩
  · exact (((Ψ.trans Φ.symm).isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      (hbU.isInteriorPoint' _)
  · exact U.isOpen.isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding
  · have h1 : (fun y : range f => ((k y : U) : F)) = Subtype.val ∘ k := rfl
    rw [h1, range_comp, k.surjective.range_eq, image_univ, Subtype.range_coe]
    rfl
  · have : ConnectedSpace U := connectedSpace_interior (J := J) (F := F)
    exact k.symm.surjective.connectedSpace k.symm.continuous

end Manifold
