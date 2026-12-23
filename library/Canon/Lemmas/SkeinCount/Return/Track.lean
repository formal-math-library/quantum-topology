/-
The track of a family of branes, and fundamental cycles under open embeddings.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The track as a submanifold

## Main results

* `SkeinsOnBranes.BraneFamily.exists_track_eq_range`: the track is a closed submanifold.
* `SkeinsOnBranes.homologousRel_push`: fundamental cycles off a compact set, for smooth maps that
  preserve the orientation.
-/

open AlgebraicTopology Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The track of a family of branes is a closed submanifold. -/
theorem BraneFamily.exists_track_eq_range (B : BraneFamily σ IM M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (ℝ × EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ N) (i : N → X × ℝ),
      IsClosedEmbedding i ∧ range i = track B.map := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary B.Chain) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 B.Chain
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary B.Chain) :=
    Manifold.BoundaryChart.isManifold_boundary 4 B.Chain
  let g : M ⊕ M ≃ₜ (𝓡∂ 4).boundary B.Chain :=
    B.isBoundary.2.1.toHomeomorph.trans (Homeomorph.setCongr B.isBoundary.2.2.1)
  have hg : IsOpenEmbedding (g ∘ Sum.inl) := g.isOpenEmbedding.comp IsOpenEmbedding.inl
  let V : Opens ((𝓡∂ 4).boundary B.Chain) := ⟨range (g ∘ Sum.inl), hg.isOpen_range⟩
  let e : M ≃ₜ V := hg.isEmbedding.toHomeomorph
  let _ : ChartedSpace (ℝ × EuclideanSpace ℝ (Fin 3)) (ℝ × V) :=
    (inferInstance : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) (ℝ × V))
  have : IsManifold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (ℝ × V) := by
    rw [modelWithCornersSelf_prod]
    exact (inferInstance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × V))
  have h := (Homeomorph.prodComm ℝ X).isClosedEmbedding.comp (B.isClosedEmbedding_map.comp
    ((Homeomorph.refl ℝ).prodCongr e.symm).isClosedEmbedding)
  refine ⟨ℝ × V, inferInstance, inferInstance, this, _, h, ?_⟩
  ext ⟨x, s⟩
  constructor
  · rintro ⟨⟨t, w⟩, h⟩
    obtain rfl : t = s := congrArg Prod.snd h
    exact ⟨e.symm w, congrArg Prod.fst h⟩
  · rintro ⟨m, hm⟩
    exact ⟨(s, e m), Prod.ext ((congrArg (B.map s) (e.symm_apply_apply m)).trans hm) rfl⟩

end

section Surfaces

variable {S T : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]

omit [T2Space S] in
/-- A chain that represents the orientation of a surface on `A` is carried by an injective
map that preserves the orientation there to a fundamental cycle, up to chains off the image of
`A`. -/
theorem homologousRel_push {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) T}
    {f : C(S, T)} (hi : Function.Injective f) {A : Set S} (hA : ∀ p ∈ A, (𝓡∂ 2).IsInteriorPoint p)
    (hf : ∀ p ∈ A, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f p ∧ o.PreservesAt o' f p)
    {B : Set T} (hB : IsOpen B) (hTB : (𝓡∂ 2).boundary T ⊆ B) (hAB : ∀ p ∉ A, f p ∈ B)
    (hBA : ∀ q ∉ B, ∃ p ∈ A, f p = q) {ν : singularChain S 2}
    (hν : singularChainBoundary S 2 ν ∈ singularChainsIn S Aᶜ 1)
    (hν' : ∀ p ∈ A, Manifold.IsLocalCycleAt o ν p) {z : singularChain T 2}
    (hz : Manifold.IsFundamentalCycle o' z) : HomologousRel B (singularChainPush 2 f ν) z := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hint : ∀ q ∈ Bᶜ, (𝓡∂ 2).IsInteriorPoint q := fun q hq =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q).resolve_right fun h => hq (hTB h)
  have h := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 2) hn
    hB.isClosed_compl.isCompact hint).2 (z - singularChainPush 2 f ν) ?_ fun q hq => ?_
  · rw [compl_compl] at h
    exact .of_sub h
  · rw [compl_compl, map_sub, singularChainBoundary_singularChainPush]
    exact Submodule.sub_mem _ (singularChainsIn_mono hTB _ hz.2.1)
      (singularChainPush_mem_singularChainsIn _ f hAB hν)
  · obtain ⟨p, hp, rfl⟩ := hBA q hq
    obtain ⟨w, u, hu, hw⟩ := (Manifold.IsLocalCycleAt.push hn f (hA p hp) (hint _ hq) (hf p hp).1
      (hf p hp).2 (fun y hy => hi hy) (hν' p hp)).homologousRel
        hn (hint _ hq) (hz.2.2 _ (hint _ hq))
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

end Surfaces

end SkeinsOnBranes
