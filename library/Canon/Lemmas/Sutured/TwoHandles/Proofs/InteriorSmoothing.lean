/-
A continuous injection of a compact three-manifold with corners into another one, with its own
model, is smoothed in the interior.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Boundary

/-!
# Smoothing in the interior between manifolds with different models

A continuous injection of a compact three-manifold with corners into a three-manifold becomes a
local diffeomorphism at every interior point after a motion of the source that fixes the boundary
and any given closed set where it needs no correction.  The two manifolds may have different models,
as a product of a surface and an interval and a manifold with boundary.

## Main results

* `Sutured.exists_isLocalDiffeomorphAt_interior`
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open BordismPresentation Manifold3.SmoothUniqueness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Smoothing in the interior.**  A continuous injection of a compact three-manifold becomes,
after a motion of the source which fixes the boundary and a closed set at whose interior points
nothing needs correction, a local diffeomorphism at every interior point. -/
theorem exists_isLocalDiffeomorphAt_interior [CompactSpace M] [T2Space M]
    (hdim : Module.finrank ℝ E = 3) {F : M → N} (hF : Continuous F) (hFi : Injective F)
    {P : Set M} (hP : IsClosed P)
    (hreg : ∀ x ∈ P, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ F x) :
    ∃ T : M ≃ₜ M, EqOn T id (I.boundary M ∪ P) ∧
      ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ (F ∘ T) x := by
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let := interiorCharts (M := M) (I := I) L
  let := interiorCharts (M := N) (I := J) (.refl ℝ _)
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I M) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace J N) := Canon.isManifold_rechartedSpace (I := J) _ _ _
  have hι := isOpenEmbedding_interiorIncl (M := M) (I := I)
  have : T2Space (InteriorSpace I M) := hι.isEmbedding.t2Space
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : SecondCountableTopology (InteriorSpace I M) := hι.isEmbedding.secondCountableTopology
  have hκ := isLocalDiffeomorph_interiorIncl (M := M) (I := I) L
  have hκ' := isLocalDiffeomorph_interiorIncl (M := N) (I := J) (.refl ℝ _)
  -- the injection of the interior is open, into the interior
  have hFo : IsOpenEmbedding (F ∘ interiorIncl I M) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hF.comp hι.continuous)
      (hFi.comp hι.injective) (Brouwer.isOpenMap_of_continuous_of_injective rfl J.continuous
        J.injective (fun p => ⟨chartAt _ p, mem_chart_source _ p⟩)
        (fun q => ⟨chartAt H' q, mem_chart_source H' q⟩) (hF.comp hι.continuous)
        (hFi.comp hι.injective))
  have hFint : ∀ x : InteriorSpace I M, J.IsInteriorPoint (F (interiorIncl I M x)) := fun x =>
    (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡 3) J hFo x).2
      BoundarylessManifold.isInteriorPoint
  let g : InteriorSpace I M → InteriorSpace J N := fun x => ⟨⟨F (interiorIncl I M x), hFint x⟩⟩
  have hg : IsOpenEmbedding g :=
    (IsOpenEmbedding.of_comp_iff g (isOpenEmbedding_interiorIncl (M := N))).1 hFo
  let W : Opens (InteriorSpace J N) := ⟨range g, hg.isOpen_range⟩
  let G₀ : InteriorSpace I M ≃ₜ W := hg.isEmbedding.toHomeomorph
  have hincl : IsLocalDiffeomorph (𝓡 3) J ∞ (interiorIncl J N ∘ Subtype.val (p := (· ∈ W))) :=
    fun w => IsLocalDiffeomorphAt.comp J N
      (FactorizationHomology.isLocalDiffeomorph_opens_val W w) (hκ' w.1)
  obtain ⟨n, e, -, he, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he' : IsInducing (EuclideanSpace.equiv (Fin n) ℝ ∘ e) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isInducing.comp he.isInducing
  obtain ⟨T, hTP, hT, hTe⟩ := exists_regular_tendsToIdAtEnd G₀ (hP.preimage hι.continuous)
    (fun x hx => IsLocalDiffeomorphAt.of_comp_left G₀.continuous.continuousAt (hincl (G₀ x))
      (IsLocalDiffeomorphAt.comp J N (hκ x) (hreg _ hx x.down.2)))
    ((EuclideanSpace.equiv (Fin n) ℝ ∘ e) ∘ interiorIncl I M) (he'.continuous.comp hι.continuous)
  obtain ⟨T', hT', hT'out⟩ := Homeomorph.exists_extend_of_tendsToIdAtEnd hι he' T hTe
  refine ⟨T', fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hi : I.IsInteriorPoint y
    · have hyP : y ∈ P :=
        hy.resolve_left fun h => (I.isBoundaryPoint_iff_not_isInteriorPoint y).1 h hi
      have h := hT' ⟨⟨y, hi⟩⟩
      rwa [hTP (show (⟨⟨y, hi⟩⟩ : InteriorSpace I M) ∈ interiorIncl I M ⁻¹' P from hyP)] at h
    · exact hT'out y fun ⟨x, hx⟩ => hi (hx ▸ x.down.2)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ ⟨⟨y, hy⟩⟩)
      (IsLocalDiffeomorphAt.comp J N (hT _) (hincl _))
      (Eventually.of_forall fun z => congrArg F (hT' z))

end Sutured
