/-
The level of a tower all of whose boundary is cusp part.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalMeasure
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerExists
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInvariant
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.SurfaceFamily

/-!
# Levels with the whole boundary in the cusps

A level with the tower shape and the whole boundary in the cusps is the first one: a manifold
modelled on it is a toral piece and has a least cut surface whose class is not fibred.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.isToralPiece`
* `Manifold3.Hyperbolisation.IsTowerShape.exists_isTopCutSurface_minimal`
* `Manifold3.Hyperbolisation.isTopCutSurface_of_normalMeasure_le`: a least surface there is one
  of least measure among those.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Metric
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] {A C L : Set E}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- At the first level each component of the cusp part is a torus. -/
theorem IsTowerShape.nonempty_torus (hs : IsTowerShape A C L) (hsub : setBoundary A ⊆ C) {x : E}
    (hx : x ∈ C) : Nonempty (Circle × Circle ≃ₜ connectedComponentIn C x) := by
  have h0 : outerBoundary A C = ∅ := by rw [outerBoundary, sdiff_eq_empty.2 hsub, closure_empty]
  rcases hs.cusp_cases x hx with ⟨-, h⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact h
  · exact absurd ((he (1, ⟨1, by norm_num⟩)).2.2 (by norm_num)) (by simp [h0])
  · exact absurd ((he (⟨1, by norm_num⟩, ⟨1, by norm_num⟩)).2.2 (.inl (by norm_num))) (by simp [h0])

omit [T2Space M] in
/-- **The first level is a toral piece.** -/
theorem IsTowerShape.isToralPiece (hs : IsTowerShape A C L) (hsub : setBoundary A ⊆ C)
    (g : M ≃ₜ A) (hor : Canon.IsOrientableManifold 3 M) (hirr : IsIrreducible M) :
    NormalSurfaces.TorusUniqueness.IsToralPiece M := by
  obtain ⟨rfl, -, f₀, hno, -⟩ := hs.off_or_top.resolve_left (not_not.2 hsub)
  have hM := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hb : TopManifold.boundary 3 M = Canon.manifoldBoundary 3 M := hM.boundary_eq_other
  have hi : g '' TopManifold.boundary 3 M = TopManifold.boundary 3 A :=
    TopManifold.image_boundary g
  have hpre : (Subtype.val ⁻¹' setBoundary A : Set A) = TopManifold.boundary 3 A :=
    preimage_image_eq _ Subtype.val_injective
  have hne : (TopManifold.boundary 3 M).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [← hi, h, image_empty] at hno
    exact hno ⟨0, continuousOn_empty _, fun _ hx => hx.elim⟩
  refine ⟨inferInstance, inferInstance, hor, hirr.toOther hM, hb ▸ hne, fun x hx => ?_, ?_⟩
  · rw [← hb] at hx ⊢
    have hgx : (g x : E) ∈ setBoundary A := ⟨g x, hi ▸ ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨e⟩ := hs.nonempty_torus hsub hgx
    have hv : Subtype.val '' (g '' connectedComponentIn (TopManifold.boundary 3 M) x) =
        connectedComponentIn (setBoundary A) (g x) := by
      rw [g.image_connectedComponentIn hx, hi]
      refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨g x, mem_connectedComponentIn (hi ▸ ⟨x, hx, rfl⟩), rfl⟩
          (image_mono (connectedComponentIn_subset _ _))) fun a ha => ?_
      have hK : connectedComponentIn (setBoundary A) (g x) ⊆ A :=
        (connectedComponentIn_subset _ _).trans (Subtype.coe_image_subset _ _)
      refine ⟨⟨a, hK ha⟩, IsPreconnected.subset_connectedComponentIn
        (s := Subtype.val ⁻¹' connectedComponentIn (setBoundary A) (g x)) ?_
        (mem_connectedComponentIn hgx) (fun b hb' => hpre.subset
          (mem_preimage.2 (connectedComponentIn_subset (setBoundary A) _ hb'))) ha, rfl⟩
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hK]
      exact isPreconnected_connectedComponentIn
    exact ⟨((g.image _).trans (IsEmbedding.subtypeVal.homeomorphImage _)).trans
      ((Homeomorph.setCongr hv).trans e.symm)⟩
  · rw [← hb, ← TopManifold.image_boundary g.symm, ← hpre]
    exact hs.injective.image g.symm

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The first level has a least cut surface whose class is not fibred.** -/
theorem IsTowerShape.exists_isTopCutSurface_minimal (hs : IsTowerShape A C L)
    (hsub : setBoundary A ⊆ C) (g : M ≃ₜ A) (hor : Canon.IsOrientableManifold 3 M)
    {α : Type*} [LinearOrder α] [WellFoundedLT α] (μ : Set M → α) :
    ∃ S : Set M, IsTopCutSurface S ∧ ∀ T, IsTopCutSurface T → μ S ≤ μ T := by
  obtain ⟨-, -, f₀, hno, hf₀⟩ := hs.off_or_top.resolve_left (not_not.2 hsub)
  have hM := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hi : g '' Canon.manifoldBoundary 3 M = TopManifold.boundary 3 A := by
    rw [← hM.boundary_eq_other]
    exact TopManifold.image_boundary g
  refine NormalSurfaces.Haken.Hierarchy.exists_isTopCutSurface_minimal
    (f₀.comp (g : C(M, A))) (fun ⟨θ, hθ, hθf⟩ => hno ⟨θ ∘ g.symm, ?_, ?_⟩) (fun f hf => ?_) μ
  · rw [← hi]
    exact hθ.comp g.symm.continuous.continuousOn fun a ⟨y, hy, hya⟩ => by
      rwa [← hya, g.symm_apply_apply]
  · rw [← hi]
    rintro _ ⟨y, hy, rfl⟩
    simpa using hθf y hy
  · have h := (hf₀ (f.comp (g.symm : C(A, M))) ?_).comp_homeomorph g
    · rwa [show (f.comp (g.symm : C(A, M))).comp (g : C(M, A)) = f from
        ContinuousMap.ext fun a => congrArg f (g.symm_apply_apply a)] at h
    · rw [← hi]
      rintro _ ⟨y, hy, rfl⟩
      simpa using hf hy

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A least cut surface at the first level** of a stage: the stage is a toral piece, and the
surface has a class that is not fibred and is least for the measure among such surfaces. -/
theorem isTopCutSurface_of_normalMeasure_le (oN : Canon.ManifoldOrientation (𝓡 3) N)
    {k : N → ℝ} [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (hk : Canon.Chartwise.IsStage univ k)
    (d : LevelDatum towerInvariant {x // 0 ≤ k x}) {S : Set {x // 0 ≤ k x}} (hS : IsCutSurface S)
    (hleast : ∀ T, IsCutSurface T → normalMeasure d S ≤ normalMeasure d T)
    (htop : setBoundary d.carrier ⊆ d.cusp) :
    NormalSurfaces.TorusUniqueness.IsToralPiece {x // 0 ≤ k x} ∧ IsTopCutSurface S ∧
      ∀ T, IsTopCutSurface T → surfaceMeasure d S ≤ surfaceMeasure d T := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hor : Canon.IsOrientableManifold 3 {x // 0 ≤ k x} :=
    hk.isCompactSide.isOrientableManifold (Canon.isOrientableManifold_of_manifoldOrientation oN)
  have : CompactSpace {x // 0 ≤ k x} :=
    isCompact_iff_compactSpace.1 hk.isCompactSide.isCompact
  have : ConnectedSpace {x // 0 ≤ k x} := isConnected_iff_connectedSpace.1 hk.isConnected
  obtain ⟨e⟩ := nonempty_homeomorph_connectedComponent_self d.point
  let g : {x // 0 ≤ k x} ≃ₜ d.carrier := e.symm.trans d.model
  obtain ⟨T₀, hT₀, -⟩ :=
    d.property.1.exists_isTopCutSurface_minimal htop g hor (surfaceMeasure d)
  have hT₀' := isTopCutSurface_iff.1 hT₀
  refine ⟨d.property.1.isToralPiece htop g hor
    (isIrreducible_side oN hk.isCompactSide hk.spheresBoundBalls),
    isTopCutSurface_iff.2 ⟨hS,
      hasNonFibredClass_of_normalMeasure_le htop hT₀'.2 (hleast _ hT₀'.1)⟩, fun T hT => ?_⟩
  exact surfaceMeasure_le_of_normalMeasure_le (fun _ => (isTopCutSurface_iff.1 hT).2)
    (hleast _ hT.isCutSurface)

end Manifold3.Hyperbolisation

end
