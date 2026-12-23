/-
A least copy of a cut surface is a rim stage.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialRim
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.LevelStage
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.SlideShortcut
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalCopy

/-!
# Least copies of cut surfaces as stages

A copy is carried into the manifold of its surface by an open embedding with closed range, so no
rim circle of a copy of a cut surface lies in a disc of the boundary, and returning arcs of the
boundary close up for the copy if they do for the surface. A least copy then has no shortcuts,
hence it is a stage.

## Main results

* `Manifold3.Hyperbolisation.HasReturningArcs.of_isOpenEmbedding`
* `Manifold3.Hyperbolisation.IsCopy.rim_not_subset_disc`
* `Manifold3.Hyperbolisation.IsCopy.exists_rimStage`
-/

noncomputable section

open Set Metric Function Topology Filter TopManifold
open NormalSurfaces.Haken.Hierarchy (IsCutSurface)
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

/-- Returning arcs close up in a compact open part if they do in the whole space. -/
theorem HasReturningArcs.of_isOpenEmbedding {M M' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [CompactSpace M] [T2Space M'] {ι : M → M'} (hι : IsOpenEmbedding ι)
    {S B : Set M} {S' B' : Set M'} (hS : ι '' S = S') (hB : ∀ x, ι x ∈ B' ↔ x ∈ B)
    (h : HasReturningArcs S' B') : HasReturningArcs S B := by
  rintro a b δ hδ hfree ha hb ⟨γ, hγS, hγ⟩
  let κ : B → B' := fun x => ⟨ι x, (hB x).2 x.2⟩
  have hκc : Continuous κ := (hι.continuous.comp continuous_subtype_val).subtype_mk _
  have hrange : range κ = Subtype.val ⁻¹' range ι := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
      fun ⟨x, hx⟩ => ⟨⟨x, (hB x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  have hκ : IsOpenEmbedding κ :=
    ⟨IsEmbedding.of_comp hκc continuous_subtype_val
      (hι.isEmbedding.comp IsEmbedding.subtypeVal),
      hrange ▸ hι.isOpen_range.preimage continuous_subtype_val⟩
  have hcl : IsClosed (range κ) :=
    hrange ▸ (isCompact_range hι.continuous).isClosed.preimage continuous_subtype_val
  -- the retraction to the part
  have hr : Continuous (extend κ id fun _ => a) := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range κ
    · obtain ⟨x, rfl⟩ := hy
      rw [← hκ.continuousAt_iff, extend_comp hκ.injective]
      exact continuousAt_id
    · refine (continuousAt_const (y := a)).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
      rw [extend_apply' _ _ _ hz]
  have hrκ : ∀ x, extend κ id (fun _ => a) (κ x) = x := hκ.injective.extend_apply _ _
  obtain ⟨β, hβi, hβS, hnull⟩ := h (κ a) (κ b) (δ.map hκc) (hκ.injective.comp hδ)
    (fun t ht => hfree t (hι.injective.mem_set_image.1 (hS.ge ht)))
    (hS.le ⟨a, ha, rfl⟩) (hS.le ⟨b, hb, rfl⟩)
    ⟨γ.map hι.continuous, by
      rintro _ ⟨t, rfl⟩
      exact hS.le ⟨γ t, hγS (mem_range_self t), rfl⟩,
      hγ.map ⟨ι, hι.continuous⟩⟩
  have hin : ∀ t, ∃ x : B, κ x = β t ∧ (x : M) ∈ S := fun t => by
    obtain ⟨x, hx, hxt⟩ := hS.ge (hβS t)
    exact ⟨⟨x, (hB x).1 (hxt ▸ (β t).2)⟩, Subtype.ext hxt, hx⟩
  refine ⟨(β.map hr).cast (hrκ b).symm (hrκ a).symm, fun s t hst => ?_, fun t => ?_, ?_⟩
  · obtain ⟨x, hx, -⟩ := hin s
    obtain ⟨y, hy, -⟩ := hin t
    refine hβi ?_
    have hst' : extend κ id (fun _ => a) (β s) = extend κ id (fun _ => a) (β t) := hst
    rw [← hx, ← hy, hrκ, hrκ] at hst'
    rw [← hx, ← hy, hst']
  · obtain ⟨x, hx, hxS⟩ := hin t
    show ((extend κ id (fun _ => a) (β t) : B) : M) ∈ S
    rwa [← hx, hrκ]
  · obtain ⟨F⟩ := hnull
    let r : C(B', B) := ⟨_, hr⟩
    refine ⟨⟨⟨r.comp F.toHomotopy.toContinuousMap, fun t => ?_, fun t => ?_⟩, fun t u hu => ?_⟩⟩
    · show r (F (0, t)) = (δ.trans _) t
      rw [F.apply_zero]
      show extend κ id (fun _ => a) (((δ.map hκc).trans β) t) = _
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
      split_ifs
      exacts [hrκ _, rfl]
    · show r (F (1, t)) = a
      rw [F.apply_one]
      exact hrκ a
    · show r (F (t, u)) = (δ.trans _) u
      rw [F.eq_fst t hu]
      show extend κ id (fun _ => a) (((δ.map hκc).trans β) u) = _
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
      split_ifs
      exacts [hrκ _, rfl]

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]

section

variable {Inv : LevelProperty} {d : LevelDatum Inv X} {S₀ : Set X} {S H : Set d.E}

/-- Returning arcs close up for a copy if they do for the surface. -/
theorem IsCopy.hasReturningArcs (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hret : HasReturningArcs S₀ (Canon.manifoldBoundary 3 X)) :
    HasReturningArcs (Subtype.val ⁻¹' S : Set d.carrier) (boundary 3 d.carrier) := by
  obtain ⟨ι, hι, hιS, hιb⟩ := h.exists_openEmbedding hsub
  have hA : IsCompact d.carrier :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron
  have : CompactSpace d.carrier := isCompact_iff_compactSpace.1 hA
  refine hret.of_isOpenEmbedding hι hιS fun w => ?_
  rw [← boundary_eq_other_of_chartedSpace]
  exact hιb w

/-- No rim circle of a copy of a cut surface lies in a disc of the boundary. -/
theorem IsCopy.rim_not_subset_disc [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X]
    (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point) (hS₀ : IsCutSurface S₀)
    {G : ℂ → boundary 3 d.carrier} (hG : Canon.IsDiscMap G) {z : boundary 3 d.carrier}
    (hz : (z : d.E) ∈ S) :
    ¬ connectedComponentIn {w : boundary 3 d.carrier | (w : d.E) ∈ S} z ⊆
      G '' closedBall 0 1 := by
  intro hsubG
  obtain ⟨ι, hι, hιS, hιb⟩ := h.exists_openEmbedding hsub
  let κ : boundary 3 d.carrier → Canon.manifoldBoundary 3 X := fun w =>
    ⟨ι w, boundary_eq_other_of_chartedSpace (n := 3) (X := X) ▸ (hιb w).2 w.2⟩
  have hκc : Continuous κ := (hι.continuous.comp continuous_subtype_val).subtype_mk _
  have hκ : IsEmbedding κ :=
    IsEmbedding.of_comp hκc continuous_subtype_val (hι.isEmbedding.comp IsEmbedding.subtypeVal)
  refine hS₀.rim_not_subset_disc (G := κ ∘ G) (z := κ z)
    ⟨hκc.comp_continuousOn hG.continuousOn, fun u hu v hv huv =>
      hG.injOn hu hv (hκ.injective huv)⟩ (hιS.le ⟨_, hz, rfl⟩) ?_
  set R := connectedComponentIn (Subtype.val ⁻¹' S₀) (κ z)
  have hR : R ⊆ κ '' {w : boundary 3 d.carrier | (w : d.E) ∈ S} := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hιS.ge (connectedComponentIn_subset (Subtype.val ⁻¹' S₀) _ hy)
    refine ⟨⟨x, (hιb x).1 ?_⟩, hx, Subtype.ext hxy⟩
    rw [boundary_eq_other_of_chartedSpace, hxy]
    exact y.2
  have hpre : IsPreconnected (κ ⁻¹' R) := by
    rw [← hκ.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hR.trans (image_subset_range _ _))]
    exact isPreconnected_connectedComponentIn
  have hback : κ ⁻¹' R ⊆ connectedComponentIn {w : boundary 3 d.carrier | (w : d.E) ∈ S} z :=
    hpre.subset_connectedComponentIn (mem_connectedComponentIn (hιS.le ⟨_, hz, rfl⟩))
      fun w hw => hκ.injective.mem_set_image.1 (hR hw)
  intro y hy
  obtain ⟨w, -, rfl⟩ := hR hy
  obtain ⟨u, hu, huw⟩ := hsubG (hback hy)
  exact ⟨u, hu, congrArg κ huw⟩

end

variable [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] {d : LevelDatum towerInvariant X} {S₀ : Set X}
  {S H : Set d.E}

/-- **A least copy of a cut surface is a stage.** -/
theorem IsCopy.exists_rimStage (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hS₀ : IsCutSurface S₀) (hret : HasReturningArcs S₀ (Canon.manifoldBoundary 3 X)) :
    ∃ T : Canon.TwoSidedCut d.carrier, T.surface = Subtype.val ⁻¹' S ∧
      IsRimStage T (boundary 3 d.carrier) (Subtype.val ⁻¹' d.cusp)
        (Subtype.val ⁻¹' (d.cusp ∩ outerBoundary d.carrier d.cusp))
        (Subtype.val ⁻¹' d.sides) := by
  have hs : IsTowerShape d.carrier d.cusp d.sides := d.property.1
  have hA : IsCompact d.carrier :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron
  have hCb : d.cusp ∩ outerBoundary d.carrier d.cusp ⊆ setBoundary d.carrier :=
    inter_subset_left.trans d.level.cusp_subset
  obtain ⟨T, hT, -, hTH⟩ := h.band.exists_twoSidedCut hA
  have hR : IsRimmedCut T (boundary 3 d.carrier) := isRimmedCut_boundary d.level.isManifold h.band T
    hT fun G hG z hz => h.rim_not_subset_disc hsub hS₀ hG hz
  have hret' : HasReturningArcs T.surface (boundary 3 d.carrier) :=
    hT ▸ h.hasReturningArcs hsub hret
  have : LocallyPathConnectedSpace T.surface := by
    rw [hT]
    exact h.band.witness.2.2.2.1.toOther.locallyPathConnectedSpace
  have hF : IsFrontierCrossing T (Subtype.val ⁻¹' (d.cusp ∩ outerBoundary d.carrier d.cusp)) := by
    refine ⟨hs.exists_frontier_circle d.level, ?_,
      h.transverse_frontier.both_sides (hCb.trans (setBoundary_subset _)) hT hTH⟩
    rw [hT, ← preimage_inter]
    exact h.transverse_frontier.1.preimage Subtype.val_injective.injOn
  have hcases := hs.hasCuspCases d.level
  have hL : d.sides ⊆ d.cusp ∩ outerBoundary d.carrier d.cusp :=
    hs.sides_subset_frontier d.level.sides_subset
  have hshort := h.hasNoShortcut hmin h.isConnected_carrier T hT hR rfl preimage_frontier_eq hF
    hcases hL hret'
  have hcusp : (Subtype.val ⁻¹' d.cusp : Set d.carrier) ⊆ boundary 3 d.carrier := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := d.level.cusp_subset hx
    exact Subtype.ext hyx ▸ hy
  exact ⟨T, hT, hR, hret'.hasRimBigons, hF, hshort, exists_boundary_chart d.level.isManifold,
    (Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.cusp).isClosed.preimage
      continuous_subtype_val, hcusp, preimage_frontier_eq, hs.injective, hcases,
    d.level.isOpen_inner, preimage_mono hL, hs.annulus_sides d.level⟩

end Manifold3.Hyperbolisation

end
