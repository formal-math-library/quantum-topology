/-
The smooth structure of a surface cut open along edges of a smooth ideal triangulation.
-/
import Canon.Lemmas.Surface.Cut.SideFace

/-!
# The smooth structure of the surface of an ungluing

Let `lam` be a smooth ideal triangulation of a surface `S` over the half-plane and `U` an
ungluing of `lam` (`Surface.IdealTriangulation.Ungluing`).  The glued space of `U` is `S` cut
open along the edges whose two sides have different labels in `U`.  This file makes it a smooth
surface over the half-plane, `(IdealRealization U.side)`, with two kinds of charts:

* off the new boundary, the charts of `S` composed with the projection, which is a homeomorphism
  onto an open subset of `S` there;
* around a new boundary side, the affine chart of the glued space around that side.

The two kinds are compatible because a face of a smooth triangulation is a local diffeomorphism
at its interior points.

## Main definitions

* `Surface.IdealTriangulation.Ungluing.chartedSpace`: the charts above.  It is not an instance,
  because the glued space of a labelling has charts of its own
  (`Surface.IdealRealization.instChartedSpace`), those of the surface glued affinely.

## Main statements

* `Surface.IdealTriangulation.Ungluing.contMDiffWithinAt_proj_symm`,
  `Surface.IdealTriangulation.Ungluing.bijective_mfderivWithin_proj_symm`: the projection read in
  a chart of the cut surface is smooth up to the boundary, with bijective differential.
* `Surface.IdealTriangulation.Ungluing.isManifold`: the cut surface is a smooth manifold.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

namespace Ungluing

open IdealRealization

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E} {F₁ E₁ : Type*}

variable (U : Ungluing lam F₁ E₁)

open Classical in
/-- The charts of the glued space of an ungluing, seen as the surface cut open: around a new
boundary side, the chart of the glued space around that side; off the new boundary, the charts of
the surface composed with the projection.  Not an instance: the glued space of a labelling has
charts of its own. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) (IdealRealization U.side) where
  atlas := {e | (∃ f k, U.IsNewSide f k ∧ e = edgeChart U.sideLeTwo f k) ∨
    ∃ s : S, e = U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s}
  chartAt z :=
    if h : z ∈ U.newBoundary then
      edgeChart U.sideLeTwo (U.exists_isNewSide_of_mem h).choose
        (U.exists_isNewSide_of_mem h).choose_spec.choose
    else U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) (U.proj z)
  mem_chart_source z := by
    by_cases h : z ∈ U.newBoundary
    · rw [dif_pos h]
      exact (U.exists_isNewSide_of_mem h).choose_spec.choose_spec.2
    · rw [dif_neg h]
      exact ⟨h, mem_chart_source _ _⟩
  chart_mem_atlas z := by
    by_cases h : z ∈ U.newBoundary
    · rw [dif_pos h]
      exact Or.inl ⟨_, _, (U.exists_isNewSide_of_mem h).choose_spec.choose_spec.1, rfl⟩
    · rw [dif_neg h]
      exact Or.inr ⟨_, rfl⟩

attribute [local instance] chartedSpace

/-- The charts of the surface of an ungluing. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph (IdealRealization U.side) (EuclideanHalfSpace 2)} :
    e ∈ atlas (EuclideanHalfSpace 2) (IdealRealization U.side) ↔
      (∃ f k, U.IsNewSide f k ∧ e = edgeChart U.sideLeTwo f k) ∨
        ∃ s : S, e = U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s :=
  Iff.rfl

/-- The preferred chart at a point off the new boundary. -/
theorem chartAt_of_notMem {z : (IdealRealization U.side)} (h : z ∉ U.newBoundary) :
    chartAt (EuclideanHalfSpace 2) z =
      U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) (U.proj z) :=
  dif_neg h

/-- The preferred chart at a point of the new boundary is the chart around a new boundary
side. -/
theorem chartAt_of_mem {z : (IdealRealization U.side)} (h : z ∈ U.newBoundary) :
    ∃ f k, U.IsNewSide f k ∧ chartAt (EuclideanHalfSpace 2) z = edgeChart U.sideLeTwo f k :=
  ⟨_, _, (U.exists_isNewSide_of_mem h).choose_spec.choose_spec.1, dif_pos h⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The projection of the surface of an ungluing, read in a chart of that surface, is smooth up
to the boundary of the half-plane. -/
theorem contMDiffWithinAt_proj_symm (h : lam.IsSmooth (𝓡∂ 2) o)
    {e : OpenPartialHomeomorph (IdealRealization U.side) (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) (IdealRealization U.side)) {y : EuclideanHalfSpace 2}
    (hy : y ∈ e.target) :
    ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      (fun v => U.proj (e.symm ((𝓡∂ 2).symm v))) (range (𝓡∂ 2)) ((𝓡∂ 2) y) := by
  rcases U.mem_atlas_iff.1 he with ⟨f, k, hn, rfl⟩ | ⟨s, rfl⟩
  · have hy' : y.1 ∈ edgeRegion := U.mem_edgeRegion_of_mem_target hn hy
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (lam.sideFace (U.face f) k) (range (𝓡∂ 2)) y.1 := by
      rw [range_modelWithCornersEuclideanHalfSpace, ← contMDiffWithinAt_congr_set
        (sideDomain_eventuallyEq k hy')]
      exact h.contMDiffOn_sideFace (U.face f) k y.1 (mem_sideDomain_of_mem_edgeRegion k hy' y.2)
    refine h1.congr (fun v hv => ?_) ?_
    · rw [U.proj_edgeChart_symm hn, coe_modelSymm]
      rw [range_modelWithCornersEuclideanHalfSpace] at hv
      exact hv
    · rw [U.proj_edgeChart_symm hn, coe_modelSymm]
      exact y.2
  · have hy1 : y ∈ (chartAt (EuclideanHalfSpace 2) s).target := hy.1
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
        (extChartAt (𝓡∂ 2) s).symm (range (𝓡∂ 2)) ((𝓡∂ 2) y) :=
      contMDiffWithinAt_extChartAt_symm_range s (by
        rw [extChartAt_target]
        exact ⟨by rw [mem_preimage, (𝓡∂ 2).left_inv]; exact hy1, mem_range_self _⟩)
    have hopen : IsOpen (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target :=
      (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).open_target
    have hev : ∀ᶠ v in 𝓝[range (𝓡∂ 2)] ((𝓡∂ 2) y),
        (𝓡∂ 2).symm v ∈ (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target := by
      have hc : ContinuousWithinAt (𝓡∂ 2).symm (range (𝓡∂ 2)) ((𝓡∂ 2) y) :=
        (𝓡∂ 2).continuous_symm.continuousWithinAt
      exact hc.preimage_mem_nhdsWithin (hopen.mem_nhds (by rw [(𝓡∂ 2).left_inv]; exact hy))
    have key : ∀ y' ∈ (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target,
        U.proj ((U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).symm y') =
          (chartAt (EuclideanHalfSpace 2) s).symm y' := fun y' hy' =>
      U.offBoundary.right_inv hy'.2
    refine h1.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with v hv
      rw [key _ hv]
      rfl
    · rw [key _ (by rw [(𝓡∂ 2).left_inv]; exact hy)]
      rfl

/-- The differential of the projection of the surface of an ungluing, read in a chart of that
surface, is bijective, at the points of the boundary of the half-plane as well. -/
theorem bijective_mfderivWithin_proj_symm (h : lam.IsSmooth (𝓡∂ 2) o)
    {e : OpenPartialHomeomorph (IdealRealization U.side) (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) (IdealRealization U.side)) {y : EuclideanHalfSpace 2}
    (hy : y ∈ e.target) :
    Function.Bijective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (fun v => U.proj (e.symm ((𝓡∂ 2).symm v))) (range (𝓡∂ 2)) ((𝓡∂ 2) y)) := by
  rcases U.mem_atlas_iff.1 he with ⟨f, k, hn, rfl⟩ | ⟨s, rfl⟩
  · have hy' : y.1 ∈ edgeRegion := U.mem_edgeRegion_of_mem_target hn hy
    have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (fun v => U.proj ((edgeChart U.sideLeTwo f k).symm ((𝓡∂ 2).symm v))) (range (𝓡∂ 2))
        ((𝓡∂ 2) y) = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (lam.sideFace (U.face f) k) (range (𝓡∂ 2)) ((𝓡∂ 2) y) := by
      refine mfderivWithin_congr (fun v hv => ?_) ?_
      · rw [U.proj_edgeChart_symm hn, coe_modelSymm]
        rw [range_modelWithCornersEuclideanHalfSpace] at hv
        exact hv
      · rw [U.proj_edgeChart_symm hn, coe_modelSymm]
        exact y.2
    rw [h1, range_modelWithCornersEuclideanHalfSpace]
    have h2 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (lam.sideFace (U.face f) k)
        {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0} ((𝓡∂ 2) y) =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (lam.sideFace (U.face f) k)
          (sideDomain k) y.1 :=
      (mfderivWithin_congr_set (sideDomain_eventuallyEq k hy')).symm
    rw [h2]
    exact h.bijective_mfderivWithin_sideFace (U.face f) k
      (mem_sideDomain_of_mem_edgeRegion k hy' y.2)
  · have hy1 : y ∈ (chartAt (EuclideanHalfSpace 2) s).target := hy.1
    have hmem : (𝓡∂ 2) y ∈ (extChartAt (𝓡∂ 2) s).target := by
      rw [extChartAt_target]
      exact ⟨by rw [mem_preimage, (𝓡∂ 2).left_inv]; exact hy1, mem_range_self _⟩
    have hopen : IsOpen (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target :=
      (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).open_target
    have hev : ∀ᶠ v in 𝓝[range (𝓡∂ 2)] ((𝓡∂ 2) y),
        (𝓡∂ 2).symm v ∈ (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target := by
      have hc : ContinuousWithinAt (𝓡∂ 2).symm (range (𝓡∂ 2)) ((𝓡∂ 2) y) :=
        (𝓡∂ 2).continuous_symm.continuousWithinAt
      exact hc.preimage_mem_nhdsWithin (hopen.mem_nhds (by rw [(𝓡∂ 2).left_inv]; exact hy))
    have key : ∀ y' ∈ (U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).target,
        U.proj ((U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).symm y') =
          (chartAt (EuclideanHalfSpace 2) s).symm y' := fun y' hy' =>
      U.offBoundary.right_inv hy'.2
    have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (fun v => U.proj ((U.offBoundary ≫ₕ chartAt (EuclideanHalfSpace 2) s).symm
          ((𝓡∂ 2).symm v))) (range (𝓡∂ 2)) ((𝓡∂ 2) y) =
        mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (extChartAt (𝓡∂ 2) s).symm
          (range (𝓡∂ 2)) ((𝓡∂ 2) y) := by
      refine Filter.EventuallyEq.mfderivWithin_eq ?_ ?_
      · filter_upwards [hev] with v hv
        rw [key _ hv]
        rfl
      · rw [key _ (by rw [(𝓡∂ 2).left_inv]; exact hy)]
        rfl
    rw [h1]
    exact (isInvertible_mfderivWithin_extChartAt_symm hmem).bijective

/-- The changes of charts of the surface of an ungluing of a smooth ideal triangulation are
smooth. -/
theorem contDiffOn_transition (h : lam.IsSmooth (𝓡∂ 2) o)
    {e e' : OpenPartialHomeomorph (IdealRealization U.side) (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) (IdealRealization U.side))
    (he' : e' ∈ atlas (EuclideanHalfSpace 2) (IdealRealization U.side)) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (e.symm ≫ₕ e').source ∩ range (𝓡∂ 2)) := by
  rcases U.mem_atlas_iff.1 he' with ⟨f', k', hn', rfl⟩ | ⟨s', rfl⟩
  · rcases U.mem_atlas_iff.1 he with ⟨f, k, hn, rfl⟩ | ⟨s, rfl⟩
    · -- two charts of the glued space
      have : Fact (SideLeTwo U.side) := ⟨U.sideLeTwo⟩
      have h1 : edgeChart U.sideLeTwo f k ∈ atlasSet U.sideLeTwo := Or.inr ⟨f, k, rfl⟩
      have h2 : edgeChart U.sideLeTwo f' k' ∈ atlasSet U.sideLeTwo := Or.inr ⟨f', k', rfl⟩
      exact (@StructureGroupoid.compatible (EuclideanHalfSpace 2) _ (contDiffGroupoid ∞ (𝓡∂ 2))
        (IdealRealization U.side) _ IdealRealization.instChartedSpace
        (IdealRealization.instIsManifold ∞).toHasGroupoid _ _ h1 h2).1
    · -- from a chart of the surface to the chart around a new boundary side
      rintro w ⟨hw₁, hw₂⟩
      set c := chartAt (EuclideanHalfSpace 2) s with hc
      set e := U.offBoundary ≫ₕ c with he_def
      set e' := edgeChart U.sideLeTwo f' k' with he'_def
      set y : EuclideanHalfSpace 2 := (𝓡∂ 2).symm w with hy_def
      have hwy : (𝓡∂ 2) y = w := (𝓡∂ 2).right_inv hw₂
      have hyD : y ∈ (e.symm ≫ₕ e').source := hw₁
      have hyt : y ∈ e.target := hyD.1
      have hxe' : e.symm y ∈ e'.source := hyD.2
      have hxe : e.symm y ∈ e.source := e.map_target hyt
      have hxn : e.symm y ∉ U.newBoundary := hxe.1
      obtain ⟨x', hx'near, hx'⟩ := U.exists_of_mem_edgeNhd hn' hxe'
      have hv0 : (e' (e.symm y)).1 = sideCoord k' x' := by
        rw [← hx']
        exact U.edgeChart_mk hn' hx'near
      have hpos0 : 0 < (x' : Fin 3 → ℝ) (k' + 2) := by
        have := U.edgeChart_pos hn' hxe' hxn
        rwa [hv0, sideCoord_zero] at this
      have hpos : ∀ i, 0 < sidePoint k' (e' (e.symm y)).1 i := by
        rw [hv0, sidePoint_sideCoord k' (idealTriangle_sum x'.2 k')]
        intro i
        have key : i = k' ∨ i = k' + 1 ∨ i = k' + 2 := by
          fin_cases i <;> fin_cases k' <;> simp
        rcases key with rfl | rfl | rfl
        · exact hpos0.trans hx'near.1
        · exact hpos0.trans hx'near.2
        · exact hpos0
      have hloc := h.isLocalDiffeomorphAt_sideFace (U.face f') k' hpos
      -- the projection of a point of the overlap, in the two charts
      have hproj1 : ∀ y' ∈ (e.symm ≫ₕ e').source,
          U.proj (e.symm y') = lam.sideFace (U.face f') k' ((e.symm ≫ₕ e') y').1 := by
        intro y' hy'
        rw [← U.proj_edgeChart_symm hn']
        exact congrArg U.proj (e'.left_inv hy'.2).symm
      have hproj2 : ∀ y' ∈ e.target, U.proj (e.symm y') = c.symm y' := fun y' hy' =>
        U.offBoundary.right_inv hy'.2
      -- near `w` the transition is the local inverse of the face after the chart of the surface
      have hcont : ContinuousWithinAt (fun v => ((e.symm ≫ₕ e') ((𝓡∂ 2).symm v)).1)
          (range (𝓡∂ 2)) w := by
        have h1 : ContinuousAt (e.symm ≫ₕ e') y :=
          (e.symm ≫ₕ e').continuousAt hyD
        have h2 : ContinuousWithinAt (𝓡∂ 2).symm (range (𝓡∂ 2)) w :=
          (𝓡∂ 2).continuous_symm.continuousWithinAt
        exact continuous_subtype_val.continuousAt.comp_continuousWithinAt
          (h1.comp_continuousWithinAt h2)
      have hev1 : ∀ᶠ v in 𝓝[range (𝓡∂ 2)] w, (𝓡∂ 2).symm v ∈ (e.symm ≫ₕ e').source :=
        ((𝓡∂ 2).continuous_symm.continuousWithinAt (s := range (𝓡∂ 2))
          (x := w)).preimage_mem_nhdsWithin ((e.symm ≫ₕ e').open_source.mem_nhds hyD)
      have hev2 : ∀ᶠ v in 𝓝[range (𝓡∂ 2)] w,
          ((e.symm ≫ₕ e') ((𝓡∂ 2).symm v)).1 ∈ hloc.localInverse.target :=
        hcont.preimage_mem_nhdsWithin
          (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)
      have hEq : ((𝓡∂ 2) ∘ (e.symm ≫ₕ e') ∘ (𝓡∂ 2).symm) =ᶠ[𝓝[range (𝓡∂ 2)] w]
          (hloc.localInverse ∘ (extChartAt (𝓡∂ 2) s).symm) := by
        filter_upwards [hev1, hev2] with v hv1 hv2
        change ((e.symm ≫ₕ e') ((𝓡∂ 2).symm v)).1 =
          hloc.localInverse (c.symm ((𝓡∂ 2).symm v))
        rw [← hproj2 _ hv1.1, hproj1 _ hv1, hloc.localInverse_left_inv hv2]
      have hsm : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (hloc.localInverse ∘ (extChartAt (𝓡∂ 2) s).symm) (range (𝓡∂ 2)) w := by
        have hmem : w ∈ (extChartAt (𝓡∂ 2) s).target := by
          rw [extChartAt_target]
          exact ⟨hyt.1, hw₂⟩
        have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
            (extChartAt (𝓡∂ 2) s).symm (range (𝓡∂ 2)) w :=
          contMDiffWithinAt_extChartAt_symm_range s hmem
        have e2 : (extChartAt (𝓡∂ 2) s).symm w =
            lam.sideFace (U.face f') k' (e' (e.symm y)).1 := by
          have e1 : (extChartAt (𝓡∂ 2) s).symm w = c.symm y := rfl
          rw [e1, ← hproj2 y hyt, hproj1 y hyD]
          rfl
        have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ hloc.localInverse
            ((extChartAt (𝓡∂ 2) s).symm w) := by
          rw [e2]
          exact hloc.localInverse_contMDiffAt
        exact h2.comp_contMDiffWithinAt w h1
      exact ((contMDiffWithinAt_iff_contDiffWithinAt.1 hsm).congr_of_eventuallyEq hEq
        (hEq.self_of_nhdsWithin hw₂)).mono inter_subset_right
  · -- into a chart of the surface
    rintro w ⟨hw₁, hw₂⟩
    set c' := chartAt (EuclideanHalfSpace 2) s' with hc'
    set y : EuclideanHalfSpace 2 := (𝓡∂ 2).symm w with hy_def
    have hwy : (𝓡∂ 2) y = w := (𝓡∂ 2).right_inv hw₂
    have hyD : y ∈ (e.symm ≫ₕ (U.offBoundary ≫ₕ c')).source := hw₁
    have hyt : y ∈ e.target := hyD.1
    have h1 := U.contMDiffWithinAt_proj_symm h he hyt
    rw [hwy] at h1
    have hsrc : U.proj (e.symm y) ∈ c'.source := hyD.2.2
    have h2 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (extChartAt (𝓡∂ 2) s' ∘ fun v => U.proj (e.symm ((𝓡∂ 2).symm v))) (range (𝓡∂ 2)) w :=
      (contMDiffAt_extChartAt' hsrc).comp_contMDiffWithinAt w h1
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h2).mono inter_subset_right

/-- The surface of an ungluing of a smooth ideal triangulation is a smooth manifold over the
half-plane. -/
theorem isManifold (h : lam.IsSmooth (𝓡∂ 2) o) : IsManifold (𝓡∂ 2) ∞ (IdealRealization U.side) :=
  isManifold_of_contDiffOn (𝓡∂ 2) ∞ (IdealRealization U.side) fun _ _ he he' =>
    U.contDiffOn_transition h he he'

end Ungluing

end IdealTriangulation

end Surface
