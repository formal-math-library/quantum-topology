import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Main
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.Double.SheetChart
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Connected

/-!
# Two-sided surfaces in oriented 3-manifolds as marked surfaces

A compact smooth two-sided surface in an oriented 3-manifold with boundary is a marked surface: in
oriented charts with the defining function as third coordinate the surface is a plane, and the
first two coordinates change with positive determinant. A surface
whose components have boundary can be marked on its boundary, three points or more on each circle
off a given finite set, and then it has an ideal triangulation.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_markedSurface`
* `Canon.MarkedSurface.exists_boundaryMarks`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane as the plane of the first two coordinates of space. -/
private def planeEmbedding : E₂ →L[ℝ] E₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun v w => by ext k; fin_cases k <;> simp
      map_smul' := fun a v => by ext k; fin_cases k <;> simp }

/-- The first two coordinates of space. -/
private def planeProjection : E₃ →L[ℝ] E₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1]
      map_add' := fun v w => by ext k; fin_cases k <;> simp
      map_smul' := fun a v => by ext k; fin_cases k <;> simp }

private theorem planeEmbedding_apply (v : E₂) : planeEmbedding v = !₂[v 0, v 1, 0] := rfl

private theorem planeProjection_apply (v : E₃) : planeProjection v = !₂[v 0, v 1] := rfl

/-- A linear map keeping the third coordinate has the determinant of its action on the plane of
the first two. -/
private theorem det_plane_block {L : E₃ →L[ℝ] E₃} (h : ∀ v, L v 2 = v 2) :
    (planeProjection.comp (L.comp planeEmbedding)).det = L.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_two, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, h]
  have e0 : planeEmbedding (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    ext k; fin_cases k <;> simp [planeEmbedding_apply]
  have e1 : planeEmbedding (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp [planeEmbedding_apply]
  simp [e0, e1, planeProjection_apply]

private theorem halfSpace_symm_val {z : E₃} (hz : z ∈ upperHalf) :
    ((𝓡∂ 3).symm z).val = z :=
  (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The change between two charts, read in space. -/
private def chartChange (a b : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (z : E₃) :
    E₃ :=
  (b (a.symm ((𝓡∂ 3).symm z))).val

/-- The points of space on which a change of charts is given. -/
private def changeDomain (a b : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    Set E₃ :=
  (𝓡∂ 3).symm ⁻¹' (a.symm ≫ₕ b).source ∩ upperHalf

private theorem contDiffOn_chartChange
    {a b : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (ha : a ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (hb : b ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) :
    ContDiffOn ℝ ∞ (chartChange a b) (changeDomain a b) :=
  contMDiffOn_iff_contDiffOn.1 <| (𝓡∂ 3).contMDiff.comp_contMDiffOn <|
    (contMDiffOn_of_mem_maximalAtlas hb).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas ha).comp
        ((𝓡∂ 3).contMDiffOn_symm.mono (by
          rw [range_modelWithCornersEuclideanHalfSpace]; exact inter_subset_right))
        fun _ hz => hz.1.1)
      fun _ hz => hz.1.2

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- The change between charts preserving an orientation has positive determinant. -/
private theorem det_chartChange_pos (o : ManifoldOrientation (𝓡∂ 3) M)
    {a b : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (ha : a ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (hb : b ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (hpa : ∀ y ∈ a.source, PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) a y)
    (hpb : ∀ y ∈ b.source, PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) b y)
    {z : E₃} (hz : z ∈ changeDomain a b) :
    0 < (fderivWithin ℝ (chartChange a b) (changeDomain a b) z).det := by
  have hopen : IsOpen ((𝓡∂ 3).symm ⁻¹' (a.symm ≫ₕ b).source) :=
    (a.symm ≫ₕ b).open_source.preimage (𝓡∂ 3).continuous_symm
  set w := (𝓡∂ 3).symm z
  have hwz : w.val = z := halfSpace_symm_val hz.2
  have hy : a.symm w ∈ a.source := a.map_target hz.1.1
  have hsymm : PreservesOrientationAt (ManifoldOrientation.halfSpace 3) o a.symm w := by
    have h := preservesOrientationAt_chart_symm o ha hy (hpa _ hy)
    rwa [a.right_inv hz.1.1] at h
  have hbd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) b (a.symm w) :=
    (isLocalDiffeomorphAt_chart_halfSpace hb hz.1.2).mdifferentiableAt (by simp)
  have had : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) a.symm w :=
    ((contMDiffOn_symm_of_mem_maximalAtlas ha).contMDiffAt
      (a.open_target.mem_nhds hz.1.1)).mdifferentiableAt (by simp)
  have hcomp := PreservesOrientationAt.comp (g := b) (f := a.symm) (hpb _ hz.1.2) hsymm hbd had
  have hd : differential (𝓡∂ 3) (𝓡∂ 3) (b ∘ a.symm) w =
      fderivWithin ℝ (chartChange a b) (changeDomain a b) z := by
    rw [differential, (hbd.comp w had).mfderiv]
    show fderivWithin ℝ _ (range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) w w) = _
    rw [show extChartAt (𝓡∂ 3) w w = w.val by simp [extChartAt, chartAt_self_eq], hwz,
      changeDomain, inter_comm, fderivWithin_inter (hopen.mem_nhds hz.1),
      range_modelWithCornersEuclideanHalfSpace]
    refine fderivWithin_congr' (fun q _ => ?_) hz.2
    simp [writtenInExtChartAt, extChartAt, chartAt_self_eq, chartChange]
  have h : PreservesOrientation (differential (𝓡∂ 3) (𝓡∂ 3) (b ∘ a.symm) w).toLinearMap
      (euclideanOrientation 3) (euclideanOrientation 3) := hcomp
  rw [hd] at h
  exact (preservesOrientation_self_iff_det_pos _ _).1 h

/-- A compact smooth two-sided surface in an oriented 3-manifold with boundary carries the
structure of a marked surface without marks, with its boundary. -/
theorem IsSmoothTwoSidedSurface.exists_markedSurface [T2Space M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hSc : IsCompact S) (o : ManifoldOrientation (𝓡∂ 3) M) :
    ∃ (T : MarkedSurface) (h : T.carrier ≃ₜ S),
      T.marked = ∅ ∧ h '' T.boundary = manifoldBoundary 2 S := by
  obtain ⟨-, U, f, hU, hf, hSeq, hreg⟩ := id hS
  have hchart : ∀ x : S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M,
      x.1 ∈ e.source ∧ e.source ⊆ U ∧
      (∀ y ∈ e.source, PreservesOrientationAt o (ManifoldOrientation.halfSpace 3) e y) ∧
      ∀ y ∈ e.source, (e y).val 2 = f y := by
    intro x
    obtain ⟨d, hd, hxd, hdU, hdf⟩ :=
      exists_levelChart hU hf (hSeq.le x.2).1 (hreg x x.2)
    obtain ⟨e, he, hxe, hsub, heq, hpos⟩ := exists_positiveChart o hd hxd
    exact ⟨e, he, hxe, hsub.trans hdU, hpos,
      fun y hy => by rw [heq y hy 2 (by decide), hdf y (hsub hy)]⟩
  choose e he hxe heU hpos hef using hchart
  have hiff : ∀ (x : S), ∀ y ∈ (e x).source, y ∈ S ↔ ((e x) y).val 2 = 0 := fun x y hy => by
    rw [hef x y hy, hSeq]
    exact and_iff_right (heU x hy)
  choose c hcs hc using fun x : S => exists_halfPlaneChart x (e x) (hiff x)
  let cs : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => hcs x ▸ hxe x
      chart_mem_atlas := fun x => mem_range_self x }
  -- a change of the charts of the surface is the plane part of a change of the charts of space
  have hrange : ∀ w ∈ range (𝓡∂ 2), planeEmbedding w ∈ upperHalf := fun w hw => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hw
    simpa [upperHalf, planeEmbedding_apply] using hw
  have hkey : ∀ (a b : S), ∀ w ∈ (𝓡∂ 2).symm ⁻¹' ((c a).symm ≫ₕ c b).source ∩ range (𝓡∂ 2),
      planeEmbedding w ∈ changeDomain (e a) (e b) ∧
      (c b ((c a).symm ((𝓡∂ 2).symm w))).val =
        planeProjection (chartChange (e a) (e b) (planeEmbedding w)) := by
    rintro a b w ⟨⟨hwt, hwb⟩, hwr⟩
    set y := (c a).symm ((𝓡∂ 2).symm w)
    have hya : y ∈ (c a).source := (c a).map_target hwt
    have hyb : y ∈ (c b).source := hwb
    have hye : (y : M) ∈ (e a).source := by rw [hcs] at hya; exact hya
    have hye' : (y : M) ∈ (e b).source := by rw [hcs] at hyb; exact hyb
    have h1 : planeCoordinates (e a y.1) = (𝓡∂ 2).symm w :=
      (hc a y hya).symm.trans ((c a).right_inv hwt)
    have h2 : (𝓡∂ 3).symm (planeEmbedding w) = e a y.1 := by
      refine Subtype.ext ((halfSpace_symm_val (hrange w hwr)).trans ?_)
      rw [← levelInclusion_planeCoordinates ((hiff a _ hye).1 y.2), h1]
      show _ = !₂[((𝓡∂ 2).symm w).val 0, ((𝓡∂ 2).symm w).val 1, 0]
      rw [show ((𝓡∂ 2).symm w).val = w from (𝓡∂ 2).right_inv hwr, planeEmbedding_apply]
    have h3 : (e a).symm ((𝓡∂ 3).symm (planeEmbedding w)) = y.1 := by
      rw [h2, (e a).left_inv hye]
    refine ⟨⟨⟨show _ ∈ (e a).target from h2 ▸ (e a).map_source hye, ?_⟩, hrange w hwr⟩, ?_⟩
    · show (e a).symm _ ∈ (e b).source
      rw [h3]
      exact hye'
    · rw [hc b y hyb]
      show _ = planeProjection (e b ((e a).symm ((𝓡∂ 3).symm (planeEmbedding w)))).val
      rw [h3]
      rfl
  have hM : IsManifold (𝓡∂ 2) ∞ S := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact (planeProjection.contDiff.comp_contDiffOn ((contDiffOn_chartChange (he a) (he b)).comp
      planeEmbedding.contDiff.contDiffOn fun w hw => (hkey a b w hw).1)).congr
      fun w hw => (hkey a b w hw).2
  let oS : ManifoldOrientation (𝓡∂ 2) S :=
    { orient := fun _ => euclideanOrientation 2
      eventually_preserves := fun x => by
        filter_upwards [(c x).open_source.mem_nhds (hcs x ▸ hxe x : x ∈ (c x).source)] with y hy
        rw [preservesOrientation_self_iff_det_pos, tangentCoordChange_def]
        have hyy : y ∈ (c y).source := hcs y ▸ hxe y
        set w := extChartAt (𝓡∂ 2) y y
        have hw : w ∈ (𝓡∂ 2).symm ⁻¹' ((c y).symm ≫ₕ c x).source ∩ range (𝓡∂ 2) := by
          have e1 : (𝓡∂ 2).symm w = c y y := (𝓡∂ 2).left_inv (c y y)
          refine ⟨⟨?_, ?_⟩, mem_range_self _⟩
          · show (𝓡∂ 2).symm w ∈ (c y).target
            rw [e1]
            exact (c y).map_source hyy
          · show (c y).symm ((𝓡∂ 2).symm w) ∈ (c x).source
            rw [e1, (c y).left_inv hyy]
            exact hy
        have hnhds : (𝓡∂ 2).symm ⁻¹' ((c y).symm ≫ₕ c x).source ∩ range (𝓡∂ 2) ∈
            𝓝[range (𝓡∂ 2)] w :=
          inter_mem (mem_nhdsWithin_of_mem_nhds ((((c y).symm ≫ₕ c x).open_source.preimage
            (𝓡∂ 2).continuous_symm).mem_nhds hw.1)) self_mem_nhdsWithin
        obtain ⟨hdom, -⟩ := hkey y x w hw
        have hd3 := (((contDiffOn_chartChange (he y) (he x)).differentiableOn (by simp)) _
          hdom).hasFDerivWithinAt
        set L := fderivWithin ℝ (chartChange (e y) (e x)) (changeDomain (e y) (e x))
          (planeEmbedding w)
        have hL2 : ∀ v, L v 2 = v 2 := fun v => by
          have hz2 : EqOn (fun z => chartChange (e y) (e x) z 2) (fun z => z 2)
              (changeDomain (e y) (e x)) := fun z hz => by
            have hys : (e y).symm ((𝓡∂ 3).symm z) ∈ (e y).source := (e y).map_target hz.1.1
            show (e x ((e y).symm ((𝓡∂ 3).symm z))).val 2 = z 2
            rw [hef x _ (show (e y).symm ((𝓡∂ 3).symm z) ∈ (e x).source from hz.1.2),
              ← hef y _ hys, (e y).right_inv hz.1.1, halfSpace_symm_val hz.2]
          have huw : UniqueDiffWithinAt ℝ (changeDomain (e y) (e x)) (planeEmbedding w) :=
            uniqueDiffOn_inter_upperHalf (((e y).symm ≫ₕ e x).open_source.preimage
              (𝓡∂ 3).continuous_symm) _ hdom
          exact DFunLike.congr_fun (huw.eq
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt _ hd3)
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivWithinAt.congr hz2
              (hz2 hdom))) v
        have hd2 : HasFDerivWithinAt (extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm)
            (planeProjection.comp (L.comp planeEmbedding)) (range (𝓡∂ 2)) w :=
          ((planeProjection.hasFDerivAt.comp_hasFDerivWithinAt w
            (hd3.comp w planeEmbedding.hasFDerivWithinAt fun v hv => (hkey y x v hv).1)).congr
            (fun v hv => (hkey y x v hv).2) (hkey y x w hw).2).mono_of_mem_nhdsWithin hnhds
        have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) w :=
          (𝓡∂ 2).uniqueDiffOn _ (mem_range_self _)
        rw [hd2.fderivWithin hu, ← ContinuousLinearMap.det, det_plane_block hL2]
        exact det_chartChange_pos o (he y) (he x) (hpos y) (hpos x) hdom }
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  exact ⟨{ carrier := S, orientation := oS, marked := ∅ }, Homeomorph.refl S, rfl,
    (image_id _).trans manifoldBoundary_eq_boundary.symm⟩

/-- A marked surface whose components all have boundary can be marked on the boundary, three
times or more on each circle and off a given finite set, and has then an ideal triangulation. -/
theorem MarkedSurface.exists_boundaryMarks (T : MarkedSurface)
    (hb : ∀ x, (connectedComponent x ∩ T.boundary).Nonempty) {Y : Set T.carrier}
    (hY : Y.Finite) :
    ∃ V : Finset T.carrier, (T.withMarked V).BoundaryMarked ∧ Disjoint (V : Set T.carrier) Y ∧
      (∀ x ∈ T.boundary, 3 ≤ ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard) ∧
      Nonempty (IdealTriangulation (T.withMarked V)) := by
  classical
  have := T.secondCountableTopology_carrier
  have hT : IsTopologicalManifoldWithBoundary 2 T.carrier :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hbd : manifoldBoundary 2 T.carrier = T.boundary := manifoldBoundary_eq_boundary
  obtain ⟨hfin, hcirc⟩ := hT.boundary_circles
  rw [hbd] at hfin hcirc
  have hthree : ∀ C : ConnectedComponents T.boundary, ∃ W : Finset T.carrier,
      (W : Set T.carrier) ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) \ Y ∧ W.card = 3 := by
    intro C
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨-, ⟨ψ⟩⟩ := hcirc z
    have : PreconnectedSpace Circle :=
      (show Function.Surjective Circle.exp from
        fun w => ⟨_, Circle.exp_arg w⟩).denseRange.preconnectedSpace
        Circle.exp.continuous
    have : Infinite Circle := infinite_univ_iff.1 (IsPreconnected.infinite_of_nontrivial
      isPreconnected_univ
      ⟨1, trivial, Circle.exp Real.pi, trivial, fun h => by
        have := congrArg (fun w : Circle => (w : ℂ)) h; norm_num at this⟩)
    have : Infinite (connectedComponent z) := ψ.toEquiv.infinite_iff.2 inferInstance
    have hinf : (Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})).Infinite :=
      Infinite.image Subtype.val_injective.injOn
        (by rw [connectedComponents_preimage_singleton]; exact infinite_coe_iff.1 this)
    exact (hinf.sdiff hY).exists_subset_card_eq 3
  choose W hW hW3 using hthree
  have := Fintype.ofFinite (ConnectedComponents T.boundary)
  let V : Finset T.carrier := Finset.univ.biUnion W
  have hcompW : ∀ x (hx : x ∈ T.boundary),
      (W (ConnectedComponents.mk ⟨x, hx⟩) : Set T.carrier) ⊆ connectedComponentIn T.boundary x := by
    intro x hx q hq
    obtain ⟨u, hu, rfl⟩ := (hW _ hq).1
    rw [connectedComponentIn_eq_image hx]
    exact ⟨u, ConnectedComponents.coe_eq_coe'.1 hu, rfl⟩
  have hcard : ∀ x ∈ T.boundary,
      3 ≤ ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard := fun x hx => by
    rw [← hW3 (ConnectedComponents.mk ⟨x, hx⟩), ← Set.ncard_coe_finset]
    refine ncard_le_ncard (fun q hq => ⟨?_, hcompW x hx hq⟩)
      (V.finite_toSet.inter_of_left _)
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hq⟩
  have hmarked : ∀ x ∈ T.boundary, ∃ q ∈ V, q ∈ connectedComponentIn T.boundary x := fun x hx => by
    have h3 := hcard x hx
    obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero
      (show ((V : Set T.carrier) ∩ connectedComponentIn T.boundary x).ncard ≠ 0 by omega)
    exact ⟨q, hq.1, hq.2⟩
  refine ⟨V, fun q hq => ?_, disjoint_left.2 fun q hq hqY => ?_, hcard, ?_⟩
  · obtain ⟨C, -, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨u, -, rfl⟩ := (hW C hq).1
    exact u.2
  · obtain ⟨C, -, hq⟩ := Finset.mem_biUnion.1 hq
    exact (hW C hq).2 hqY
  rcases nonempty_idealTriangulation_or_exceptional (T.withMarked V) hmarked (fun x => by
      obtain ⟨y, hyc, hyb⟩ := hb x
      obtain ⟨q, hq, hqy⟩ := hmarked y hyb
      refine ⟨q, hq, connectedComponent_eq hyc ▸ ?_⟩
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hyb) hqy) with h | ⟨x, h⟩
  · exact h
  obtain ⟨y, hyc, hyb⟩ := hb x
  rcases h with ⟨-, hi, -⟩ | ⟨-, -, hc⟩
  · exact absurd hyb (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hi hyc))
  · exfalso
    have h1 : ((V : Set T.carrier) ∩ connectedComponentIn T.boundary y).ncard ≤
        ((V : Set T.carrier) ∩ connectedComponent x).ncard := by
      refine ncard_le_ncard (inter_subset_inter_right _ ?_) (V.finite_toSet.inter_of_left _)
      rw [connectedComponent_eq hyc]
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hyb)
    have := hcard y hyb
    exact absurd (show ((V : Set T.carrier) ∩ connectedComponent x).ncard ≤ 2 from hc) (by omega)

end Canon
