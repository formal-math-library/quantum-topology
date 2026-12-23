/-
Frames changed by a map into the endomorphisms of three-space, and the change between two frames.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.MaurerCartan
import Canon.Manifold.Propagator

/-!
# The change between two frames

Two frames of a three-manifold differ by a map into the automorphisms of three-space, smooth
where both frames are and of positive determinant where both are positive.  For two frames
standard at infinity within the same radius it is one near the point at infinity, so it extends
smoothly by one there.

* `Manifold3.KKT.frameRatio`: the map by which two frames differ.
* `Manifold3.KKT.endRatio`: its extension by one at the point at infinity.
* `Manifold3.KKT.isFraming_frameMul`: positive changes of framings are framings.
* `Manifold3.KKT.isStandardAtInfinity_frameMul`: changes equal to one near infinity keep a frame
  standard at infinity.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- An endomorphism of positive determinant is bijective. -/
theorem bijective_of_det_pos {X : EndThree} (h : 0 < X.det) : Function.Bijective X := by
  have h' : LinearMap.det (X : VecThree →ₗ[ℝ] VecThree) ≠ 0 := h.ne'
  have hu := (LinearMap.isUnit_iff_isUnit_det (X : VecThree →ₗ[ℝ] VecThree)).2 h'.isUnit
  exact (Module.End.isUnit_iff _).1 hu

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map by which the frame `τ'` differs from `τ`. -/
def frameRatio (τ τ' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (x : M) : EndThree :=
  LinearMap.toContinuousLinearMap ((τ' x).trans (τ x).symm : VecThree →ₗ[ℝ] VecThree)

variable {τ τ' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : M → EndThree}

/-- The value of the map between two frames. -/
theorem frameRatio_apply (x : M) (v : VecThree) : frameRatio τ τ' x v = (τ x).symm (τ' x v) := rfl

/-- The map between two frames is bijective. -/
theorem bijective_frameRatio (x : M) : Function.Bijective (frameRatio τ τ' x) :=
  ((τ' x).trans (τ x).symm).bijective

/-- The second frame is the first changed by the map between them. -/
theorem frameMul_frameRatio : frameMul τ (frameRatio τ τ') = τ' := by
  funext x
  refine LinearEquiv.ext fun v => ?_
  rw [frameMul_apply τ _ (bijective_frameRatio x), frameRatio_apply, LinearEquiv.apply_symm_apply]

/-- A change by one leaves the frame. -/
theorem frameMul_eq_self {x : M} (h : g x = 1) : frameMul τ g x = τ x := by
  refine LinearEquiv.ext fun v => ?_
  have hb : Function.Bijective (g x) := by
    rw [h]
    exact Function.bijective_id
  rw [frameMul_apply τ g hb, h, one_apply_eq_self]

/-- Changing twice is changing by the product. -/
theorem frameMul_frameMul {a b : M → EndThree} (ha : ∀ x, Function.Bijective (a x))
    (hb : ∀ x, Function.Bijective (b x)) :
    frameMul (frameMul τ a) b = frameMul τ (fun x => a x * b x) := by
  funext x
  refine LinearEquiv.ext fun v => ?_
  rw [frameMul_apply _ b (hb x), frameMul_apply τ a (ha x),
    frameMul_apply τ _ (show Function.Bijective (a x * b x) from (ha x).comp (hb x))]
  rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A positive change carries the standard orientation as the frame does. -/
theorem map_frameMul {x : M} (hdet : 0 < (g x).det) :
    _root_.Orientation.map (Fin (finrank ℝ VecThree)) (frameMul τ g x)
        ((Orientation.euclidean 3).toFun 0) =
      _root_.Orientation.map (Fin (finrank ℝ VecThree)) (τ x)
        ((Orientation.euclidean 3).toFun 0) := by
  have hb := bijective_of_det_pos hdet
  rw [frameMul, dif_pos hb]
  refine (Manifold.Orientation.map_trans_apply (V₁ := VecThree) (V₂ := VecThree) _ _ _).trans
    (congrArg _ ?_)
  exact (_root_.Orientation.map_eq_iff_det_pos (M := VecThree) _ _ (by simp)).2 hdet

/-- Between positive frames the change is positive. -/
theorem det_frameRatio_pos {x : M}
    (h : _root_.Orientation.map (Fin (finrank ℝ VecThree)) (τ x)
      ((Orientation.euclidean 3).toFun 0) =
      o.toFun x)
    (h' : _root_.Orientation.map (Fin (finrank ℝ VecThree)) (τ' x)
      ((Orientation.euclidean 3).toFun 0) =
      o.toFun x) :
    0 < (frameRatio τ τ' x).det := by
  let c : _root_.Orientation ℝ VecThree (Fin (finrank ℝ VecThree)) :=
    (Orientation.euclidean 3).toFun 0
  refine (_root_.Orientation.map_eq_iff_det_pos (M := VecThree) c ((τ' x).trans (τ x).symm)
    (by simp)).1 ?_
  refine (Manifold.Orientation.map_trans_apply (τ' x) (τ x).symm c).trans ?_
  refine (congrArg _ (h'.trans h.symm)).trans ?_
  refine (Manifold.Orientation.map_trans_apply (τ x) (τ x).symm c).symm.trans ?_
  rw [LinearEquiv.self_trans_symm, _root_.Orientation.map_refl]
  rfl

/-- **A positive change of a framing is a framing.** -/
theorem isFraming_frameMul (hτ : IsFraming o τ) (hg : Continuous g)
    (hdet : ∀ x, 0 < (g x).det) : IsFraming o (frameMul τ g) := by
  refine ⟨?_, fun x => (map_frameMul (hdet x)).trans (hτ.2 x)⟩
  refine (hτ.1.comp (continuous_fst.prodMk
    ((hg.comp continuous_fst).clm_apply continuous_snd))).congr fun q => ?_
  show (⟨q.1, τ q.1 (g q.1 q.2)⟩ : TangentBundle (𝓡 3) M) = _
  rw [frameMul_apply τ g (bijective_of_det_pos (hdet q.1))]

/-- A frame read in the chart at `c`. -/
def readFrame (τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) (c y : M) : EndThree :=
  (tangentCoordChange (𝓡 3) y c y).comp
    (LinearMap.toContinuousLinearMap
      ((show VecThree ≃ₗ[ℝ] VecThree from τ y) : VecThree →ₗ[ℝ] VecThree))

/-- A smooth frame reads smoothly. -/
theorem contMDiffAt_readFrame {u : Set M}
    (hτ : IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => τ x (EuclideanSpace.single i 1)) u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EndThree) ∞ (readFrame τ x) x := by
  have hcol : ∀ j, ContMDiffAt (𝓡 3) 𝓘(ℝ, VecThree) ∞
      (fun y => readFrame τ x y (EuclideanSpace.single j 1)) x := fun j =>
    (Bundle.contMDiffAt_section x).1 ((hτ.contMDiffOn j).contMDiffAt (hu.mem_nhds hx))
  have hsum : readFrame τ x = fun y => ∑ j, ContinuousLinearMap.smulRightL ℝ VecThree VecThree
      (EuclideanSpace.proj j) (readFrame τ x y (EuclideanSpace.single j 1)) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [map_sum]
  rw [hsum]
  refine ContMDiffAt.sum fun j _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ VecThree VecThree
    (EuclideanSpace.proj j)).contDiff.comp_contMDiffAt (hcol j)

/-- **The map between two smooth frames is smooth.** -/
theorem contMDiffAt_frameRatio {u : Set M}
    (hτ : IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => τ x (EuclideanSpace.single i 1)) u)
    (hτ' : IsLocalFrameOn (𝓡 3) VecThree ∞ (fun i x => τ' x (EuclideanSpace.single i 1)) u)
    (hu : IsOpen u) {x : M} (hx : x ∈ u) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EndThree) ∞ (frameRatio τ τ') x := by
  have hb : ∀ y ∈ (extChartAt (𝓡 3) x).source, IsUnit (readFrame τ x y) := fun y hy => by
    refine isUnit_of_bijective ⟨fun a b hab => ?_, ?_⟩
    · have := congrArg (tangentCoordChange (𝓡 3) x y y) hab
      simp only [readFrame, ContinuousLinearMap.comp_apply] at this
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y),
        tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y)] at this
      exact (τ y).injective this
    · refine LinearMap.surjective_of_injective (f := (readFrame τ x y : VecThree →ₗ[ℝ] VecThree))
        fun a b hab => ?_
      have := congrArg (tangentCoordChange (𝓡 3) x y y) hab
      simp only [readFrame, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at this
      rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y),
        tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
        tangentCoordChange_self (mem_extChartAt_source y)] at this
      exact (τ y).injective this
  obtain ⟨U, hU⟩ := hb x (mem_extChartAt_source x)
  refine (((hU ▸ contDiffAt_ringInverse ℝ U :
      ContDiffAt ℝ ∞ Ring.inverse (readFrame τ x x)).comp_contMDiffAt
    (contMDiffAt_readFrame hτ hu hx)).clm_comp
      (contMDiffAt_readFrame hτ' hu hx)).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x] with y hy
  have hmul : readFrame τ' x y = readFrame τ x y * frameRatio τ τ' y :=
    ContinuousLinearMap.ext fun v => by
      show tangentCoordChange (𝓡 3) y x y (τ' y v) =
        tangentCoordChange (𝓡 3) y x y (τ y ((τ y).symm (τ' y v)))
      rw [LinearEquiv.apply_symm_apply]
  show frameRatio τ τ' y = Ring.inverse (readFrame τ x y) * readFrame τ' x y
  rw [hmul, ← mul_assoc, Ring.inverse_mul_cancel _ (hb y hy), one_mul]

variable (e : VecThree → M)

open Classical in
/-- The map between two frames of the complement of `e 0`, extended by one. -/
def endRatio (τ τ' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x) : M → EndThree :=
  fun x => if x = e 0 then 1 else frameRatio τ τ' x

variable {e} {r : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Away from the point at infinity the extension is the map between the frames. -/
theorem endRatio_of_ne {x : M} (hx : x ≠ e 0) : endRatio e τ τ' x = frameRatio τ τ' x :=
  if_neg hx

omit [IsManifold (𝓡 3) ∞ M] in
/-- The extension is bijective. -/
theorem bijective_endRatio (x : M) : Function.Bijective (endRatio e τ τ' x) := by
  rcases eq_or_ne x (e 0) with rfl | hx
  · rw [endRatio, if_pos rfl]
    exact Function.bijective_id
  · rw [endRatio_of_ne hx]
    exact bijective_frameRatio x

omit [IsManifold (𝓡 3) ∞ M] in
/-- Away from the point at infinity the changed frame is the second frame. -/
theorem frameMul_endRatio {x : M} (hx : x ≠ e 0) : frameMul τ (endRatio e τ τ') x = τ' x := by
  refine LinearEquiv.ext fun v => ?_
  rw [frameMul_apply τ _ (bijective_endRatio x), endRatio_of_ne hx, frameRatio_apply,
    LinearEquiv.apply_symm_apply]

/-- Points of the end other than the centre are not the point at infinity. -/
theorem ne_zero_of_standard (he : IsEndParametrisation o e) (hr : r ≤ 1) {w : VecThree} (hw : w ≠ 0)
    (hwr : ‖w‖ < r) : e w ≠ e 0 := fun h =>
  hw (he.2.1 (mem_ball_zero_iff.2 (hwr.trans_le hr)) (Metric.mem_ball_self one_pos) h)

/-- The image of a ball around the centre is a neighbourhood of the point at infinity. -/
theorem image_ball_mem_nhds (he : IsEndParametrisation o e) (hr : 0 < r) :
    e '' Metric.ball 0 r ∈ 𝓝 (e 0) := by
  have h := (he.1.isLocalHomeomorphOn).map_nhds_eq
    (Metric.mem_ball_self (x := (0 : VecThree)) one_pos)
  rw [← h]
  exact image_mem_map (Metric.ball_mem_nhds _ hr)

variable (hs : IsStandardAtInfinity o e r τ) (hs' : IsStandardAtInfinity o e r τ')
include hs hs'

/-- Near infinity the extension is one. -/
theorem endRatio_eq_one {w : VecThree} (hw : ‖w‖ < r) : endRatio e τ τ' (e w) = 1 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [endRatio, if_pos rfl]
  · rw [endRatio_of_ne (ne_zero_of_standard hs.1 hs.2.2.1 hw0 hw)]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [frameRatio_apply, one_apply_eq_self, LinearEquiv.symm_apply_eq,
      hs.2.2.2.2.2 w hw0 hw v, hs'.2.2.2.2.2 w hw0 hw v]

/-- **The extension is smooth.** -/
theorem contMDiff_endRatio [T1Space M] :
    ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ (endRatio e τ τ') := by
  intro x
  rcases eq_or_ne x (e 0) with rfl | hx
  · refine (contMDiffAt_const (c := (1 : EndThree))).congr_of_eventuallyEq ?_
    filter_upwards [image_ball_mem_nhds hs.1 hs.2.1] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact endRatio_eq_one hs hs' (mem_ball_zero_iff.1 hw)
  · refine (contMDiffAt_frameRatio hs.2.2.2.1 hs'.2.2.2.1 isOpen_compl_singleton
      hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact endRatio_of_ne hy

/-- **The extension is positive.** -/
theorem det_endRatio_pos (x : M) : 0 < (endRatio e τ τ' x).det := by
  rcases eq_or_ne x (e 0) with rfl | hx
  · rw [endRatio, if_pos rfl]
    show 0 < LinearMap.det ((1 : VecThree →ₗ[ℝ] VecThree))
    rw [map_one]
    exact one_pos
  · rw [endRatio_of_ne hx]
    exact det_frameRatio_pos (hs.2.2.2.2.1 x hx) (hs'.2.2.2.2.1 x hx)

omit hs' in
/-- **Changes equal to one near infinity keep a frame standard at infinity.** -/
theorem isStandardAtInfinity_frameMul (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hdet : ∀ x, 0 < (g x).det) (h1 : ∀ w, ‖w‖ < r → g (e w) = 1) :
    IsStandardAtInfinity o e r (frameMul τ g) :=
  ⟨hs.1, hs.2.1, hs.2.2.1,
    isLocalFrameOn_frameMul τ hs.2.2.2.1 hg (fun x => bijective_of_det_pos (hdet x)),
    fun p hp => (map_frameMul (hdet p)).trans (hs.2.2.2.2.1 p hp),
    fun w hw hwr v => by rw [frameMul_eq_self (h1 w hwr)]; exact hs.2.2.2.2.2 w hw hwr v⟩

end Manifold3.KKT

end
