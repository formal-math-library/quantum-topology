/-
The isomorphisms of the functors induced by affine frames that straight paths of frames trace.
-/
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FrameMotion

/-!
# Straight paths of affine frames

Along a segment of frames with non-zero vectors the affine maps of the plane form an isotopy, so
their induced functors of skein categories are isomorphic. Inside a convex set of frames with
non-zero vectors these isomorphisms compose.

## Main definitions

* `RibbonGraphB.SkeinCat.frameInduced`: the functor induced by an affine frame.
* `RibbonGraphB.SkeinCat.frameMotion`: the isomorphism traced by a segment of frames.

## Main statements

* `RibbonGraphB.SkeinCat.frameMotion_trans`: they compose inside a convex set.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The straight path from one frame to another. -/
def frameSegment (x y : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (1 - t) • x + t • y

theorem frameSegment_zero (x y : (ℝ × ℝ) × (ℝ × ℝ)) : frameSegment x y 0 = x := by
  simp [frameSegment]

theorem frameSegment_one (x y : (ℝ × ℝ) × (ℝ × ℝ)) : frameSegment x y 1 = y := by
  simp [frameSegment]

theorem contDiff_frameSegment (x y : (ℝ × ℝ) × (ℝ × ℝ)) : ContDiff ℝ ∞ (frameSegment x y) := by
  unfold frameSegment
  fun_prop

theorem frameSegment_mem {H : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hH : Convex ℝ H)
    {x y : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    frameSegment x y t ∈ H :=
  hH hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The functor of skein categories of the plane induced by an affine frame. -/
abbrev frameInduced {x : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x.2 ≠ 0) :
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  induced k θ (planeFrame x) (fun _ _ => trivial) (injective_planeFrame hx).injOn
    fun p _ => det_mfderiv_planeFrame_pos hx p

theorem frameInduced_congr {x y : (ℝ × ℝ) × (ℝ × ℝ)} (h : x = y) (hx : x.2 ≠ 0)
    (hy : y.2 ≠ 0) : frameInduced k θ (C := C) hx = frameInduced k θ hy := by
  subst h
  rfl

variable {H : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hH : Convex ℝ H) (hne : ∀ z ∈ H, z.2 ≠ 0)

include hH hne in
/-- The segment between two frames of the set gives an isotopy of the plane. -/
theorem isEmbeddingIsotopy_frameSegment {x y : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H) :
    IsEmbeddingIsotopy (fun t => planeFrame (frameSegment x y t)) (⊤ : Opens (ℝ × ℝ))
      (⊤ : Opens (ℝ × ℝ)) :=
  isEmbeddingIsotopy_planeFrame (contDiff_frameSegment x y) fun _ ht =>
    hne _ (frameSegment_mem hH hx hy ht)

/-- The isomorphism that the segment between two frames traces. -/
def frameMotion {x y : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H) :
    frameInduced k θ (C := C) (hne x hx) ≅ frameInduced k θ (hne y hy) :=
  eqToIso (frameInduced_congr k θ (frameSegment_zero x y).symm _
      (hne _ (frameSegment_mem hH hx hy (left_mem_Icc.2 zero_le_one)))) ≪≫
    inducedIsoOfIsotopy k θ (isEmbeddingIsotopy_frameSegment hH hne hx hy)
      (injective_planeFrame (hne _ (frameSegment_mem hH hx hy (left_mem_Icc.2 zero_le_one))))
      (injective_planeFrame (hne _ (frameSegment_mem hH hx hy (right_mem_Icc.2 zero_le_one))))
      (det_mfderiv_planeFrame_pos (hne _ (frameSegment_mem hH hx hy (left_mem_Icc.2 zero_le_one))))
      (det_mfderiv_planeFrame_pos
        (hne _ (frameSegment_mem hH hx hy (right_mem_Icc.2 zero_le_one)))) ≪≫
    eqToIso (frameInduced_congr k θ (frameSegment_one x y)
      (hne _ (frameSegment_mem hH hx hy (right_mem_Icc.2 zero_le_one))) _)

/-- The components are the strands traced on the segment. -/
theorem arrow_mk_frameMotion_hom_app {x y : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) :
    Arrow.mk ((frameMotion k θ hH hne hx hy).hom.app (obj k θ X)) =
      Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel
        (isEmbeddingIsotopy_frameSegment hH hne hx hy) isLevelChange_time)) := by
  simp only [frameMotion, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    inducedIsoOfIsotopy_hom_app, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact arrow_mk_eqToHom_comp _ _ _

/-- Strands along a reparametrised segment are the strands along the segment. -/
theorem arrow_mk_mapLevel_frameSegment_time {x y : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C)
    (hL : IsLevelChange (fun s => traced.time (traced.time s)) id 0 1) :
    Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel
        (isEmbeddingIsotopy_frameSegment hH hne hx hy) hL)) =
      Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel
        (isEmbeddingIsotopy_frameSegment hH hne hx hy) isLevelChange_time)) :=
  congrArg Arrow.mk (homMk_mapLevel_eq k θ _ _ hL isLevelChange_time EventuallyEq.rfl
    EventuallyEq.rfl)

theorem isLevelChange_time_time : IsLevelChange (fun s => traced.time (traced.time s)) id 0 1 where
  contDiff_time := traced.contDiff_time.comp traced.contDiff_time
  contDiff_height := contDiff_id
  time_mem _ := traced.time_mem_Icc _
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun h hh => by
    rw [traced.time_of_le hh.le, traced.time_zero]
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [traced.time_of_ge hh.le, traced.time_one]

theorem isLevelChange_time_first :
    IsLevelChange (fun s => traced.time s / 2) id 0 (1 / 2) where
  contDiff_time := traced.contDiff_time.div_const 2
  contDiff_height := contDiff_id
  time_mem s := ⟨by linarith [(traced.time_mem_Icc s).1], by linarith [(traced.time_mem_Icc s).2]⟩
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun h hh => by
    rw [traced.time_of_le hh.le, zero_div]
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [traced.time_of_ge hh.le]

theorem isLevelChange_time_second :
    IsLevelChange (fun s => (1 + traced.time s) / 2) id (1 / 2) 1 where
  contDiff_time := (contDiff_const.add traced.contDiff_time).div_const 2
  contDiff_height := contDiff_id
  time_mem s := ⟨by linarith [(traced.time_mem_Icc s).1], by linarith [(traced.time_mem_Icc s).2]⟩
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun h hh => by
    rw [traced.time_of_le hh.le, add_zero]
  time_top := (eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [traced.time_of_ge hh.le]
    norm_num

theorem isLevelChange_time_both :
    IsLevelChange (fun s => (traced.time (2 * s) + traced.time (2 * s - 1)) / 2) id 0 1 where
  contDiff_time := ((traced.contDiff_time.comp (contDiff_const.mul contDiff_id)).add
    (traced.contDiff_time.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const 2
  contDiff_height := contDiff_id
  time_mem s := by
    have h1 := traced.time_mem_Icc (2 * s)
    have h2 := traced.time_mem_Icc (2 * s - 1)
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 1 / 6 by norm_num)).mono fun h hh => by
    rw [traced.time_of_le (s := 2 * h) (by linarith),
      traced.time_of_le (s := 2 * h - 1) (by linarith)]
    norm_num
  time_top := (eventually_gt_nhds (show (5 / 6 : ℝ) < 1 by norm_num)).mono fun h hh => by
    rw [traced.time_of_ge (s := 2 * h) (by linarith),
      traced.time_of_ge (s := 2 * h - 1) (by linarith)]
    norm_num

include hH hne in
/-- **Segments compose.** -/
theorem frameMotion_trans {x y z : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    frameMotion k θ (C := C) hH hne hx hy ≪≫ frameMotion k θ hH hne hy hz =
      frameMotion k θ hH hne hx hz := by
  refine Iso.ext (NatTrans.ext (funext fun P => ?_))
  obtain ⟨X, rfl⟩ := (obj_bijective k θ).2 P
  -- one path through the middle frame
  set w : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun t =>
    x + traced.time (2 * t) • (y - x) + traced.time (2 * t - 1) • (z - y) with hw
  have hwd : ContDiff ℝ ∞ w := by
    have h1 := traced.contDiff_time
    simp only [hw]
    fun_prop
  have hwl : ∀ s, w (traced.time s / 2) = frameSegment x y (traced.time (traced.time s)) := fun s =>
    by
    have := (traced.time_mem_Icc s).2
    simp only [hw, frameSegment]
    rw [traced.time_of_le (s := 2 * (traced.time s / 2) - 1) (by linarith),
      show 2 * (traced.time s / 2) = traced.time s by ring]
    module
  have hwr : ∀ s, w ((1 + traced.time s) / 2) =
      frameSegment y z (traced.time (traced.time s)) := fun s => by
    have := (traced.time_mem_Icc s).1
    simp only [hw, frameSegment]
    rw [traced.time_of_ge (s := 2 * ((1 + traced.time s) / 2)) (by linarith),
      show 2 * ((1 + traced.time s) / 2) - 1 = traced.time s by ring]
    module
  have hw0 : w 0 = x := by
    simp [hw, traced.time_zero, traced.time_of_le (s := (-1 : ℝ)) (by norm_num)]
  have hw1 : w 1 = z := by
    simp only [hw]
    rw [traced.time_of_ge (s := 2 * 1) (by norm_num),
      traced.time_of_ge (s := 2 * 1 - 1) (by norm_num)]
    module
  have hwH : ∀ t, w t ∈ H := fun t => by
    rcases le_total t (1 / 2) with ht | ht
    · have e : w t = frameSegment x y (traced.time (2 * t)) := by
        simp only [hw, frameSegment]
        rw [traced.time_of_le (s := 2 * t - 1) (by linarith)]
        module
      exact e ▸ frameSegment_mem hH hx hy (traced.time_mem_Icc _)
    · have e : w t = frameSegment y z (traced.time (2 * t - 1)) := by
        simp only [hw, frameSegment]
        rw [traced.time_of_ge (s := 2 * t) (by linarith)]
        module
      exact e ▸ frameSegment_mem hH hy hz (traced.time_mem_Icc _)
  have hwi := isEmbeddingIsotopy_planeFrame hwd fun t _ => hne _ (hwH t)
  have hS := SurfaceDiagram.isStack_mapLevel_verticals X hwi isLevelChange_time_first
    isLevelChange_time_second isLevelChange_time_both
    (fun s hs => (eventually_lt_nhds (show s < 4 / 3 by linarith [hs.2])).mono fun u hu => by
      show _ = (traced.time (2 * (u / 2)) + traced.time (2 * (u / 2) - 1)) / 2
      rw [traced.time_of_le (s := 2 * (u / 2) - 1) (by linarith), add_zero,
        show 2 * (u / 2) = u by ring])
    (fun s hs => (eventually_gt_nhds (show -(1 / 3) < s by linarith [hs.1])).mono fun u hu => by
      show _ = (traced.time (2 * ((1 + u) / 2)) + traced.time (2 * ((1 + u) / 2) - 1)) / 2
      rw [traced.time_of_ge (s := 2 * ((1 + u) / 2)) (by linarith),
        show 2 * ((1 + u) / 2) - 1 = u by ring])
  have hxy : Arrow.mk ((frameMotion k θ hH hne hx hy).hom.app (obj k θ X)) =
      Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel hwi
        isLevelChange_time_first)) := by
    rw [arrow_mk_frameMotion_hom_app, ← arrow_mk_mapLevel_frameSegment_time k θ hH hne hx hy X
      isLevelChange_time_time]
    refine arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_
    · exact SurfaceBoundary.ext_pts (by
        rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]
        simp [SurfaceBoundary.map, hw0, frameSegment_zero])
    · exact SurfaceBoundary.ext_pts (by
        have e : w (1 / 2) = y := by
          simpa [traced.time_one, frameSegment_one] using hwl 1
        rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]
        simp only [SurfaceBoundary.map, frameSegment_one, e])
    · rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_mapLevel]
      refine congrArg (SurfaceFigure.across · _) (funext fun q => Prod.ext ?_ rfl)
      show planeFrame (w (traced.time q.2 / 2)) q.1 = _
      rw [hwl]
      rfl
  have hyz : Arrow.mk ((frameMotion k θ hH hne hy hz).hom.app (obj k θ X)) =
      Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel hwi
        isLevelChange_time_second)) := by
    rw [arrow_mk_frameMotion_hom_app, ← arrow_mk_mapLevel_frameSegment_time k θ hH hne hy hz X
      isLevelChange_time_time]
    refine arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_
    · exact SurfaceBoundary.ext_pts (by
        have e : w (1 / 2) = y := by
          simpa [traced.time_zero, frameSegment_zero] using hwr 0
        rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]
        simp only [SurfaceBoundary.map, frameSegment_zero, e])
    · exact SurfaceBoundary.ext_pts (by
        rw [IsEmbeddingIsotopy.image, IsEmbeddingIsotopy.image]
        simp [SurfaceBoundary.map, hw1, frameSegment_one])
    · rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_mapLevel]
      refine congrArg (SurfaceFigure.across · _) (funext fun q => Prod.ext ?_ rfl)
      show planeFrame (w ((1 + traced.time q.2) / 2)) q.1 = _
      rw [hwr]
      rfl
  have hxz : Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel hwi
      isLevelChange_time_both)) = Arrow.mk ((frameMotion k θ hH hne hx hz).hom.app (obj k θ X)) :=
    calc
      _ = Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel hwi isLevelChange_time)) :=
        congrArg Arrow.mk (homMk_mapLevel_eq k θ _ _ isLevelChange_time_both isLevelChange_time
          EventuallyEq.rfl EventuallyEq.rfl)
      _ = Arrow.mk (homMk k θ ((SurfaceDiagram.verticals X).mapLevel
          (isEmbeddingIsotopy_frameSegment hH hne hx hz) isLevelChange_time)) :=
        arrow_mk_mapLevel_planeFrame_eq k θ _ hwd (contDiff_frameSegment x z)
          (fun t _ => hne _ (hwH t)) (fun t ht => hne _ (frameSegment_mem hH hx hz ht))
          (fun t ht σ hσ => hne _ (hH (hwH t) (frameSegment_mem hH hx hz ht) (sub_nonneg.2 hσ.2)
            hσ.1 (sub_add_cancel _ _)))
          isLevelChange_time (by rw [hw0, frameSegment_zero]) (by rw [hw1, frameSegment_one])
      _ = _ := (arrow_mk_frameMotion_hom_app k θ hH hne hx hz X).symm
  rw [Iso.trans_hom, NatTrans.comp_app]
  refine Arrow.mk_injective _ _ ?_
  rw [eq_eqToHom_comp_of_arrow_mk_eq hxy (congrArg (·.left) hxy) (congrArg (·.right) hxy),
    eq_eqToHom_comp_of_arrow_mk_eq hyz (congrArg (·.left) hyz) (congrArg (·.right) hyz)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% homMk_comp_homMk k θ hS, arrow_mk_eqToHom_comp, hxz]

end SkeinCat

end RibbonGraphB

end
