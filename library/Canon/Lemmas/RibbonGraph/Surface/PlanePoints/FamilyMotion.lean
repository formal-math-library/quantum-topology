/-
Points moved along segments of affine frames inside disjoint embedded planes.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.ChartTrack
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FrameIso

/-!
# Moving points inside disjoint embedded planes

Inside disjoint embedded planes, segments in a convex set of affine frames trace natural
isomorphisms of the functors of points and coupons at the frames. They compose, and two charts
give the same isomorphism when they describe the same moving framed points.

## Main definitions

* `RibbonGraphB.SkeinCat.chartPoints`: points at frames in the planes.
* `RibbonGraphB.SkeinCat.chartMotion`: the isomorphism.

## Main statements

* `RibbonGraphB.SkeinCat.chartPoints_eq`: these are the points at the framed centres.
* `RibbonGraphB.SkeinCat.chartMotion_trans`, `chartMotion_refl`: they compose.
* `RibbonGraphB.SkeinCat.arrow_mk_chartMotion_congr`: independence of the charts.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

/-- Families of morphisms that are equal as arrows in each place are equal as arrows. -/
theorem arrow_mk_pi {ι : Type*} {D : ι → Type*} [∀ i, Category (D i)] {P Q P' Q' : ∀ i, D i}
    {f : P ⟶ Q} {g : P' ⟶ Q'} (h : ∀ i, Arrow.mk (f i) = Arrow.mk (g i)) :
    Arrow.mk f = Arrow.mk g := by
  obtain rfl : P = P' := funext fun i => congrArg (·.left) (h i)
  obtain rfl : Q = Q' := funext fun i => congrArg (·.right) (h i)
  exact congrArg Arrow.mk (funext fun i => Arrow.mk_injective _ _ (h i))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {r : ℕ} {U : Opens N}
  {χ : Fin r → PlaneEmbedding N} (hχ : PlaneEmbedding.PairwiseDisjoint χ)
  (hle : ∀ i, (χ i).range ≤ U)

/-- The functor induced by an embedded plane into its range. -/
abbrev planeInduced (φ : PlaneEmbedding N) :
    SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ φ.range :=
  induced k θ φ.toFun (fun p _ => φ.mem_range p) φ.injective.injOn fun p _ => φ.det_pos p

/-- Points and coupons at affine frames inside disjoint embedded planes. -/
def chartPoints {x : Fin r → (ℝ × ℝ) × (ℝ × ℝ)} (hx : ∀ i, (x i).2 ≠ 0) :
    (Fin r → C) ⥤ SkeinCat k θ U :=
  Functor.pi (fun i => (pointCoupon k θ hθ ⋙ frameInduced k θ (hx i)) ⋙ planeInduced k θ (χ i)) ⋙
    juxtaposeFamily k θ hle hχ

/-- These are the points at the framed centres. -/
theorem chartPoints_eq {x : Fin r → (ℝ × ℝ) × (ℝ × ℝ)} (hx : ∀ i, (x i).2 ≠ 0)
    {ψ : Fin r → PlaneEmbedding N} (hψ : PlaneEmbedding.PairwiseDisjoint ψ)
    (hle' : ∀ i, (ψ i).range ≤ U)
    (h : ∀ i, (ψ i).framed = tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ i).toFun
      (⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    chartPoints k θ hθ hχ hle hx = pointsOf k θ hθ hψ hle' := by
  have hr : ∀ i, ((χ i).frame (hx i)).range ≤ (χ i).range := fun i =>
    range_comp_subset_range (planeFrame (x i)) (χ i).toFun
  rw [pointsOf_congr k θ hθ hψ (hχ.mono hr) hle' (fun i => (hr i).trans (hle i))
      fun i => (h i).trans ((χ i).framed_frame (hx i)).symm,
    pointsOf_eq_pi_comp k θ hθ (hχ.mono hr) _ hle hχ hr hr fun _ => rfl, chartPoints]
  refine congrArg (fun G : ∀ i, C ⥤ SkeinCat k θ (χ i).range =>
    Functor.pi G ⋙ juxtaposeFamily k θ hle hχ) (funext fun i => ?_)
  exact (Functor.assoc _ _ _).trans (congrArg (pointCoupon k θ hθ ⋙ ·)
    (induced_comp k θ (planeFrame (x i)) (contMDiff_planeFrame _) (injective_planeFrame (hx i))
      (det_mfderiv_planeFrame_pos (hx i)) _ (χ i).toFun (χ i).contMDiff (χ i).injective
      (χ i).det_pos _ ((χ i).frame (hx i)).contMDiff ((χ i).frame (hx i)).injective
      ((χ i).frame (hx i)).det_pos _))

variable {H : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hH : Convex ℝ H) (hne : ∀ z ∈ H, z.2 ≠ 0)
  {x y z : Fin r → (ℝ × ℝ) × (ℝ × ℝ)} (hx : ∀ i, x i ∈ H) (hy : ∀ i, y i ∈ H) (hz : ∀ i, z i ∈ H)

/-- The isomorphism that the segments between two families of frames trace. -/
def chartMotion : chartPoints k θ hθ hχ hle (fun i => hne _ (hx i)) ≅
    chartPoints k θ hθ hχ hle (fun i => hne _ (hy i)) :=
  Functor.isoWhiskerRight (NatIso.pi fun i => Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (pointCoupon k θ hθ) (frameMotion k θ hH hne (hx i) (hy i)))
      (planeInduced k θ (χ i)))
    (juxtaposeFamily k θ hle hχ)

/-- **They compose.** -/
theorem chartMotion_trans :
    chartMotion k θ hθ hχ hle hH hne hx hy ≪≫ chartMotion k θ hθ hχ hle hH hne hy hz =
      chartMotion k θ hθ hχ hle hH hne hx hz := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  refine (Functor.map_comp _ _ _).symm.trans
    (congrArg (juxtaposeFamily k θ hle hχ).map (funext fun i => ?_))
  refine (Functor.map_comp _ _ _).symm.trans (congrArg (planeInduced k θ (χ i)).map ?_)
  exact congrArg (fun e => e.hom.app ((pointCoupon k θ hθ).obj (X i)))
    (frameMotion_trans k θ hH hne (hx i) (hy i) (hz i))

/-- At one family of frames it is the identity. -/
theorem chartMotion_refl : chartMotion k θ hθ hχ hle hH hne hx hx = Iso.refl _ := by
  have h := congrArg Iso.hom (chartMotion_trans k θ hθ hχ hle hH hne hx hx hx)
  rw [Iso.trans_hom] at h
  exact Iso.ext ((cancel_epi (chartMotion k θ hθ hχ hle hH hne hx hx).hom).1
    (h.trans (Category.comp_id _).symm))

/-- The component is the morphism of diagrams beside each other with the strands of the moving
points, read on any times that run along the segments. -/
theorem exists_arrow_mk_chartMotion_app (X : Fin r → C) {u : Fin r → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (huH : ∀ i t, u i t ∈ H) (h0 : ∀ i, u i 0 = x i)
    (h1 : ∀ i, u i 1 = y i) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (D : SurfaceDiagram U A B),
      Arrow.mk ((chartMotion k θ hθ hχ hle hH hne hx hy).hom.app X) = Arrow.mk (homMk k θ D) ∧
        D.figure = ⨆ i, ((SurfaceDiagram.verticals (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
          centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X i) true)).mapLevel
            ((χ i).isEmbeddingIsotopy_frame (hu i) fun t _ => hne _ (huH i t))
            isLevelChange_time).figure := by
  set P := fun i => SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ)) centreFramed trivial
    (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X i) true
  set T := fun i => (SurfaceDiagram.verticals (P i)).mapLevel
    ((χ i).isEmbeddingIsotopy_frame (hu i) fun t _ => hne _ (huH i t)) isLevelChange_time with hT
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hχ T
  refine ⟨_, _, D, ?_, hD⟩
  have hslot : ∀ i, Arrow.mk ((planeInduced k θ (χ i)).map
      ((frameMotion k θ hH hne (hx i) (hy i)).hom.app ((pointCoupon k θ hθ).obj (X i)))) =
      Arrow.mk (homMk k θ (T i)) := fun i => by
    set hw := isEmbeddingIsotopy_planeFrame (hu i) fun t _ => hne _ (huH i t)
    have e₀ : (pointCoupon k θ hθ).obj (X i) = obj k θ (P i) :=
      congrArg (obj k θ) (point_toSurface_inclusion (U := ⊤) _ trivial _ (X i) true)
    have e₁ : Arrow.mk ((frameMotion k θ hH hne (hx i) (hy i)).hom.app (obj k θ (P i))) =
        Arrow.mk (homMk k θ ((SurfaceDiagram.verticals (P i)).mapLevel hw isLevelChange_time)) :=
      (arrow_mk_frameMotion_hom_app k θ hH hne (hx i) (hy i) (P i)).trans
        (arrow_mk_mapLevel_planeFrame_eq k θ _ (contDiff_frameSegment _ _) (hu i)
          (fun t ht => hne _ (frameSegment_mem hH (hx i) (hy i) ht)) (fun t _ => hne _ (huH i t))
          (fun t ht σ hσ => hne _ (hH (frameSegment_mem hH (hx i) (hy i) ht) (huH i t)
            (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel _ _)))
          isLevelChange_time (by rw [frameSegment_zero, h0]) (by rw [frameSegment_one, h1]))
    rw [e₀]
    refine (congrArg (planeInduced k θ (χ i)).mapArrow.obj e₁).trans ?_
    refine (arrow_mk_eq_of_heq (induced_obj k θ (χ i).toFun (χ i).contMDiff (χ i).injective
      (χ i).det_pos _ _) (induced_obj k θ (χ i).toFun (χ i).contMDiff (χ i).injective
      (χ i).det_pos _ _) (induced_map_homMk k θ (χ i).toFun (χ i).contMDiff (χ i).injective
      (χ i).det_pos _ _)).trans ?_
    refine arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_
      ((χ i).figure_map_mapLevel (hu i) (fun t _ => hne _ (huH i t)) isLevelChange_time (P i)).symm
    all_goals exact SurfaceBoundary.ext_pts ((image_image _ _ _).trans (image_congr fun a _ =>
      Prod.ext (tangentMap_comp_at a.1 ((χ i).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_planeFrame _).mdifferentiableAt (by simp))).symm rfl))
  refine (congrArg (juxtaposeFamily k θ hle hχ).mapArrow.obj
    (arrow_mk_pi (g := fun i => homMk k θ (T i)) hslot)).trans ?_
  exact congrArg Arrow.mk (juxtaposeFamily_map_homMk k θ hle hχ T hD)

/-- **Independence of the charts.** If the segments in one family of planes and paths in another
give the same moving framed points, the isomorphisms are equal as arrows. -/
theorem arrow_mk_chartMotion_congr {χ' : Fin r → PlaneEmbedding N}
    (hχ' : PlaneEmbedding.PairwiseDisjoint χ') (hle' : ∀ i, (χ' i).range ≤ U)
    {H' : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hH' : Convex ℝ H') (hne' : ∀ z ∈ H', z.2 ≠ 0)
    {x' y' : Fin r → (ℝ × ℝ) × (ℝ × ℝ)} (hx' : ∀ i, x' i ∈ H') (hy' : ∀ i, y' i ∈ H')
    (X : Fin r → C)
    (h : ∀ i, ∃ u : ℝ → (ℝ × ℝ) × (ℝ × ℝ), ContDiff ℝ ∞ u ∧ (∀ t, u t ∈ H') ∧ u 0 = x' i ∧
      u 1 = y' i ∧ ∀ s, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ' i).toFun
          (⟨(u s).1, (u s).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ i).toFun
          (⟨(frameSegment (x i) (y i) (traced.time s)).1,
            (frameSegment (x i) (y i) (traced.time s)).2⟩ :
              TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    Arrow.mk ((chartMotion k θ hθ hχ hle hH hne hx hy).hom.app X) =
      Arrow.mk ((chartMotion k θ hθ hχ' hle' hH' hne' hx' hy').hom.app X) := by
  choose u hu huH hu0 hu1 huj using h
  obtain ⟨A, B, D, hD, hDf⟩ := exists_arrow_mk_chartMotion_app k θ hθ hχ hle hH hne hx hy X
    (u := fun i t => frameSegment (x i) (y i) (traced.time t))
    (fun i => (contDiff_frameSegment _ _).comp traced.contDiff_time)
    (fun i t => frameSegment_mem hH (hx i) (hy i) (traced.time_mem_Icc t))
    (fun i => by simp [traced.time_zero, frameSegment_zero])
    fun i => by simp [traced.time_one, frameSegment_one]
  obtain ⟨A', B', D', hD', hDf'⟩ := exists_arrow_mk_chartMotion_app k θ hθ hχ' hle' hH' hne'
    hx' hy' X hu huH hu0 hu1
  have hend : ∀ (p p' : Fin r → (ℝ × ℝ) × (ℝ × ℝ)) (hp : ∀ i, (p i).2 ≠ 0)
      (hp' : ∀ i, (p' i).2 ≠ 0),
      (∀ i, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ' i).toFun
          (⟨(p' i).1, (p' i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (χ i).toFun
          (⟨(p i).1, (p i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) →
      chartPoints k θ hθ hχ hle hp = chartPoints k θ hθ hχ' hle' hp' := fun p p' hp hp' hj => by
    have hr : ∀ i, ((χ i).frame (hp i)).range ≤ (χ i).range := fun i =>
      range_comp_subset_range (planeFrame (p i)) (χ i).toFun
    rw [chartPoints_eq k θ hθ hχ hle hp (hχ.mono hr) (fun i => (hr i).trans (hle i))
        fun i => (χ i).framed_frame (hp i),
      chartPoints_eq k θ hθ hχ' hle' hp' (hχ.mono hr) (fun i => (hr i).trans (hle i))
        fun i => ((χ i).framed_frame (hp i)).trans (hj i).symm]
  have hA : A = A' := (obj_bijective k θ).1 <| (congrArg (·.left) hD).symm.trans <|
    (congrArg (·.obj X) (hend x x' _ _ fun i => by
      have := huj i 0
      rwa [hu0 i, traced.time_zero, frameSegment_zero] at this)).trans (congrArg (·.left) hD')
  have hB : B = B' := (obj_bijective k θ).1 <| (congrArg (·.right) hD).symm.trans <|
    (congrArg (·.obj X) (hend y y' _ _ fun i => by
      have := huj i 1
      rwa [hu1 i, traced.time_one, frameSegment_one] at this)).trans (congrArg (·.right) hD')
  rw [hD, hD']
  refine arrow_mk_homMk_eq_of_figure_eq k θ hA hB ?_
  rw [hDf, hDf']
  exact iSup_congr fun i => (χ' i).figure_frame_congr (hu i) (fun t _ => hne' _ (huH i t)) (χ i)
    ((contDiff_frameSegment (x i) (y i)).comp traced.contDiff_time)
    (fun t _ => hne _ (frameSegment_mem hH (hx i) (hy i) (traced.time_mem_Icc t)))
    isLevelChange_time isLevelChange_time rfl fun s => huj i (traced.time s)

end SkeinCat

end RibbonGraphB

end
