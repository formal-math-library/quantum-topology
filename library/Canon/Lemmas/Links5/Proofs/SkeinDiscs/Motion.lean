/-
The action of smoothly moving families of discs on points and coupons.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigMotion
import Canon.Lemmas.Links5.Proofs.SkeinDiscs.Planes
import Canon.Lemmas.Links5.Proofs.SkeinDiscs.Strips

/-!
# The action of moving discs

The value of skein categories on embedded planes is glued from the motions inside the planes of one
family at a time.  Along a smooth path of families of discs these motions compose to one tangle,
that of the centres of the discs.

## Main definitions

* `Links5.SkeinDiscs.discTangle`: the tangle of the centres of moving discs.

## Main results

* `Links5.SkeinDiscs.arrow_mk_pointsValue_map_app`: a smooth path acts by this tangle.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge RibbonGraphB
open Published5.SkeinDiscs (DiscFamily)
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SkeinDiscs

universe w v u vM uS

section Frames

variable {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The frames of smoothly moving planes, read in a fixed one, move smoothly. -/
theorem contDiff_readFrame {χ : Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M}
    {f : ℝ → (Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M)} {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => planeMap (f z.1) z.2)
    (hx : ∀ l, embeddedPlane (f l) (planeCoord x.1) ∈ range (embeddedPlane χ)) :
    ContDiff ℝ ∞ fun l => readFrame χ (f l) x := by
  have h : ∀ l, ContDiffAt ℝ ∞ (uncurry fun l q => planeTransition χ (f l) q) (l, x.1) := by
    intro l
    have h1 : ContMDiffAt (orientedSurface.{uS} M).corners 𝓘(ℝ, ℂ) ∞ (embeddedPlaneChart χ)
        (embeddedPlane (f l) (planeCoord x.1)) :=
      (contMDiffOn_embeddedPlaneChart χ).contMDiffAt
        ((isOpenEmbedding_embeddedPlane χ).isOpen_range.mem_nhds (hx l))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (orientedSurface.{uS} M).corners ∞
        fun z : ℝ × (ℝ × ℝ) => embeddedPlane (f z.1) (planeCoord z.2) :=
      contMDiff_orientedPoint.comp
        (hf.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
    exact contDiff_planeCoord_symm.contDiffAt.comp (l, x.1) (contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := embeddedPlaneChart χ) (l, x.1) h1 (h2 (l, x.1))))
  refine contDiff_iff_contDiffAt.2 fun l => ?_
  have h3 := (h l).comp (f := fun l => (l, x.1)) l (contDiffAt_id.prodMk contDiffAt_const)
  have h4 : ContDiffAt ℝ ∞ (fun l => fderiv ℝ (planeTransition χ (f l)) x.1) l :=
    ContDiffAt.fderiv (f := fun l q => planeTransition χ (f l) q) (h l) contDiffAt_const (by simp)
  refine (h3.prodMk (h4.clm_apply contDiffAt_const)).congr_of_eventuallyEq
    (Eventually.of_forall fun l => readFrame_eq (hx l))

end Frames

section Motion

variable {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {r : ℕ} {U : Opens M} {S : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ y, surfacePoint (Surface.Hom.toContinuousMap ι y) ∈ U)
  {σ : ℝ → Fin r → ℝ × ℝ → M}
  (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2)
  (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e : DiscFamily r U, e.map = σ t)
  {g g' : TamePlanes S r} {γ : Path g g'}
  (hγ : ∀ (τ : unitInterval) i, planeMap ((γ τ).planes.1 i ≫ ι) = σ τ i) (X : Fin r → C)

/-- The tangle that the centres of the moving discs trace along a time. -/
def discTangle {c : ℝ → ℝ} {p q : ℝ} (hc : IsLevelChange c id p q) :=
  (SurfaceDiagram.verticals (stripPoints X)).mapLevel (isEmbeddingIsotopy_stripMap hσ h) hc

include hγ in
/-- The points at a family of the path. -/
theorem pointsAt_obj_eq (τ : unitInterval) :
    (pointsAt k θ hθ (planesWithin_postcomp hι (γ τ))).obj X =
      SkeinCat.obj k θ ((isEmbeddingIsotopy_stripMap hσ h).image τ.2 (stripPoints X)) := by
  refine (SkeinCat.obj_boundary k θ _).symm.trans
    (congrArg (SkeinCat.obj k θ) (SurfaceBoundary.ext_pts ?_))
  obtain ⟨e, he⟩ := h τ τ.2
  rw [pts_pointsAt_obj, image_stripPoints hσ h τ.2 e he]
  refine congrArg Set.range (funext fun i => ?_)
  rw [he, ← hγ τ i]
  rfl

include hγ in
/-- Inside the planes of one family the segments trace the tangle. -/
theorem arrow_mk_nearbyMotion_app (a : TamePlanes S r) {p q : unitInterval} (hpq : p ≤ q)
    (hmem : ∀ τ ∈ Icc p q, (γ τ).postcomp ι ∈ nearbyFamilies (a.postcomp ι))
    {c : ℝ → ℝ} (hc : IsLevelChange c id p q) :
    Arrow.mk ((nearbyMotion k θ hθ (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p))
        (planesWithin_postcomp hι (γ q)) (hmem p ⟨le_rfl, hpq⟩)
        (hmem q ⟨hpq, le_rfl⟩)).hom.app X) =
      Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)) := by
  have hb := isLevelChange_timeBetween p.2 q.2
  have hd : IsLevelChange (fun l => timeBetween p q (SkeinCat.traced.time l)) id p q :=
    { contDiff_time := hb.contDiff_time.comp SkeinCat.traced.contDiff_time
      contDiff_height := contDiff_id
      time_mem := fun l => hb.time_mem _
      deriv_height_pos := fun l => by simp
      height_zero := rfl
      height_one := rfl
      time_bottom := isLevelChange_time.time_bottom.mono fun l e => by
        rw [e, hb.time_bottom.self_of_nhds]
      time_top := isLevelChange_time.time_top.mono fun l e => by
        rw [e, hb.time_top.self_of_nhds] }
  let τ : ℝ → unitInterval := fun l => ⟨timeBetween p q l, hb.time_mem l⟩
  have hτ : ∀ l, τ l ∈ Icc p q := fun l => timeBetween_mem hpq l
  have hu : ∀ i, ContDiff ℝ ∞ fun l => frameIn (a.postcomp ι) ((γ (τ l)).postcomp ι) i := fun i =>
    contDiff_readFrame (f := fun l => (γ (τ l)).planes.1 i ≫ ι) (by
      simp only [hγ]
      exact (hσ i).comp ((hb.contDiff_time.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      fun l => (hmem _ (hτ l) i).1
  obtain ⟨P', Q', D, e, hD⟩ := exists_arrow_mk_nearbyMotion_app k θ hθ
    (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p))
    (planesWithin_postcomp hι (γ q)) (hmem p ⟨le_rfl, hpq⟩) (hmem q ⟨hpq, le_rfl⟩) X hu
    (fun i l => (hmem _ (hτ l) i).2)
    (fun i => by rw [show τ 0 = p from Subtype.ext hb.time_bottom.self_of_nhds])
    (fun i => by rw [show τ 1 = q from Subtype.ext hb.time_top.self_of_nhds])
  have hcd : SkeinCat.homMk k θ (discTangle hσ h X hc) =
      SkeinCat.homMk k θ (discTangle hσ h X hd) :=
    SkeinCat.homMk_mapLevel_eq k θ _ _ hc hd (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  rw [hcd]
  refine e.trans (SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_)
  · exact congrArg (SkeinCat.boundary k θ) ((congrArg (·.left) e).symm.trans
      (pointsAt_obj_eq k θ hθ hι hσ h hγ X p))
  · exact congrArg (SkeinCat.boundary k θ) ((congrArg (·.right) e).symm.trans
      (pointsAt_obj_eq k θ hθ hι hσ h hγ X q))
  rw [hD, discTangle, SurfaceDiagram.figure_mapLevel_verticals_iSup]
  have key : ∀ i, ((SurfaceDiagram.verticals ((stripPoints X).restrictPoint
      ⟨_, mem_range_self i⟩)).mapLevel (isEmbeddingIsotopy_stripMap hσ h) hd).figure =
      ((SurfaceDiagram.verticals (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ)) centreFramed trivial
        (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X i) true)).mapLevel
          ((planeFamily (a.postcomp ι) i).isEmbeddingIsotopy_frame (hu i) fun l _ =>
            ne_zero_of_mem_rightFrames _ (hmem _ (hτ l) i).2) isLevelChange_time).figure := by
    intro i
    have e : ∀ l, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stripMap σ (timeBetween p q l))
        (⟨stripCentre i, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (strips r)) =
        ((planeFamily (a.postcomp ι) i).frame
          (ne_zero_of_mem_rightFrames _ (hmem _ (hτ l) i).2)).framed := fun l => by
      rw [tangentMap_stripMap hσ, PlaneEmbedding.framed_frame]
      refine Eq.trans ?_ (tangentMap_readFrame (hmem _ (hτ l) i).1).symm
      exact congrArg (fun f => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f centreFramed) (hγ (τ l) i).symm
    exact SurfaceDiagram.figure_mapLevel_verticals_congr _ _ _ _ rfl rfl
      (fun l => (congrArg (fun z => z.proj) (e _) :))
      fun l => (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) M => (z.snd : ℝ × ℝ)) (e _) :)
  refine le_antisymm (iSup_le ?_) (iSup_le fun i => ?_)
  · rintro ⟨_, i, rfl⟩
    exact le_iSup_of_le i (key i).le
  · exact le_iSup_of_le ⟨_, mem_range_self i⟩ (key i).ge

omit [ParacompactSpace M] in
/-- The tangle of a time that stands still is the identity. -/
theorem homMk_discTangle_self {c : ℝ → ℝ} {p : ℝ} (hc : IsLevelChange c id p p) :
    SkeinCat.homMk k θ (discTangle hσ h X hc) = 𝟙 _ := by
  have hf := isEmbeddingIsotopy_stripMap hσ h
  have h0 := isLevelChange_const hc.bottom_mem
  refine (SkeinCat.homMk_mapLevel_eq k θ _ hf hc h0 (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)).trans (SkeinCat.homMk_eq_id k θ ?_)
  rw [SurfaceDiagram.IsVertical, SurfaceDiagram.figure_mapLevel,
    SurfaceDiagram.isVertical_verticals, ← SurfaceFigure.map_eq_across _ fun y =>
      (hf.contMDiff_apply p).mdifferentiableAt (by simp)]
  exact (SurfaceBoundary.cylinder_map _ _ _ _ _ _).symm

omit [ParacompactSpace M] in
/-- Tangles compose along times. -/
theorem homMk_discTangle_comp {a b c : ℝ → ℝ} {p q s : ℝ} (ha : IsLevelChange a id p q)
    (hb : IsLevelChange b id q s) (hc : IsLevelChange c id p s) :
    SkeinCat.homMk k θ (discTangle hσ h X ha) ≫ SkeinCat.homMk k θ (discTangle hσ h X hb) =
      SkeinCat.homMk k θ (discTangle hσ h X hc) := by
  have hf := isEmbeddingIsotopy_stripMap hσ h
  have h₁ := isLevelChange_timeBetween ha.bottom_mem ha.top_mem
  have h₂ := isLevelChange_timeBetween hb.bottom_mem hb.top_mem
  have h₃ := isLevelChange_timeTwice ha.bottom_mem ha.top_mem hb.top_mem
  have e : ∀ {a b : ℝ → ℝ} {p q : ℝ} (ha : IsLevelChange a id p q) (hb : IsLevelChange b id p q),
      SkeinCat.homMk k θ (discTangle hσ h X ha) = SkeinCat.homMk k θ (discTangle hσ h X hb) :=
    fun ha hb => SkeinCat.homMk_mapLevel_eq k θ _ hf ha hb (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl)
  rw [e ha h₁, e hb h₂, e hc h₃]
  refine SkeinCat.homMk_comp_homMk k θ (SurfaceDiagram.isStack_mapLevel_verticals _ hf h₁ h₂ h₃
    (fun t ht => ?_) fun t ht => ?_)
  · filter_upwards [eventually_le_nhds (show t < 4 / 3 by linarith [ht.2])] with l hl
    rw [timeTwice_half p q s hl]
  · filter_upwards [eventually_ge_nhds (show -1 / 3 < t by linarith [ht.1])] with l hl
    rw [timeTwice_half_add p q s hl]

include hγ in
/-- At the start the potential is the tangle of standing points. -/
theorem arrow_mk_potential_zero_app {c : ℝ → ℝ} (hc : IsLevelChange c id 0 0) :
    Arrow.mk (((pointsLocal k θ hθ (C := C) (r := r) hι).potential γ 0).app X) =
      Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)) := by
  rw [homMk_discTangle_self]
  refine (arrow_mk_potential_zero (pointsLocal k θ hθ (C := C) (r := r) hι) γ X).trans ?_
  refine congrArg (fun P => Arrow.mk (𝟙 P)) ?_
  have h2 := pointsAt_obj_eq k θ hθ hι hσ h hγ X 0
  exact (congrArg (fun f => (pointsAt k θ hθ (planesWithin_postcomp hι f)).obj X)
    γ.source.symm).trans h2

include hγ in
/-- Inside one member of the cover the potential goes on by the tangle. -/
theorem arrow_mk_potential_succ_app (a : TamePlanes S r) {p q : unitInterval} (hpq : p ≤ q)
    (hmem : ∀ τ ∈ Icc p q, γ τ ∈ (pointsLocal k θ hθ (C := C) (r := r) hι).sets a)
    (ih : ∀ (c : ℝ → ℝ) (hc : IsLevelChange c id 0 p),
      Arrow.mk (((pointsLocal k θ hθ (C := C) (r := r) hι).potential γ p).app X) =
        Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)))
    {c : ℝ → ℝ} (hc : IsLevelChange c id 0 q) :
    Arrow.mk (((pointsLocal k θ hθ (C := C) (r := r) hι).potential γ q).app X) =
      Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)) := by
  have h₁ := isLevelChange_timeBetween (left_mem_Icc.2 zero_le_one) p.2
  have h₂ := isLevelChange_timeBetween p.2 q.2
  rw [((pointsLocal k θ hθ (C := C) (r := r) hι).isPotential_potential γ).2 a p q hpq hmem,
    NatTrans.comp_app, ← homMk_discTangle_comp k θ hσ h X h₁ h₂ hc]
  refine arrow_mk_comp_congr (ih _ h₁) ?_
  refine Eq.trans (congrArg (fun f => Arrow.mk (NatTrans.app f X)) (nearbyMap_of_mem k θ hθ
    (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p)) (planesWithin_postcomp hι (γ q))
      (hmem _ ⟨le_rfl, hpq⟩) (hmem _ ⟨hpq, le_rfl⟩))) ?_
  exact arrow_mk_nearbyMotion_app k θ hθ hι hσ h hγ X a hpq hmem h₂

include hγ in
/-- **The action of a smooth path** of families of discs: the tangle of their centres. -/
theorem arrow_mk_pointsValue_map_app {c : ℝ → ℝ} (hc : IsLevelChange c id 0 1) :
    Arrow.mk (((pointsValue k θ hθ hι r).map (X := ⟨g⟩) (Y := ⟨g'⟩)
        (Path.Homotopic.Quotient.mk γ)).app X) =
      Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)) := by
  obtain ⟨p, h0, hm, ⟨n, h1⟩, hU⟩ :=
    (pointsLocal k θ hθ (C := C) (r := r) hι).exists_subdivision γ
  have key : ∀ n, ∀ (c : ℝ → ℝ) (hc : IsLevelChange c id 0 (p n)),
      Arrow.mk (((pointsLocal k θ hθ (C := C) (r := r) hι).potential γ (p n)).app X) =
        Arrow.mk (SkeinCat.homMk k θ (discTangle hσ h X hc)) := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact fun c hc => arrow_mk_potential_zero_app k θ hθ hι hσ h hγ X hc
    | succ n ih =>
      intro c hc
      obtain ⟨a, ha⟩ := hU n
      exact arrow_mk_potential_succ_app k θ hθ hι hσ h hγ X a (hm n.le_succ) ha ih hc
  have h2 := key n
  rw [h1 n le_rfl] at h2
  refine arrow_mk_map_app_eq (pointsValue k θ hθ (C := C) hι r)
    (pointsLocal k θ hθ (C := C) (r := r) hι) γ X rfl ?_
  exact h2 c hc

end Motion

end Links5.SkeinDiscs
