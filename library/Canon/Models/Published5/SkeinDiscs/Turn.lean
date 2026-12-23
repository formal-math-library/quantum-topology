import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingIsotopy
import Canon.Lemmas.RibbonGraph.Surface.FunctorExt
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Published5.SkeinDiscs

/-!
# A full turn of a disc

A disc that turns once about the centre of the unit square traces a ribbon with one full twist.

## Main definitions

* `Published5.SkeinDiscs.Test.turn`: the turned discs.

## Main results

* `Published5.SkeinDiscs.Test.figure_mapLevel_verticals`: the strand traced by a moving disc.
* `Published5.SkeinDiscs.Test.figure_mapLevel_turn`: at the time of the full turn of the category of
  ribbon diagrams, the turning disc traces the twist of that category.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace Published5.SkeinDiscs.Test

/-- The turns about the centre of the unit square depend smoothly on the angle and the point. -/
theorem contMDiff_spin : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
    fun z : ℝ × (ℝ × ℝ) => (Block.spin 1 (2 * Real.pi * z.1)).app z.2 := by
  have h : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => 2 * Real.pi * z.1 := contDiff_const.mul contDiff_fst
  have h1 := Real.contDiff_cos (n := ∞).comp h
  have h2 := Real.contDiff_sin (n := ∞).comp h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  simp only [Block.app, Block.spin]
  fun_prop

/-- An affine map of the plane is smooth. -/
theorem contDiff_app (m : Block) : ContDiff ℝ ∞ m.app :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

/-- The differential of an affine map of the plane. -/
theorem fderiv_app (m : Block) (p w : ℝ × ℝ) : fderiv ℝ m.app p w = m.lin w := by
  have h : HasFDerivAt m.app ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) p :=
    ((hasFDerivAt_fst.smul_const m.2.1).const_add m.1).add (hasFDerivAt_snd.smul_const m.2.2)
  rw [h.fderiv]
  rfl

/-- A turn keeps the orientation. -/
theorem det_fderiv_spin (φ : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (Block.spin 1 φ).app p).det = 1 := by
  rw [det_plane, fderiv_app, fderiv_app]
  simp only [Block.lin_fst, Block.lin_snd, Block.spin]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- The turn by the angle zero is the identity. -/
theorem spin_zero : (Block.spin 1 0).app = id := by
  funext p
  ext <;> simp [Block.app_fst, Block.app_snd, Block.spin]

/-- So is the turn by the full angle. -/
theorem spin_two_pi : (Block.spin 1 (2 * Real.pi)).app = id := by
  funext p
  ext <;> simp [Block.app_fst, Block.app_snd, Block.spin]

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  (e : DiscFamily 1 U)

/-- The disc `e`, turned about the centre of the unit square: the time `1` is a full turn. -/
def turn (t : ℝ) : DiscFamily 1 U where
  map _ p := e.map 0 ((Block.spin 1 (2 * Real.pi * t)).app p)
  mem _ _ := e.mem 0 _
  contMDiff _ := (e.contMDiff 0).comp (contDiff_app _).contMDiff
  det_pos _ p := by
    have hd : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Block.spin 1 (2 * Real.pi * t)).app p :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det = 1 :=
      (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).trans (det_fderiv_spin _ _)
    exact (mul_pos (e.det_pos 0 _) (one_pos.trans_eq hd.symm)).trans_eq
      (det_mfderiv_comp (f := (Block.spin 1 (2 * Real.pi * t)).app) (g := e.map 0) (p := p)
        ((e.contMDiff 0).mdifferentiableAt (by simp))
        ((contDiff_app _).contMDiff.mdifferentiableAt (by simp))).symm
  injective i j p q h := ⟨Subsingleton.elim i j, Block.app_injective
    (by rw [Block.det_spin]; norm_num) (e.injective 0 0 _ _ h).2⟩

/-- The turned discs form an isotopy. -/
theorem isEmbeddingIsotopy_turn : IsEmbeddingIsotopy (fun t => (turn e t).map 0) ⊤ U where
  contMDiff := (e.contMDiff 0).comp contMDiff_spin
  mapsTo _ _ _ _ := e.mem 0 _
  injOn t _ p _ q _ h := ((turn e t).injective 0 0 p q h).2
  det_pos t _ p _ := (turn e t).det_pos 0 p

/-- At the times `0` and `1` the disc is in its place. -/
theorem map_turn_eq_map {t : ℝ} (ht : t = 0 ∨ t = 1) : (turn e t).map 0 = e.map 0 := by
  funext p
  rcases ht with rfl | rfl <;> simp [turn, spin_zero, spin_two_pi]

variable {C : Type u}

/-- The point at the centre of the unit square with the colour `V`. -/
def centre (V : C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
  (RibbonDiagramB.point (V, true)).toSurface.inclusion le_top

end

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {f : ℝ → ℝ × ℝ → M} (hf : IsEmbeddingIsotopy f ⊤ U) (V : C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The only point at the centre. -/
theorem centre_pts : (centre V).pts =
    {((⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), V, true)} :=
  image_singleton

/-- The strand traced by one moving disc is the image of the vertical ribbon over its centre. -/
theorem figure_mapLevel_verticals :
    ((SurfaceDiagram.verticals (centre V)).mapLevel hf isLevelChange_time).figure =
      strands (fun t (_ : Fin 1) => f t) fun _ => V := by
  have h1 : ∀ r, ((centre V).enum r).1 =
      ((⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), V, true) := fun r =>
    (centre_pts V).subset ((centre V).enum r).2
  have h2 : ∀ r (s : ℝ), spaceMapCLM (levelMap f SkeinCat.traced.time id) ((1 / 2, 1 / 2), s)
      ((((centre V).enum r).1.1.snd : ℝ × ℝ).1, (((centre V).enum r).1.1.snd : ℝ × ℝ).2, 0) =
        framing (fun t (_ : Fin 1) => f t) 0 s := fun r s =>
    (congrArg (fun w : ℝ × ℝ => spaceMapCLM (levelMap f SkeinCat.traced.time id)
      ((1 / 2, 1 / 2), s) (w.1, w.2, 0)) (congrArg (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C ×
        Bool => (a.1.snd : ℝ × ℝ)) (h1 r))).trans
      ((spaceMapCLM_levelMap_horizontal hf.contMDiff SkeinCat.traced.contDiff_time contDiff_id
        _ _ _).trans rfl)
  have h3 : outward true = 1 := rfl
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, SurfaceDiagram.mapLevel, SurfaceDiagram.mapAcross,
      SurfaceDiagram.verticals, h1, strands, mem_ofPred_eq, h3, mul_one]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨0, s, hs, a, ha, b, hb, c, ?_⟩
      rw [h2]
      rfl
    · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      refine ⟨(centre V).enum.symm ⟨_, (centre_pts V).superset rfl⟩, s, hs, a, ha, b, hb, c, ?_⟩
      rw [h2]
      rfl
  · exact range_eq_empty_iff.2 ⟨fun c => c.elim0⟩

/-- The time of a full turn runs from `0` to `1`. -/
theorem isLevelChange_smoothStep : IsLevelChange (smoothStep (4 / 9) (5 / 9)) id 0 1 where
  contDiff_time := contDiff_smoothStep _ _
  contDiff_height := contDiff_id
  time_mem s := ⟨smoothStep_nonneg _ _ s, smoothStep_le_one _ _ s⟩
  deriv_height_pos h := by simp
  height_zero := rfl
  height_one := rfl
  time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 4 / 9 by norm_num)).mono
    fun h hh => smoothStep_of_le (by norm_num) hh.le
  time_top := (eventually_gt_nhds (show (5 / 9 : ℝ) < 1 by norm_num)).mono
    fun h hh => smoothStep_of_ge (by norm_num) hh.le

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The turns of constant size form a smooth path. -/
theorem contDiff_spin_smoothStep :
    ContDiff ℝ ∞ fun s => Block.spin 1 (2 * Real.pi * smoothStep (4 / 9) (5 / 9) s) := by
  have h := contDiff_smoothStep (4 / 9) (5 / 9)
  have h1 := Real.contDiff_cos (n := ∞).comp (contDiff_const (c := 2 * Real.pi).mul h)
  have h2 := Real.contDiff_sin (n := ∞).comp (contDiff_const (c := 2 * Real.pi).mul h)
  unfold Block.spin
  fun_prop

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- For one point at the centre, the change of size in a full turn does not matter. -/
theorem tubeFigure_fullTurn : (RibbonDiagramB.point (V, true)).tubeFigure Block.fullTurn =
    (RibbonDiagramB.point (V, true)).tubeFigure
      fun s => Block.spin 1 (2 * Real.pi * smoothStep (4 / 9) (5 / 9) s) := by
  have hc : ∀ c φ : ℝ, (Block.spin c φ).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := fun c φ => by
    ext <;> simp only [Block.app_fst, Block.app_snd, Block.spin] <;> ring
  have hl : ∀ t, ∃ c > (0 : ℝ), (Block.fullTurn t).lin (1, 0) =
      c • (Block.spin 1 (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)).lin (1, 0) := fun t => by
    refine ⟨1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, ?_, ?_⟩
    · linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
    · ext <;> simp [Block.lin_fst, Block.lin_snd, Block.spin, Block.fullTurn]
  have ht : ∀ s, Block.tube Block.fullTurn (1 / 2, 1 / 2, s) = Block.tube
      (fun s => Block.spin 1 (2 * Real.pi * smoothStep (4 / 9) (5 / 9) s)) (1 / 2, 1 / 2, s) :=
    fun s => by simp only [Block.tube, Block.fullTurn, hc]
  refine Prod.ext ?_ ((Boundary.tubeFigure_snd _ _).trans (Boundary.tubeFigure_snd _ _).symm)
  ext z
  rw [Boundary.mem_tubeFigure_single rfl Block.contDiff_fullTurn,
    Boundary.mem_tubeFigure_single rfl contDiff_spin_smoothStep]
  simp only [ht]
  refine exists_congr fun t => and_congr_right fun _ => exists_congr fun x => and_congr_right
    fun _ => ?_
  obtain ⟨c, hc, h⟩ := hl t
  rw [h]
  constructor
  · rintro ⟨y, hy, w, rfl⟩
    exact ⟨y * c, mul_pos hy hc, w, by simp [mul_assoc]⟩
  · rintro ⟨y, hy, w, rfl⟩
    exact ⟨y / c, div_pos hy hc, w, by simp [← mul_assoc, hc.ne']⟩

variable (e : DiscFamily 1 U)

/-- At this time the turning disc traces the twist. -/
theorem figure_mapLevel_turn :
    ((SurfaceDiagram.verticals (centre V)).mapLevel (isEmbeddingIsotopy_turn e)
      isLevelChange_smoothStep).figure =
    (RibbonDiagramB.figure (RibbonDiagramB.twist
      (FreeMonoidalCategory.of (V, true)))).toSurface.image (e.map 0) := by
  have he : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map 0) p := fun p =>
    (e.contMDiff 0).mdifferentiableAt (by simp)
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals]
  show _ = (((RibbonDiagramB.point (V, true)).tubeFigure Block.fullTurn).toSurface).image (e.map 0)
  rw [tubeFigure_fullTurn, Boundary.toSurface_tubeFigure contDiff_spin_smoothStep]
  refine Eq.trans ?_ (SurfaceFigure.map_eq_across_prod _ he).symm
  rw [← SurfaceFigure.across_eq_mapSpace, SurfaceFigure.across_comp]
  · rfl
  · exact fun z _ => ((he _).comp _ mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  · exact fun z _ => (contMDiff_levelMap (f := fun t => (Block.spin 1 (2 * Real.pi * t)).app)
      contMDiff_spin (contDiff_smoothStep (4 / 9) (5 / 9)) contDiff_id).mdifferentiableAt (by simp)

end

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] in
/-- The disc carries the centre to its point. -/
theorem map_centre (e : DiscFamily 1 U) (X : Fin 1 → C) {g : ℝ × ℝ → M} (hg : g = e.map 0)
    (h₁ : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), g p ∈ U) (h₂ : InjOn g (⊤ : Opens (ℝ × ℝ)))
    (h₃ : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)),
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p)) :
    (centre (X 0)).map g U h₁ h₂ h₃ = e.points X := by
  refine SurfaceBoundary.ext_pts ?_
  show (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool =>
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g a.1, a.2)) '' (centre (X 0)).pts = range _
  rw [centre_pts, image_singleton, range_unique, hg]
  rfl

end

end Published5.SkeinDiscs.Test
