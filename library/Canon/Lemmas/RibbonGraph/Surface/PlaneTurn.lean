/-
The full turn of a round surface in the plane draws the twist in its skein category.
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.PathHom
import Canon.Lemmas.RibbonGraph.Surface.CarriedPicture
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.LevelMotion
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps
import Canon.Lemmas.RibbonGraph.TailIndep.TurnVec

/-!
# The full turn of a round surface

A disc about the origin of the plane, or the plane itself, is turned in itself once round the
origin. The ribbons that the turn traces on some framed points wind about each other and about
themselves. When the points are those of a row of signed colours, placed in a square about the
origin, these ribbons are the drawing of the twist of the row, carried by an embedded cube. So in
the skein category the full turn acts on them by the twist.

## Main definitions

* `RibbonGraphB.planeTurn`: the turn of the plane.
* `RibbonGraphB.spreadCube`: a cube which is wider at some heights than at others.

## Main statements

* `RibbonGraphB.SkeinCat.homMk_planeTurn_eq_smul_id`: the full turn is the twist.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The plane turned about the origin, at the time `t` by the angle `2 * π * t`. -/
def planeTurn (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  turnVec (2 * Real.pi * t) q

/-- At the time `0` nothing is turned. -/
theorem planeTurn_zero : planeTurn 0 = id := by
  funext q
  simp [planeTurn]

/-- At the time `1` the turn is full. -/
theorem planeTurn_one : planeTurn 1 = id := by
  funext q
  simpa [planeTurn] using turnVec_int_mul_two_pi 1 q

/-- The turn of the plane is linear, and it keeps areas. -/
theorem exists_hasFDerivAt_planeTurn (t : ℝ) (q : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (planeTurn t) L q ∧ L.det = 1 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, ⇑L = planeTurn t :=
    ⟨(Real.cos (2 * Real.pi * t) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        Real.sin (2 * Real.pi * t) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Real.sin (2 * Real.pi * t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.cos (2 * Real.pi * t) • ContinuousLinearMap.snd ℝ ℝ ℝ), rfl⟩
  refine ⟨L, hL ▸ L.hasFDerivAt, ?_⟩
  rw [det_plane, hL]
  simp only [planeTurn, turnVec]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t)

/-- A surface in the plane that the turn keeps is turned in itself through embeddings that keep the
orientation. -/
theorem isEmbeddingIsotopy_planeTurn {U : Opens (ℝ × ℝ)} (hU : ∀ t, ∀ p ∈ U, planeTurn t p ∈ U) :
    IsEmbeddingIsotopy planeTurn U U where
  contMDiff := contMDiff_plane_family_iff.2 (by
    unfold planeTurn turnVec
    fun_prop)
  mapsTo t _ := hU t
  injOn t _ := by
    intro p _ q _ h
    have h1 := congrArg (turnVec (-(2 * Real.pi * t))) h
    have key : ∀ p, turnVec (-(2 * Real.pi * t)) (planeTurn t p) = p := fun p => by
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      unfold planeTurn turnVec
      ext <;> simp only [Real.cos_neg, Real.sin_neg]
      · linear_combination p.1 * h
      · linear_combination p.2 * h
    rwa [key, key] at h1
  det_pos t _ p _ := by
    obtain ⟨L, hL, h1⟩ := exists_hasFDerivAt_planeTurn t p
    exact one_pos.trans_eq (h1.symm.trans
      (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv.trans hL.fderiv)).symm)


/-- The cube over a square about the origin which is spread out at the height `h` by the factor
`g h`. -/
def spreadCube (g : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((g x.2.2 * (x.1 - 1 / 2), g x.2.2 * (x.2.1 - 1 / 2)), x.2.2)

/-- For a smooth factor the map is smooth. -/
theorem contDiff_spreadCube {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (spreadCube g) := by
  unfold spreadCube
  fun_prop

/-- The differential of the map. -/
theorem spaceDeriv_spreadCube {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x w : ℝ × ℝ × ℝ) :
    spaceDeriv (spreadCube g) x w =
      (g x.2.2 * w.1 + deriv g x.2.2 * w.2.2 * (x.1 - 1 / 2),
        g x.2.2 * w.2.1 + deriv g x.2.2 * w.2.2 * (x.2.1 - 1 / 2), w.2.2) := by
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_snd.comp x hasFDerivAt_snd
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have hL := (hg.differentiable (by simp) x.2.2).hasDerivAt.comp_hasFDerivAt x h3
  have h := (hL.mul (hasFDerivAt_fst.sub_const (1 / 2))).prodMk
    ((hL.mul (h2.sub_const (1 / 2))).prodMk h3)
  refine (spaceDeriv_plane h.differentiableAt w).trans
    ((congrArg (fun L => L w) h.fderiv).trans ?_)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp
    ring
  · simp
    ring

/-- It is an embedded cube of every surface in the plane that contains the squares. -/
theorem isSurfaceCube_spreadCube {U : Opens (ℝ × ℝ)} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (hpos : ∀ h, 0 < g h) (hr : ∀ h, g h ≤ 2 * r)
    (hU : ∀ p : ℝ × ℝ, |p.1| ≤ r → |p.2| ≤ r → p ∈ U) : IsSurfaceCube U (spreadCube g) := by
  have hle : ∀ h x, x ∈ Icc (0 : ℝ) 1 → |g h * (x - 1 / 2)| ≤ r := fun h x hx => by
    rw [abs_mul, abs_of_pos (hpos h)]
    have h1 : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    nlinarith [hpos h, hr h, abs_nonneg (x - 1 / 2)]
  refine ⟨contMDiff_iff_contDiff.2 (contDiff_spreadCube hg).fst, contDiff_snd.snd, ?_,
    fun x hx => ⟨hU _ (hle _ _ ⟨hx.1.1, hx.2.1⟩) (hle _ _ ⟨hx.1.2.1, hx.2.2.1⟩),
      ⟨hx.1.2.2, hx.2.2.2⟩, ?_⟩⟩
  · rintro x - y - h
    have h3 : x.2.2 = y.2.2 := (congrArg Prod.snd h :)
    have h1 : g x.2.2 * (x.1 - 1 / 2) = g y.2.2 * (y.1 - 1 / 2) := (congrArg (fun q => q.1.1) h :)
    have h2 : g x.2.2 * (x.2.1 - 1 / 2) = g y.2.2 * (y.2.1 - 1 / 2) :=
      (congrArg (fun q => q.1.2) h :)
    rw [← h3] at h1 h2
    refine Prod.ext ?_ (Prod.ext ?_ h3)
    · linarith [mul_left_cancel₀ (hpos _).ne' h1]
    · linarith [mul_left_cancel₀ (hpos _).ne' h2]
  · rw [spaceDeriv_spreadCube hg, spaceDeriv_spreadCube hg, spaceDeriv_spreadCube hg]
    simpa [det3] using (hpos x.2.2).ne'

/-- The square at the height `t` of the drawing of a full turn, spread out again to its first size,
is the turned square. -/
theorem spreadCube_tube_spin {κ : ℝ → ℝ} (hκ : ∀ t, κ t ≠ 0) (s : ℝ) (φ : ℝ → ℝ) :
    spreadCube (fun t => s / κ t) ∘ Block.tube (fun t => Block.spin (κ t) (φ t)) =
      fun x => (turnVec (φ x.2.2) (spreadCube (fun _ => s) x).1, x.2.2) := by
  funext x
  have h := hκ x.2.2
  simp only [Function.comp_apply, spreadCube, Block.tube, Block.spin, Block.app_fst, Block.app_snd,
    turnVec]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp only
    field_simp
    ring
  · simp only
    field_simp
    ring

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over a boundary, as the image of the vertical ribbons over the points of a
row of signed colours. -/
theorem cylinder_eq_push_spreadCube {U : Opens (ℝ × ℝ)} {A : Boundary C} {s : ℝ} (hs : 0 < s)
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.pts = (fun a => ((⟨(s * (a.1.1 - 1 / 2), s * (a.1.2 - 1 / 2)), a.2.1⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) '' A.pts) :
    X.cylinder = A.cylinder.push (spreadCube fun _ => s) := by
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  simp only [SurfaceBoundary.cylinder, Figure.push, Boundary.cylinder, mem_image, mem_ofPred_eq,
    spaceDeriv_spreadCube contDiff_const, deriv_const]
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rw [hX] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    refine ⟨_, ⟨a, ha, t, ht, x, hx, y / s, by positivity, w, rfl⟩, ?_⟩
    simp [spreadCube, ← mul_assoc, mul_div_cancel₀ y hs.ne']
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨_, hX.symm ▸ mem_image_of_mem _ ha, t, ht, x, hx, s * y, by positivity, w, ?_⟩
    simp [spreadCube, mul_assoc]

/-- The size of the square in the drawing of a full turn. -/
def turnScale (t : ℝ) : ℝ :=
  1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2

/-- The size lies between `1 / 2` and `1`. -/
theorem turnScale_mem_Icc (t : ℝ) : turnScale t ∈ Icc (1 / 2 : ℝ) 1 := by
  have h : smoothStep (7 / 9) (8 / 9) t ≤ smoothStep (1 / 9) (2 / 9) t := by
    rcases le_total t (7 / 9) with h | h
    · rw [smoothStep_of_le (by norm_num) h]
      exact smoothStep_nonneg _ _ _
    · rw [smoothStep_of_ge (by norm_num) (by linarith : 2 / 9 ≤ t)]
      exact smoothStep_le_one _ _ _
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) t
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) t
  constructor <;> unfold turnScale <;> linarith

/-- The size depends smoothly on the height. -/
theorem contDiff_turnScale : ContDiff ℝ ∞ turnScale :=
  contDiff_const.sub (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const 2)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Ribbons over a row which come closer to each other and go back deform into vertical ribbons. -/
theorem exists_isDeformableTo_cylinder (A : FreeMonoidalCategory (C × Bool)) :
    ∃ E E' : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A), E.IsDeformableTo E' ∧
      E'.figure = (RibbonDiagramB.boundary A).cylinder ∧ E.figure =
        (RibbonDiagramB.boundary A).tubeFigure fun t => Block.spin (turnScale t) 0 := by
  have hrect : ∀ t, Block.IsRect (Block.spin (turnScale t) 0) := fun t => by
    obtain ⟨h1, h2⟩ := turnScale_mem_Icc t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Block.spin] <;> linarith
  have h0 : ∀ t, (t ≤ 1 / 9 ∨ 8 / 9 ≤ t) → Block.spin (turnScale t) 0 = Block.one := by
    intro t ht
    have h : turnScale t = 1 := by
      unfold turnScale
      rcases ht with ht | ht
      · rw [smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by linarith)]
        norm_num
      · rw [smoothStep_of_ge (by norm_num) ht, smoothStep_of_ge (by norm_num) (by linarith)]
        norm_num
    rw [h]
    simp [Block.spin, Block.one]
  have hP : Block.IsPath fun t (_ : Fin 1) => Block.spin (turnScale t) 0 := by
    refine ⟨contDiff_pi.2 fun _ => ?_, fun t => Block.isConfig_of_isRect (fun _ => hrect t)
      fun i j h => absurd (Subsingleton.elim i j) h, 1 / 9, by norm_num, fun t ht => ?_,
      fun t ht => ?_⟩
    · unfold Block.spin
      have := contDiff_turnScale
      fun_prop
    · simp only [h0 t (.inl ht), h0 0 (.inl (by norm_num))]
    · simp only [h0 t (.inr (by linarith)), h0 1 (.inr (by norm_num))]
  have hpts : ∀ t, (t ≤ 1 / 9 ∨ 8 / 9 ≤ t) → (RibbonDiagramB.boundary A).pts =
      ⋃ _ : Fin 1, Boundary.movePt (Block.spin (turnScale t) 0) ''
        (RibbonDiagramB.boundary A).pts := fun t ht => by
      rw [iUnion_const, h0 t ht, image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => RibbonDiagramB.boundary A) hP _ _
    (hpts 0 (.inl (by norm_num))) (hpts 1 (.inr (by norm_num)))
  have hone : Block.IsConfig fun _ : Fin 1 => Block.one := by
    simpa only [h0 0 (.inl (by norm_num))] using hP.isConfig 0
  have hpts' := hpts 0 (.inl (by norm_num))
  simp only [h0 0 (.inl (by norm_num))] at hpts'
  obtain ⟨E', hE'⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => RibbonDiagramB.boundary A)
    (Block.isPath_const hone) _ _ hpts' hpts'
  have hhom : Block.Homotopic (fun t (_ : Fin 1) => Block.spin (turnScale t) 0)
      fun _ _ => Block.one := by
    refine Block.homotopic_of_isFrontBack (f := fun _ => true) (r := fun _ _ => False)
      (fun i j h => absurd (Subsingleton.elim i j) h) hP (Block.isPath_const hone)
      (fun t => ⟨fun _ => hrect t, by simp, by simp⟩)
      (fun t => ⟨fun _ => h0 0 (.inl (by norm_num)) ▸ hrect 0, by simp, by simp⟩) ?_ ?_
    · simp only [h0 0 (.inl (by norm_num))]
    · simp only [h0 1 (.inr (by norm_num))]
  refine ⟨E, E', (isomorphic_tubes (fun _ => Relation.EqvGen.refl _) hP hhom
      (hpts 0 (.inl (by norm_num))) (hpts 1 (.inr (by norm_num)))
      (hE.trans (Boundary.iSup_tubeFigure_eq _ _))
      (hE'.trans (Boundary.iSup_tubeFigure_eq _ _))).isDeformableTo
      (RibbonDiagramB.isCentred_boundary A) (RibbonDiagramB.isCentred_boundary A),
    Diagram.isVertical_of_tubes_const
      (fun _ => (RibbonDiagramB.boundary A).isVertical_cylinderDiagram) _ hpts'
      (hE'.trans (Boundary.iSup_tubeFigure_eq _ fun _ _ => Block.one)),
    hE.trans (iSup_unique ..)⟩

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)}
  (hround : ∀ t, ∀ p ∈ U, planeTurn t p ∈ U)

include hround

/-- The full turn at another pace: on every boundary it draws a diagram, with the same morphism. -/
theorem SkeinCat.exists_planeTurn_pace (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {c : ℝ → ℝ}
    (hc : IsLevelChange c id 0 1) :
    ∃ T' : SurfaceDiagram U X X, T'.figure = X.cylinder.mapSpace (levelMap planeTurn c id) ∧
      ∀ T : SurfaceDiagram U X X,
        T.figure = X.cylinder.mapSpace (levelMap planeTurn SkeinCat.traced.time id) →
          SkeinCat.homMk k θ T = SkeinCat.homMk k θ T' := by
  have hf := isEmbeddingIsotopy_planeTurn hround
  have hX : ∀ {t} (ht : t ∈ Icc (0 : ℝ) 1), planeTurn t = id → hf.image ht X = X := by
    intro t ht h
    refine SurfaceBoundary.ext_pts ?_
    show _ '' X.pts = X.pts
    conv_rhs => rw [← image_id X.pts]
    refine image_congr fun a _ => ?_
    rw [h, tangentMap_id]
    rfl
  have key : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S S' : SurfaceDiagram U A B), A = X →
      B = X → SkeinCat.homMk k θ S = SkeinCat.homMk k θ S' →
      ∃ T' : SurfaceDiagram U X X, T'.figure = S'.figure ∧ ∀ T : SurfaceDiagram U X X,
        T.figure = S.figure → SkeinCat.homMk k θ T = SkeinCat.homMk k θ T' := by
    rintro A B S S' rfl rfl h
    exact ⟨S', rfl, fun T hT => (SkeinCat.homMk_eq_of_figure_eq k θ hT.symm).trans h⟩
  have := key _ _ (hX _ planeTurn_zero) (hX _ planeTurn_one)
    (SkeinCat.homMk_mapLevel_eq k θ (SurfaceDiagram.verticals X) hf isLevelChange_time hc
      Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl)
  have hv : (SurfaceDiagram.verticals X).figure = X.cylinder :=
    SurfaceDiagram.isVertical_verticals X
  simpa only [SurfaceDiagram.figure_mapLevel, SurfaceFigure.across_eq_mapSpace, hv] using this

/-- **The full turn is the twist.** On the points of a row of signed colours, placed in a square
about the origin, the full turn of the surface draws the twist of the row. -/
theorem SkeinCat.homMk_planeTurn_eq_smul_id (hθ : TensorCat.IsRibbon θ) {s : ℝ} (hs : 0 < s)
    (hU : ∀ p : ℝ × ℝ, |p.1| ≤ s → |p.2| ≤ s → p ∈ U) {A : FreeMonoidalCategory (C × Bool)}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.pts = (fun a => ((⟨(s * (a.1.1 - 1 / 2), s * (a.1.2 - 1 / 2)), a.2.1⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) '' (RibbonDiagramB.boundary A).pts)
    {q : k} (hq : θ.hom.app (RibbonDiagramB.obj A) = q • 𝟙 _) (T : SurfaceDiagram U X X)
    (hT : T.figure = X.cylinder.mapSpace (levelMap planeTurn SkeinCat.traced.time id)) :
    SkeinCat.homMk k θ T = q • 𝟙 _ := by
  have hc : IsLevelChange (smoothStep (4 / 9) (5 / 9)) id 0 1 := {
    contDiff_time := contDiff_smoothStep _ _
    contDiff_height := contDiff_id
    time_mem := fun _ => ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    deriv_height_pos := fun h => by simp
    height_zero := rfl
    height_one := rfl
    time_bottom := (eventually_lt_nhds (show (0 : ℝ) < 4 / 9 by norm_num)).mono
      fun h hh => smoothStep_of_le (by norm_num) hh.le
    time_top := (eventually_gt_nhds (show (5 / 9 : ℝ) < 1 by norm_num)).mono
      fun h hh => smoothStep_of_ge (by norm_num) hh.le }
  obtain ⟨T', hT', h⟩ := exists_planeTurn_pace k θ hround X hc
  rw [h T hT]
  have hpos : ∀ t, 0 < turnScale t := fun t => by linarith [(turnScale_mem_Icc t).1]
  have hε : IsSurfaceCube U (spreadCube fun t => s / turnScale t) :=
    isSurfaceCube_spreadCube (contDiff_const.div contDiff_turnScale fun t => (hpos t).ne')
      (fun t => div_pos hs (hpos t)) (fun t => by
        rw [div_le_iff₀ (hpos t)]
        nlinarith [(turnScale_mem_Icc t).1]) hU
  set ε := spreadCube fun t => s / turnScale t
  have hcyl := cylinder_eq_push_spreadCube hs hX
  have hin : ∀ E : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A),
      (∀ z ∈ (E.figure.push ε).1, z.1 ∈ ε '' Icc 0 1) ∧
        ∀ w ∈ (E.figure.push ε).2, (range w.1 ∩ ε '' Icc 0 1).Nonempty := by
    intro E
    obtain ⟨h1, h2⟩ := E.mem_Icc_of_mem_figure
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem ε (h1 z hz)
    · rintro _ ⟨w, hw, rfl⟩
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact ⟨_, mem_range_self ⟨_, h0⟩, mem_image_of_mem ε (h2 w hw _)⟩
  obtain ⟨E₀, hE₀⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.twist A)
  obtain ⟨E₁, E₁', hdef, hE₁', hE₁⟩ := exists_isDeformableTo_cylinder A
  have hpush : ∀ (P : ℝ → Block), ContDiff ℝ ∞ P → ∀ E : Diagram (RibbonDiagramB.boundary A)
      (RibbonDiagramB.boundary A), E.figure = (RibbonDiagramB.boundary A).tubeFigure P →
        E.figure.push ε = (RibbonDiagramB.boundary A).cylinder.push (ε ∘ Block.tube P) :=
    fun P hP E hE => by
      rw [hE]
      exact Figure.push_map_comp hε ((Block.contDiff_tube hP).differentiable (by simp))
  have h0 : T'.figure = E₀.figure.push ε := by
    rw [hT', hcyl, Figure.mapSpace_push ((isSurfaceCube_spreadCube contDiff_const (fun _ => hs)
        (fun _ => by linarith) hU).contMDiff.mdifferentiable (by simp))
      ((contMDiff_levelMap (isEmbeddingIsotopy_planeTurn hround).contMDiff hc.contDiff_time
        contDiff_id).mdifferentiable (by simp)), hpush _ Block.contDiff_fullTurn E₀ hE₀]
    exact congrArg (fun f => (RibbonDiagramB.boundary A).cylinder.push f)
      (spreadCube_tube_spin (fun t => (hpos t).ne') s
        fun t => 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t).symm
  have h1 : (SurfaceDiagram.verticals X).figure = E₁.figure.push ε := by
    have hP : ContDiff ℝ ∞ fun t => Block.spin (turnScale t) 0 := by
      have := contDiff_turnScale
      unfold Block.spin
      fun_prop
    rw [hpush _ hP E₁ hE₁, spreadCube_tube_spin (fun t => (hpos t).ne') s fun _ => 0]
    simp only [turnVec_zero]
    exact (SurfaceDiagram.isVertical_verticals X).trans hcyl
  have hi0 : T'.figure.inside (ε '' Icc 0 1) = E₀.figure.push ε ∧
      T'.figure.outside (ε '' Icc 0 1) = (∅, ∅) := by
    rw [h0]
    exact ⟨SurfaceFigure.inside_eq_self (hin E₀).1 (hin E₀).2,
      SurfaceFigure.outside_eq_empty (hin E₀).1 (hin E₀).2⟩
  have hi1 : (SurfaceDiagram.verticals X).figure.inside (ε '' Icc 0 1) = E₁.figure.push ε ∧
      (SurfaceDiagram.verticals X).figure.outside (ε '' Icc 0 1) = (∅, ∅) := by
    rw [h1]
    exact ⟨SurfaceFigure.inside_eq_self (hin E₁).1 (hin E₁).2,
      SurfaceFigure.outside_eq_empty (hin E₁).1 (hin E₁).2⟩
  have hrel : SurfaceDiagram.IsCubeRelation k θ ![1, -q] ![T', SurfaceDiagram.verticals X] := by
    refine ⟨hθ, ε, A, A, ![RibbonDiagramB.twist A, RibbonDiagramB.id A], hε, fun i => ?_,
      fun i j => ?_, ?_⟩
    · fin_cases i
      · exact ⟨E₀, E₀, Relation.EqvGen.refl _, hE₀, hi0.1⟩
      · exact ⟨E₁, E₁', hdef, hE₁', hi1.1⟩
    · have hout : ∀ i, (![T', SurfaceDiagram.verticals X] i).figure.outside (ε '' Icc 0 1) =
          (∅, ∅) := fun i => by
        fin_cases i
        exacts [hi0.2, hi1.2]
      rw [hout, hout]
    · simp [Fin.sum_univ_two, hq]
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ _ _ hrel
  rw [Fin.sum_univ_two] at h
  have h' : (1 : k) • SkeinCat.homMk k θ T' +
      (-q) • SkeinCat.homMk k θ (SurfaceDiagram.verticals X) = 0 := h
  rwa [one_smul, neg_smul, add_neg_eq_zero,
    SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_verticals X)] at h'

end RibbonGraphB

end
