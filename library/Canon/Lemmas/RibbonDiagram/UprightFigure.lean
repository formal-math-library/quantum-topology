/-
Upright points of the figures drawn by expressions in elementary graphs, and the slices of such
figures at the faces and at the middle planes of the cube.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.FigurePoints
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# Upright points of figures

A point of a ribbon in the cube is upright when it lies in the plane of first coordinate `1 / 2`,
its tangent vector is not horizontal and its framing, pushed along the tangent vector to a
horizontal vector, has positive first coordinate.  Vertical ribbons and sliding rebracketings
consist of upright points; crossings, twists and arcs do not.  This separates, by the figure
alone, the expressions in elementary graphs that are stacks, those that are juxtapositions, and
the elementary graphs that are neither.

## Main definitions

* `RibbonGraphB.IsUprightPoint`, `RibbonGraphB.IsUprightFigure`: upright points and figures.
* `RibbonGraphB.IsMidUpright`: the figure meets the middle height only in upright points.
* `RibbonGraphB.IsSplit`: the figure misses the middle plane of the second coordinate.
* `RibbonDiagramB.IsElementary`: the expression is neither a composite nor a juxtaposition.

## Main results

* `RibbonDiagramB.exists_hom_of_isUprightFigure`: an expression with an upright figure is
  evaluated to a rebracketing.
* `RibbonDiagramB.isMidUpright_comp`, `RibbonDiagramB.isSplit_tensor`: stacks and juxtapositions.
* `RibbonDiagramB.isUprightFigure_or_not_isMidUpright_and_not_isSplit`: the other expressions.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- A point of a ribbon with tangent vector `τ` and framing `ν` is upright: its first coordinate
is `1 / 2`, `τ` is not horizontal, and the horizontal vector `ν - (ν₃ / τ₃) • τ` has positive
first coordinate. -/
def IsUprightPoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) : Prop :=
  z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧
    0 < z.2.1.2.2 * (z.2.1.2.2 * z.2.2.1.1 - z.2.1.1 * z.2.2.1.2.2)

variable [Category.{v} C]

/-- A figure is upright: it has no square and all its points are upright. -/
def IsUprightFigure (F : Figure C) : Prop :=
  F.2 = ∅ ∧ ∀ z ∈ F.1, IsUprightPoint z

/-- A figure meets the height `1 / 2` only in upright points of ribbons. -/
def IsMidUpright (F : Figure C) : Prop :=
  (∀ z ∈ F.1, z.1.2.2 = 1 / 2 → IsUprightPoint z) ∧ ∀ w ∈ F.2, ∀ q, (w.1 q).2.2 ≠ 1 / 2

/-- A figure does not meet the plane of second coordinate `1 / 2`. -/
def IsSplit (F : Figure C) : Prop :=
  (∀ z ∈ F.1, z.1.2.1 ≠ 1 / 2) ∧ ∀ w ∈ F.2, ∀ q, (w.1 q).2.1 ≠ 1 / 2

/-- An upright figure meets the middle height only in upright points. -/
theorem IsUprightFigure.isMidUpright {F : Figure C} (h : IsUprightFigure F) : IsMidUpright F :=
  ⟨fun z hz _ => h.2 z hz, fun w hw => by rw [h.1] at hw; exact hw.elim⟩

omit [Category.{v} C] in
/-- A point of the tube of an object is upright exactly when the block of its height moves it
into the plane `x = 1 / 2` and turns its framing to a vector with positive first coordinate. -/
theorem isUprightPoint_tube_iff {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) {t x y w : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsUprightPoint
        ((Block.tube P (a.1.1, a.1.2, t),
          (x * outward a.2.2.2) • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t,
          y • (((P t).lin a.2.1).1, ((P t).lin a.2.1).2, (0 : ℝ)) +
            w • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t, a.2.2.1) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ↔
      ((P t).app a.1).1 = 1 / 2 ∧ 0 < ((P t).lin a.2.1).1 := by
  have h1 := Block.deriv_tube_height hP a.1 t
  set V := deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t
  have hσ : x * outward a.2.2.2 ≠ 0 :=
    mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward])
  simp only [IsUprightPoint, Block.tube, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, h1, mul_one, mul_zero, zero_add, Prod.mk.eta, ne_eq, hσ, not_false_eq_true,
    true_and]
  refine and_congr_right fun _ => ?_
  have hpos : 0 < (x * outward a.2.2.2) ^ 2 * y :=
    mul_pos (pow_two_pos_of_ne_zero hσ) hy
  rw [show x * outward a.2.2.2 * (x * outward a.2.2.2 * (y * ((P t).lin a.2.1).1 + w * V.1) -
      x * outward a.2.2.2 * V.1 * w) =
      (x * outward a.2.2.2) ^ 2 * y * ((P t).lin a.2.1).1 by ring]
  exact mul_pos_iff_of_pos_left hpos

/-- A tube is upright exactly when, at every height, its blocks move the points of the object
into the plane `x = 1 / 2` and turn their framings to vectors with positive first coordinate. -/
theorem isUprightFigure_tubeFigure {A : Boundary C} {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (h : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1,
      ((P t).app a.1).1 = 1 / 2 ∧ 0 < ((P t).lin a.2.1).1) :
    IsUprightFigure (A.tubeFigure P) := by
  refine ⟨A.tubeFigure_snd P, fun z hz => ?_⟩
  obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := (A.mem_tubeFigure_fst hP z).1 hz
  exact (isUprightPoint_tube_iff hP a hx hy).2 (h a ha t ht)

/-- A tube has, over each point of its object and at each height, a point which is upright only
if the block of that height moves the point into the plane `x = 1 / 2` and turns its framing to
a vector with positive first coordinate. -/
theorem exists_mem_tubeFigure_point {A : Boundary C} {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ (A.tubeFigure P).1, z.1 = (((P t).app a.1).1, ((P t).app a.1).2, t) ∧
      (IsUprightPoint z → ((P t).app a.1).1 = 1 / 2 ∧ 0 < ((P t).lin a.2.1).1) :=
  ⟨_, (A.mem_tubeFigure_fst hP _).2 ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl,
    (isUprightPoint_tube_iff hP a one_pos one_pos).1⟩

omit [Category.{v} C] in
/-- Retracting the cube onto a half keeps upright points upright, and no others become upright. -/
theorem isUprightPoint_squeeze_iff (top : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    IsUprightPoint (squeeze top z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2) ↔
      IsUprightPoint z := by
  simp only [IsUprightPoint, squeeze, squeezeL_apply, ne_eq, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [show z.2.1.2.2 / 2 * (z.2.1.2.2 / 2 * z.2.2.1.1 - z.2.1.1 * (z.2.2.1.2.2 / 2)) =
    1 / 4 * (z.2.1.2.2 * (z.2.1.2.2 * z.2.2.1.1 - z.2.1.1 * z.2.2.1.2.2)) by ring]
  exact mul_pos_iff_of_pos_left (by norm_num)

/-- The derivative of the retraction of the cube onto a half `y ↦ b + y / 2`. -/
theorem fderiv_tube_rect (b : ℝ) (p d : ℝ × ℝ × ℝ) :
    fderiv ℝ (Block.tube fun _ => Block.rect 0 1 b (1 / 2)) p d = (d.1, d.2.1 / 2, d.2.2) := by
  have h : HasDerivAt (fun s => Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) (p.1, p.2.1, s))
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2 := by
    show HasDerivAt (fun s : ℝ => (((Block.rect 0 1 b (1 / 2)).app (p.1, p.2.1)).1,
      ((Block.rect 0 1 b (1 / 2)).app (p.1, p.2.1)).2, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) p.2.2
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  rw [Block.fderiv_tube contDiff_const, h.deriv]
  simp [Block.lin_rect, div_eq_inv_mul, mul_comm]

/-- The figure of a retraction of the cube onto a half in the second coordinate. -/
theorem Figure.map_tube_rect (b : ℝ) (T : Figure C) :
    T.map (Block.tube fun _ => Block.rect 0 1 b (1 / 2)) =
      ((fun z => ((z.1.1, b + z.1.2.1 / 2, z.1.2.2), (z.2.1.1, z.2.1.2.1 / 2, z.2.1.2.2),
          (z.2.2.1.1, z.2.2.1.2.1 / 2, z.2.2.1.2.2), z.2.2.2)) '' T.1,
        (fun w => (fun q => ((w.1 q).1, b + (w.1 q).2.1 / 2, (w.1 q).2.2), w.2)) '' T.2) := by
  have hp : ∀ p : ℝ × ℝ × ℝ, Block.tube (fun _ => Block.rect 0 1 b (1 / 2)) p =
      (p.1, b + p.2.1 / 2, p.2.2) := by
    intro p
    simp [Block.tube, Block.app_rect, div_eq_inv_mul, mul_comm]
  simp only [Figure.map, fderiv_tube_rect, hp, Function.comp_def]

/-- Retracting the cube onto a half `y ↦ b + y / 2` keeps upright figures upright, and no other
figure becomes upright. -/
theorem isUprightFigure_map_tube_rect_iff (b : ℝ) (T : Figure C) :
    IsUprightFigure (T.map (Block.tube fun _ => Block.rect 0 1 b (1 / 2))) ↔
      IsUprightFigure T := by
  simp only [Figure.map_tube_rect, IsUprightFigure, image_eq_empty, forall_mem_image]
  exact Iff.rfl

/-- Retracting the cube onto a half of heights keeps upright figures upright, and no other
figure becomes upright. -/
theorem isUprightFigure_map_squeeze_iff (top : Bool) (T : Figure C) :
    IsUprightFigure (T.map (squeeze top)) ↔ IsUprightFigure T := by
  simp only [Figure.map_squeeze, IsUprightFigure, image_eq_empty, forall_mem_image,
    isUprightPoint_squeeze_iff]

/-- A union is upright exactly when both figures are. -/
theorem isUprightFigure_sup_iff {S T : Figure C} :
    IsUprightFigure (S ⊔ T) ↔ IsUprightFigure S ∧ IsUprightFigure T := by
  simp only [IsUprightFigure, Prod.snd_sup, Prod.fst_sup, sup_eq_union, union_empty_iff,
    mem_union, or_imp, forall_and]
  tauto

/-- The figure of vertical ribbons over points in the plane `x = 1 / 2` framed by the first
coordinate direction is upright. -/
theorem isUprightFigure_cylinder {A : Boundary C}
    (h : ∀ a ∈ A.pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0)) : IsUprightFigure A.cylinder := by
  refine ⟨rfl, fun z hz => ?_⟩
  obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := h a ha
  have hσ : x * outward a.2.2.2 ≠ 0 :=
    mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward])
  refine ⟨h1, hσ, ?_⟩
  simp only [h2, mul_one, zero_mul, sub_zero]
  nlinarith [mul_pos (pow_two_pos_of_ne_zero hσ) hy]

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundary of a row lie in the plane `x = 1 / 2`, are framed by the first
coordinate direction and have a second coordinate in the open interval. -/
theorem boundary_point_shape {X : FreeMonoidalCategory (C × Bool)}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (boundary X).pts) :
    a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) ∧ a.1.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
  exact ⟨rfl, rfl, rowY_mem X j⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The first coordinate of a point of a boundary in the middle of a crossing is `a + w / 2`. -/
theorem cross_app_fst_of_mem_boundary {X : FreeMonoidalCategory (C × Bool)}
    {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hp : p ∈ (boundary X).pts) (a w b b' : ℝ) :
    ((Block.cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2)) (Block.rect 0 1 b' (1 / 2))
      (1 / 2)).app p.1).1 = a + w / 2 := by
  rw [Block.cross, Block.slide3_of_mem (by norm_num) (by norm_num), Block.app_fst,
    (boundary_point_shape hp).1]
  simp only [Block.rect, Block.comp, Block.app, Block.lin, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Both crossings of a row through a half other than the middle have a point that is not
upright at the middle height, and a point in the plane `y = 1 / 2`. -/
theorem exists_not_upright_cross {X : FreeMonoidalCategory (C × Bool)}
    (hX : (boundary X).pts.Nonempty) {a w b b' : ℝ} (haw : a + w / 2 ≠ 1 / 2)
    (hb : b + b' = 1 / 2) (hb0 : b * b' = 0) :
    (∃ z ∈ ((boundary X).tubeFigure (Block.cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
        (Block.rect 0 1 b' (1 / 2)))).1, z.1.2.2 = 1 / 2 ∧ ¬IsUprightPoint z) ∧
      ∃ z ∈ ((boundary X).tubeFigure (Block.cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
        (Block.rect 0 1 b' (1 / 2)))).1, z.1.2.1 = 1 / 2 := by
  obtain ⟨p, hp⟩ := hX
  set P := Block.cross (Block.rect a w 0 1) (Block.rect 0 1 b (1 / 2))
    (Block.rect 0 1 b' (1 / 2)) with hPdef
  have hP : ContDiff ℝ ∞ P := Block.contDiff_cross _ _ _
  constructor
  · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_tubeFigure_point hP hp (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    refine ⟨z, hz, by rw [hz1], fun hu => haw ?_⟩
    rw [← (hz2 hu).1, hPdef, cross_app_fst_of_mem_boundary hp]
  · have hc : ContinuousOn (fun t => ((P t).app p.1).2) (Icc 0 1) := by
      simp only [Block.app_snd]
      exact ((hP.continuous.fst.snd.add (continuous_const.mul hP.continuous.snd.fst.snd)).add
        (continuous_const.mul hP.continuous.snd.snd.snd)).continuousOn
    have hy := (boundary_point_shape hp).2.2
    have h0 : ((P 0).app p.1).2 = b + p.1.2 / 2 := by
      rw [hPdef, Block.cross_zero, Block.app_rect]
      ring
    have h1 : ((P 1).app p.1).2 = b' + p.1.2 / 2 := by
      rw [hPdef, Block.cross_one, Block.app_rect]
      ring
    have hmem : (1 / 2 : ℝ) ∈ uIcc ((P 0).app p.1).2 ((P 1).app p.1).2 := by
      rw [h0, h1, mem_uIcc]
      rcases mul_eq_zero.1 hb0 with rfl | rfl
      · left
        constructor <;> linarith [hy.1, hy.2]
      · right
        constructor <;> linarith [hy.1, hy.2]
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc (f := fun t => ((P t).app p.1).2)
      (a := 0) (b := 1) (by rwa [uIcc_of_le zero_le_one]) hmem
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨z, hz, hz1, -⟩ := exists_mem_tubeFigure_point hP hp ht
    exact ⟨z, hz, by rw [hz1]; exact hte⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A full turn of a row, in either direction, has a point that is not upright at the middle
height, and a point in the plane `y = 1 / 2`. -/
theorem exists_not_upright_fullTurn {X : FreeMonoidalCategory (C × Bool)}
    (hX : (boundary X).pts.Nonempty) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (h0 : P 0 = Block.one) (hhalf : P (1 / 2) = Block.fullTurn (1 / 2)) :
    (∃ z ∈ ((boundary X).tubeFigure P).1, z.1.2.2 = 1 / 2 ∧ ¬IsUprightPoint z) ∧
      ∃ z ∈ ((boundary X).tubeFigure P).1, z.1.2.1 = 1 / 2 := by
  obtain ⟨p, hp⟩ := hX
  obtain ⟨-, hfr, -⟩ := boundary_point_shape hp
  obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧ Block.fullTurn (1 / 2) = Block.spin c Real.pi := by
    refine ⟨_, Block.fullTurn_scale_pos (1 / 2), ?_⟩
    rw [Block.fullTurn, smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    congr 1
    ring
  constructor
  · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_tubeFigure_point hP hp (t := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    refine ⟨z, hz, by rw [hz1], fun hu => ?_⟩
    have h := (hz2 hu).2
    rw [hhalf, e, hfr, Block.lin_fst] at h
    simp [Block.spin] at h
    linarith
  · have hcont : ContinuousOn (fun t => ((P t).app p.1).2) (Icc 0 (1 / 2)) := by
      simp only [Block.app_snd]
      exact ((hP.continuous.fst.snd.add (continuous_const.mul hP.continuous.snd.fst.snd)).add
        (continuous_const.mul hP.continuous.snd.snd.snd)).continuousOn
    have e0 : ((P 0).app p.1).2 = p.1.2 := by rw [h0, Block.app_one]
    have e1 : ((P (1 / 2)).app p.1).2 = 1 / 2 - c * (p.1.2 - 1 / 2) := by
      rw [hhalf, e, Block.app_snd]
      simp [Block.spin]
      ring
    have hmem : (1 / 2 : ℝ) ∈ uIcc ((P 0).app p.1).2 ((P (1 / 2)).app p.1).2 := by
      rw [e0, e1, mem_uIcc]
      rcases le_total p.1.2 (1 / 2) with h | h
      · exact Or.inl ⟨h, by nlinarith⟩
      · exact Or.inr ⟨by nlinarith, h⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc
      (f := fun t => ((P t).app p.1).2) (a := 0) (b := 1 / 2)
      (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]) hmem
    rw [uIcc_of_le (by norm_num)] at ht
    obtain ⟨z, hz, hz1, -⟩ := exists_mem_tubeFigure_point hP hp
      (t := t) ⟨ht.1, by linarith [ht.2]⟩
    exact ⟨z, hz, by rw [hz1]; exact hte⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The middle of a cup or of a cap: a point with horizontal tangent at the middle height and
in the plane `y = 1 / 2`. -/
theorem exists_mid_arc (top : Bool) (a : C × Bool) :
    ∃ z ∈ (Boundary.arcsFigure top 0 (point a)).1,
      z.1.2.2 = 1 / 2 ∧ z.1.2.1 = 1 / 2 ∧ z.2.1.2.2 = 0 := by
  rw [arcsFigure_point]
  refine ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_, ?_, ?_⟩
  · cases top <;> simp only [arc, arcHeight_half] <;> norm_num [level, outward]
  · simp only [arc]
    rw [smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)]
    norm_num
  · rw [(hasDerivAt_arc top 0 (1 / 2, 1 / 2) (1 / 2)).deriv, deriv_arcHeight_half]
    simp

/-- The middle of the square of a coupon is the centre of the cube. -/
theorem exists_mid_square (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    ∃ w ∈ (RibbonDiagramB.coupon X Y f).figure.2, ∃ q,
      (w.1 q).2.2 = 1 / 2 ∧ (w.1 q).2.1 = 1 / 2 :=
  ⟨_, Or.inr rfl, ⟨(1 / 2, 1 / 2), by simp [unitSquare]; norm_num⟩,
    by simp [square]; norm_num, by simp [square]; norm_num⟩

/-- A sliding rebracketing of rows is upright. -/
theorem isUprightFigure_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    IsUprightFigure (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure := by
  have hpt : ∀ z ∈ ((places X).zip (places Y)).zip (ends X),
      IsUprightFigure ((point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) := by
    intro z hz
    obtain ⟨hm, hm'⟩ := List.of_mem_zip (List.of_mem_zip hz).1
    refine isUprightFigure_tubeFigure (Block.contDiff_slide _ _) fun a ha t _ => ?_
    obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), z.2.1, z.2.2) := ha
    obtain ⟨h1, h2⟩ := app_lin_of_mem_places X hm
    obtain ⟨h3, h4⟩ := app_lin_of_mem_places Y hm'
    have h1' := congrArg Prod.fst h1
    have h2' := congrArg Prod.fst h2
    have h3' := congrArg Prod.fst h3
    have h4' := congrArg Prod.fst h4
    rw [Block.app_fst] at h1' h3'
    rw [Block.lin_fst] at h2' h4'
    simp only [Block.slide, Block.app_fst, Block.lin_fst, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1' h2' h3' h4' ⊢
    constructor
    · linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h1' +
        smoothStep (1 / 3) (2 / 3) t * h3'
    · have : ((1 : ℝ) * ((1 - smoothStep (1 / 3) (2 / 3) t) * z.1.1.2.1.1 +
          smoothStep (1 / 3) (2 / 3) t * z.1.2.2.1.1) +
          0 * ((1 - smoothStep (1 / 3) (2 / 3) t) * z.1.1.2.2.1 +
            smoothStep (1 / 3) (2 / 3) t * z.1.2.2.2.1)) = 1 := by
        linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h2' +
          smoothStep (1 / 3) (2 / 3) t * h4'
      rw [this]
      exact one_pos
  show IsUprightFigure (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
    (point z.2).tubeFigure (Block.slide z.1.1 z.1.2))
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [Prod.snd_iSup, iSup_eq_iUnion, Boundary.tubeFigure_snd, iUnion_empty]
  · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hw
    obtain ⟨z, hz, hw⟩ := hw
    exact (hpt z hz).2 w hw

/-- The vertical ribbons over a row are upright. -/
theorem isUprightFigure_id (X : FreeMonoidalCategory (C × Bool)) :
    IsUprightFigure (RibbonDiagramB.id X : RibbonDiagramB C X X).figure :=
  isUprightFigure_cylinder fun _ ha =>
    ⟨(boundary_point_shape ha).1, (boundary_point_shape ha).2.1⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty figure is upright. -/
theorem isUprightFigure_bot : IsUprightFigure (⊥ : Figure C) :=
  ⟨rfl, fun _ hz => hz.elim⟩

/-- An expression is neither a composite nor a juxtaposition. -/
def IsElementary : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.comp _ _ => False
  | _, _, RibbonDiagramB.tensor _ _ => False
  | _, _, _ => True

/-- **An elementary graph is upright, or it meets the middle height in a point that is not
upright and meets the middle plane of the second coordinate.** -/
theorem isUprightFigure_or_not_isMidUpright_and_not_isSplit
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) (hD : IsElementary D) :
    IsUprightFigure D.figure ∨ (¬IsMidUpright D.figure ∧ ¬IsSplit D.figure) := by
  have key : ∀ {F : Figure C}, (∃ z ∈ F.1, z.1.2.2 = 1 / 2 ∧ ¬IsUprightPoint z) →
      (∃ z ∈ F.1, z.1.2.1 = 1 / 2) → ¬IsMidUpright F ∧ ¬IsSplit F := by
    rintro F ⟨z, hz, h1, h2⟩ ⟨z', hz', h3⟩
    exact ⟨fun h => h2 (h.1 z hz h1), fun h => h.1 z' hz' h3⟩
  cases D with
  | id X => exact Or.inl (isUprightFigure_id X)
  | comp f g => exact hD.elim
  | tensor f g => exact hD.elim
  | struct s => exact Or.inl (isUprightFigure_struct s)
  | crossing X Y =>
    rcases eq_empty_or_nonempty (boundary X).pts with hX | hX
    · rcases eq_empty_or_nonempty (boundary Y).pts with hY | hY
      · refine Or.inl ?_
        show IsUprightFigure ((boundary X).tubeFigure _ ⊔ (boundary Y).tubeFigure _)
        rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hX, (Boundary.tubeFigure_eq_bot_iff _ _).2 hY,
          sup_idem]
        exact isUprightFigure_bot
      · obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := exists_not_upright_cross (X := Y) hY (a := 0)
          (w := 1 / 2) (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
        exact Or.inr (key ⟨z, Or.inr hz, h⟩ ⟨z', Or.inr hz', h'⟩)
    · obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := exists_not_upright_cross (X := X) hX (a := 1 / 2)
        (w := 1 / 2) (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      exact Or.inr (key ⟨z, Or.inl hz, h⟩ ⟨z', Or.inl hz', h'⟩)
  | crossingInv X Y =>
    rcases eq_empty_or_nonempty (boundary X).pts with hX | hX
    · rcases eq_empty_or_nonempty (boundary Y).pts with hY | hY
      · refine Or.inl ?_
        show IsUprightFigure ((boundary Y).tubeFigure _ ⊔ (boundary X).tubeFigure _)
        rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hX, (Boundary.tubeFigure_eq_bot_iff _ _).2 hY,
          sup_idem]
        exact isUprightFigure_bot
      · obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := exists_not_upright_cross (X := Y) hY (a := 0)
          (w := 1 / 2) (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        exact Or.inr (key ⟨z, Or.inl hz, h⟩ ⟨z', Or.inl hz', h'⟩)
    · obtain ⟨⟨z, hz, h⟩, ⟨z', hz', h'⟩⟩ := exists_not_upright_cross (X := X) hX (a := 1 / 2)
        (w := 1 / 2) (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
      exact Or.inr (key ⟨z, Or.inr hz, h⟩ ⟨z', Or.inr hz', h'⟩)
  | twist X =>
    rcases eq_empty_or_nonempty (boundary X).pts with hX | hX
    · refine Or.inl ?_
      show IsUprightFigure ((boundary X).tubeFigure _)
      rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hX]
      exact isUprightFigure_bot
    · obtain ⟨h1, h2⟩ := exists_not_upright_fullTurn hX Block.contDiff_fullTurn
        Block.fullTurn_zero rfl
      exact Or.inr (key h1 h2)
  | twistInv X =>
    rcases eq_empty_or_nonempty (boundary X).pts with hX | hX
    · refine Or.inl ?_
      show IsUprightFigure ((boundary X).tubeFigure _)
      rw [(Boundary.tubeFigure_eq_bot_iff _ _).2 hX]
      exact isUprightFigure_bot
    · obtain ⟨h1, h2⟩ := exists_not_upright_fullTurn hX
        (P := fun t => Block.fullTurn (1 - t))
        (Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id))
        (by rw [sub_zero, Block.fullTurn_one]) (by norm_num)
      exact Or.inr (key h1 h2)
  | cup V =>
    obtain ⟨z, hz, h1, h2, h3⟩ := exists_mid_arc true (V, true)
    exact Or.inr (key ⟨z, hz, h1, fun h => h.2.1 h3⟩ ⟨z, hz, h2⟩)
  | cap V =>
    obtain ⟨z, hz, h1, h2, h3⟩ := exists_mid_arc false (V, true)
    exact Or.inr (key ⟨z, hz, h1, fun h => h.2.1 h3⟩ ⟨z, hz, h2⟩)
  | coupon X Y f =>
    obtain ⟨w, hw, q, h1, h2⟩ := exists_mid_square X Y f
    exact Or.inr ⟨fun h => h.2 w hw q h1, fun h => h.2 w hw q h2⟩

variable [BraidedCategory C]

/-- **An expression with an upright figure is evaluated to a rebracketing**, when the twist of
the unit object is the identity. -/
theorem exists_hom_of_isUprightFigure (θ : 𝟭 C ≅ 𝟭 C) (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (h : IsUprightFigure D.figure) : ∃ s : X ⟶ Y, eval θ D = rowMap s := by
  induction D with
  | id X => exact ⟨𝟙 X, (rowMap_id X).symm⟩
  | comp f g ihf ihg =>
    obtain ⟨h1, h2⟩ := isUprightFigure_sup_iff.1 h
    obtain ⟨s, hs⟩ := ihf ((isUprightFigure_map_squeeze_iff false _).1 h1)
    obtain ⟨s', hs'⟩ := ihg ((isUprightFigure_map_squeeze_iff true _).1 h2)
    exact ⟨s ≫ s', by rw [eval_comp, hs, hs', rowMap_comp]⟩
  | tensor f g ihf ihg =>
    obtain ⟨h1, h2⟩ := isUprightFigure_sup_iff.1 h
    obtain ⟨s, hs⟩ := ihf ((isUprightFigure_map_tube_rect_iff 0 _).1 h1)
    obtain ⟨s', hs'⟩ := ihg ((isUprightFigure_map_tube_rect_iff (1 / 2) _).1 h2)
    refine ⟨s ⊗ₘ s', ?_⟩
    rw [eval_tensor, hs, hs']
    exact (rowMap_tensor s s').symm
  | @struct X Y s => exact ⟨s, rfl⟩
  | cup V =>
    obtain ⟨z, hz, -, -, h3⟩ := exists_mid_arc true (V, true)
    exact absurd h3 (h.2 z hz).2.1
  | cap V =>
    obtain ⟨z, hz, -, -, h3⟩ := exists_mid_arc false (V, true)
    exact absurd h3 (h.2 z hz).2.1
  | coupon X Y f =>
    obtain ⟨w, hw, -⟩ := exists_mid_square X Y f
    rw [h.1] at hw
    exact hw.elim
  | crossing X Y =>
    have hX : (boundary X).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hX => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_cross (X := X) hX (a := 1 / 2)
        (w := 1 / 2) (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      exact hn (h.2 z (Or.inl hz))
    have hY : (boundary Y).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hY => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_cross (X := Y) hY (a := 0)
        (w := 1 / 2) (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
      exact hn (h.2 z (Or.inr hz))
    refine (exists_hom_of_figure_eq_bot θ hθ _ ?_).2
    show (boundary X).tubeFigure _ ⊔ (boundary Y).tubeFigure _ = ⊥
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff]
    exact ⟨hX, hY⟩
  | crossingInv X Y =>
    have hX : (boundary X).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hX => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_cross (X := X) hX (a := 1 / 2)
        (w := 1 / 2) (b := 1 / 2) (b' := 0) (by norm_num) (by norm_num) (by norm_num)
      exact hn (h.2 z (Or.inr hz))
    have hY : (boundary Y).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hY => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_cross (X := Y) hY (a := 0)
        (w := 1 / 2) (b := 0) (b' := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      exact hn (h.2 z (Or.inl hz))
    refine (exists_hom_of_figure_eq_bot θ hθ _ ?_).2
    show (boundary Y).tubeFigure _ ⊔ (boundary X).tubeFigure _ = ⊥
    rw [sup_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff, Boundary.tubeFigure_eq_bot_iff]
    exact ⟨hY, hX⟩
  | twist X =>
    have hX : (boundary X).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hX => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_fullTurn hX Block.contDiff_fullTurn
        Block.fullTurn_zero rfl
      exact hn (h.2 z hz)
    exact (exists_hom_of_figure_eq_bot θ hθ (RibbonDiagramB.twist X)
      ((Boundary.tubeFigure_eq_bot_iff _ _).2 hX)).2
  | twistInv X =>
    have hX : (boundary X).pts = ∅ := by
      refine not_nonempty_iff_eq_empty.1 fun hX => ?_
      obtain ⟨⟨z, hz, -, hn⟩, -⟩ := exists_not_upright_fullTurn hX
        (P := fun t => Block.fullTurn (1 - t))
        (Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id))
        (by rw [sub_zero, Block.fullTurn_one]) (by norm_num)
      exact hn (h.2 z hz)
    exact (exists_hom_of_figure_eq_bot θ hθ (RibbonDiagramB.twistInv X)
      ((Boundary.tubeFigure_eq_bot_iff _ _).2 hX)).2

/-! ### The faces -/

omit [BraidedCategory C] in
/-- The points of a drawn figure lie in the closed cube over the open square. -/
theorem mem_slab_of_mem_figure {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) : z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨E, hE⟩ := isDrawn D
  rw [← hE] at hz
  rcases E.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨h, h', -⟩
  · exact ⟨h.1.2, ⟨h.2.1.le, h.2.2.le⟩⟩
  · refine ⟨h.2, ?_⟩
    rcases h' with h' | h' <;> rw [h'] <;> simp

omit [BraidedCategory C] in
/-- The squares of a drawn figure lie in the open cube. -/
theorem mem_openCube_of_mem_figure_snd {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ D.figure.2) (q : unitSquare) : w.1 q ∈ openCube := by
  obtain ⟨E, hE⟩ := isDrawn D
  rw [← hE] at hw
  exact E.range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩

omit [BraidedCategory C] in
/-- **A drawn figure meets a face in the ends of the vertical ribbons over the boundary of the
row on that face.** -/
theorem mem_figure_iff_of_height_eq_level {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (h : z.1.2.2 = level top) :
    z ∈ D.figure.1 ↔ z ∈ (boundary (if top then Y else X)).cylinder.1 := by
  obtain ⟨E, hE⟩ := isDrawn D
  obtain ⟨δ, hδ, -, h1, h2, -⟩ := E.exists_collar_abs
  have he : (if top then boundary Y else boundary X) = boundary (if top then Y else X) := by
    cases top <;> rfl
  rw [← hE, ← he]
  exact ⟨fun hz => h1 top z hz (by rw [h, sub_self, abs_zero]; exact hδ.le),
    fun hz => h2 top z hz (by rw [h, sub_self, abs_zero]; exact hδ.le)⟩

omit [BraidedCategory C] in
/-- A point of the figure of an expression on a face is upright. -/
theorem isUprightPoint_of_height_eq_level {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) (top : Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (h : z.1.2.2 = level top) : IsUprightPoint z :=
  (isUprightFigure_id (if top then Y else X)).2 z ((mem_figure_iff_of_height_eq_level D top h).1 hz)

omit [BraidedCategory C] in
/-- A stack meets the middle height only in upright points. -/
theorem isMidUpright_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
    (g : RibbonDiagramB C Y Z) : IsMidUpright (f.comp g).figure := by
  show IsMidUpright (f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true))
  rw [Figure.map_squeeze, Figure.map_squeeze]
  constructor
  · rintro z (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) h
    · refine (isUprightPoint_squeeze_iff false a).2
        (isUprightPoint_of_height_eq_level f true ha ?_)
      simp only [squeeze, level, Bool.false_eq_true, if_false] at h
      simp only [level, if_true]
      linarith
    · refine (isUprightPoint_squeeze_iff true a).2
        (isUprightPoint_of_height_eq_level g false ha ?_)
      simp only [squeeze, level, if_true] at h
      simp only [level, Bool.false_eq_true, if_false]
      linarith
  · rintro w (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) q h
    · have := (mem_openCube_of_mem_figure_snd f ha q).2.2
      simp only [Function.comp_apply, squeeze, level, Bool.false_eq_true, if_false] at h
      linarith
    · have := (mem_openCube_of_mem_figure_snd g ha q).2.1
      simp only [Function.comp_apply, squeeze, level, if_true] at h
      linarith

omit [BraidedCategory C] in
/-- A juxtaposition misses the middle plane of the second coordinate. -/
theorem isSplit_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    IsSplit (f.tensor g).figure := by
  show IsSplit (f.figure.map (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
    g.figure.map (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2)))
  rw [Figure.map_tube_rect, Figure.map_tube_rect]
  constructor
  · rintro z (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · have := (mem_slab_of_mem_figure f ha).1.2
      show 0 + a.1.2.1 / 2 ≠ 1 / 2
      intro h
      linarith
    · have := (mem_slab_of_mem_figure g ha).1.1
      show 1 / 2 + a.1.2.1 / 2 ≠ 1 / 2
      intro h
      linarith
  · rintro w (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) q
    · have := (mem_openCube_of_mem_figure_snd f ha q).1.2.2
      show 0 + (a.1 q).2.1 / 2 ≠ 1 / 2
      intro h
      linarith
    · have := (mem_openCube_of_mem_figure_snd g ha q).1.2.1
      show 1 / 2 + (a.1 q).2.1 / 2 ≠ 1 / 2
      intro h
      linarith

end RibbonDiagramB

end
