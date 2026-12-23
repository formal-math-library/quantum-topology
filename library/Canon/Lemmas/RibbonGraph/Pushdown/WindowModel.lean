/-
The drawing of parallel strands juxtaposed with a coupon, read as planar ribbons over the
heights.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Pushdown.PlanarMap
import Canon.Lemmas.RibbonGraph.Pushdown.RowPicture

/-!
# The drawing of a coupon beside parallel strands

The expression `id W ⊗ coupon U V f` is drawn in the plane of first coordinate `1 / 2`: the
strands of `W` are vertical on the left, the square of the coupon stands between the second
coordinates `5 / 8` and `7 / 8` and the heights `1 / 3` and `2 / 3`, and its legs are ribbons
over the heights below and above it.

## Main definitions

* `RibbonDiagramB.legShape`: the second coordinate of such a leg at each height.

## Main results

* `RibbonDiagramB.tube_lHalf_eq`, `RibbonDiagramB.tube_rHalf_eq`: the halves as planar maps.
* `RibbonDiagramB.mem_figure_id_tensor_coupon_iff`: the ribbons of the drawing.
* `RibbonDiagramB.figure_id_tensor_coupon_snd`: its square.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The second coordinate at the height `u` of the leg over the point `y` of a coupon drawn in
the right half of the square. -/
def legShape (top : Bool) (y u : ℝ) : ℝ :=
  1 / 2 + (y + legStep top (3 * u - if top then 2 else 0) * (1 / 4 - y / 2)) / 2

/-- The shape of a leg is smooth. -/
theorem contDiff_legShape (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (legShape top y) :=
  contDiff_const.add ((contDiff_const.add (((contDiff_legStep top).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)).div_const _)

/-- The retraction onto the left half of the square is a planar map. -/
theorem tube_lHalf_eq :
    (Block.tube fun _ => Block.lHalf) = planarMap (fun _ y => y / 2) fun h => h := by
  funext p
  simp only [Block.tube, planarMap, Block.app, Block.lHalf, Block.rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try ring)

/-- The retraction onto the right half of the square is a planar map. -/
theorem tube_rHalf_eq :
    (Block.tube fun _ => Block.rHalf) = planarMap (fun _ y => 1 / 2 + y / 2) fun h => h := by
  funext p
  simp only [Block.tube, planarMap, Block.app, Block.rHalf, Block.rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try ring)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a row are planar ribbons. -/
theorem mem_cylinder_boundary_iff (X : FreeMonoidalCategory (C × Bool))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (boundary X).cylinder.1 ↔ ∃ j,
      z ∈ (curveFigureOn (Icc (0 : ℝ) 1) (fun h => (1 / 2, rowY X j, h)) (fun _ => (1, 0, 0))
        (outward (rowEnd X j).2) (rowEnd X j).1).1 := by
  have hd : ∀ (p : ℝ) (t : ℝ), deriv (fun h : ℝ => (((1 : ℝ) / 2, p, h) : ℝ × ℝ × ℝ)) t =
      (0, 0, 1) := fun p t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
    refine ⟨j, t, ht, x, hx, y, hy, w, ?_⟩
    rw [hd]
    simp
  · rintro ⟨j, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨_, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, t, ht, x, hx, y, hy, w, ?_⟩
    rw [hd]
    simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image in the right half of the square of a leg of a coupon is a planar ribbon. -/
theorem map_rHalf_leg (top : Bool) (y : ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn (Icc (0 : ℝ) 1) (leg top y) (fun _ => (1, 0, 0)) σ X).map
        (Block.tube fun _ => Block.rHalf) =
      curveFigureOn (if top then Icc (2 / 3) 1 else Icc 0 (1 / 3))
        (fun h => (1 / 2, legShape top y h, h)) (fun _ => (1, 0, 0)) σ X := by
  set c : ℝ := if top then 2 / 3 else 0 with hc
  have eF : leg top y = fun s => (1 / 2, y + legStep top s * (1 / 4 - y / 2), c + s / 3) := rfl
  have hI : ((fun h : ℝ => h) ∘ fun s => c + s / 3) '' Icc (0 : ℝ) 1 =
      if top then Icc (2 / 3) 1 else Icc 0 (1 / 3) := by
    ext h
    simp only [mem_image, Function.comp_apply]
    constructor
    · rintro ⟨s, hs, rfl⟩
      cases top <;> simp only [hc, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
        constructor <;> linarith [hs.1, hs.2]
    · intro hh
      refine ⟨3 * (h - c), ?_, by ring⟩
      cases top <;> simp only [hc, Bool.false_eq_true, if_false, if_true, mem_Icc] at hh ⊢ <;>
        constructor <;> linarith [hh.1, hh.2]
  have hH : ∀ s : ℝ, HasDerivAt (fun s => c + s / 3) (1 / 3) s := fun s =>
    ((hasDerivAt_id s).div_const 3).const_add c
  have hF : Differentiable ℝ fun s => y + legStep top s * (1 / 4 - y / 2) :=
    (differentiable_const y).fun_add
      (((contDiff_legStep top).differentiable (by simp)).fun_mul (differentiable_const _))
  rw [tube_rHalf_eq, eF,
    curveFigureOn_map_planarMap (f := legShape top y) (by fun_prop) differentiable_fun_id σ X
      hF (fun s => (hH s).differentiableAt), hI]
  · intro s _
    rw [(hH s).deriv]
    simp
  · intro s _
    refine ⟨(contDiff_legShape top y).differentiable (by simp) _, .of_forall fun u => ?_⟩
    have e3 : 3 * (c + u / 3) - (if top then (2 : ℝ) else 0) = u := by
      cases top <;> simp [hc] <;> ring
    simp only [Function.comp_apply, legShape, e3]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image in the left half of the square of a vertical ribbon is a vertical ribbon. -/
theorem map_lHalf_vertical (y : ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn (Icc (0 : ℝ) 1) (fun h => (1 / 2, y, h)) (fun _ => (1, 0, 0)) σ X).map
        (Block.tube fun _ => Block.lHalf) =
      curveFigureOn (Icc 0 1) (fun h => (1 / 2, y / 2, h)) (fun _ => (1, 0, 0)) σ X := by
  rw [tube_lHalf_eq,
    curveFigureOn_map_planarMap (f := fun _ => y / 2) (by fun_prop) differentiable_fun_id σ X
      (differentiable_const y) differentiable_fun_id]
  · simp
  · intro s _
    simp
  · exact fun s _ => ⟨differentiableAt_const _, .of_forall fun _ => rfl⟩

/-- **The ribbons of the drawing of a coupon beside parallel strands.** -/
theorem mem_figure_id_tensor_coupon_iff (W U V : FreeMonoidalCategory (C × Bool))
    (f : obj U ⟶ obj V) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ ((RibbonDiagramB.id W).tensor (RibbonDiagramB.coupon U V f)).figure.1 ↔
      (∃ j, z ∈ (planarFigure (Icc 0 1) (fun _ => rowY W j / 2) (rowEnd W j)).1) ∨
      (∃ j, z ∈ (planarFigure (Icc 0 (1 / 3)) (legShape false (rowY U j))
        (rowEnd U j)).1) ∨
      ∃ j, z ∈ (planarFigure (Icc (2 / 3) 1) (legShape true (rowY V j))
        (rowEnd V j)).1 := by
  have hW : (boundary W).cylinder.1 = ⋃ j, (curveFigureOn (Icc (0 : ℝ) 1)
      (fun h => (1 / 2, rowY W j, h)) (fun _ => (1, 0, 0)) (outward (rowEnd W j).2)
        (rowEnd W j).1).1 := by
    ext z
    rw [mem_cylinder_boundary_iff, mem_iUnion]
  have hleg : ∀ (top : Bool) (X : FreeMonoidalCategory (C × Bool)),
      (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2).1 = ⋃ j, (curveFigureOn
        (Icc (0 : ℝ) 1) (leg top (rowY X j)) (fun _ => (1, 0, 0)) (outward (rowEnd X j).2)
          (rowEnd X j).1).1 := by
    intro top X
    ext z
    rw [mem_iSup_legFigure_iff, mem_iUnion]
    rfl
  have e : ((RibbonDiagramB.id W).tensor (RibbonDiagramB.coupon U V f)).figure.1 =
      ((boundary W).cylinder.map (Block.tube fun _ => Block.lHalf)).1 ∪
        ((RibbonDiagramB.coupon U V f).figure.map (Block.tube fun _ => Block.rHalf)).1 := rfl
  have ec : (RibbonDiagramB.coupon U V f).figure.1 =
      ((⨆ z ∈ (places U).zip (ends U), legFigure false z.1 z.2).1 ∪
        (⨆ z ∈ (places V).zip (ends V), legFigure true z.1 z.2).1) ∪ ∅ := rfl
  have h1 : ∀ j, _ = _ := fun j =>
    congrArg Prod.fst (map_lHalf_vertical (rowY W j) (outward (rowEnd W j).2) (rowEnd W j).1)
  have h2 : ∀ j, _ = _ := fun j =>
    congrArg Prod.fst (map_rHalf_leg false (rowY U j) (outward (rowEnd U j).2) (rowEnd U j).1)
  have h3 : ∀ j, _ = _ := fun j =>
    congrArg Prod.fst (map_rHalf_leg true (rowY V j) (outward (rowEnd V j).2) (rowEnd V j).1)
  simp only [Figure.map] at h1 h2 h3
  rw [e]
  simp only [Figure.map, hW, ec, union_empty, hleg, image_union, image_iUnion, h1, h2, h3,
    mem_union, mem_iUnion, Bool.false_eq_true, if_false, if_true, planarFigure]

/-- **The square of the drawing of a coupon beside parallel strands.** -/
theorem figure_id_tensor_coupon_snd (W U V : FreeMonoidalCategory (C × Bool))
    (f : obj U ⟶ obj V) :
    ((RibbonDiagramB.id W).tensor (RibbonDiagramB.coupon U V f)).figure.2 =
      {(unitSquare.domRestrict fun q => (1 / 2, 5 / 8 + q.1 / 4, 1 / 3 + q.2 / 3),
        Arrow.mk ((rowIso U).hom ≫ f ≫ (rowIso V).inv))} := by
  have e : ((RibbonDiagramB.id W).tensor (RibbonDiagramB.coupon U V f)).figure.2 =
      (fun w => ((Block.tube fun _ => Block.lHalf) ∘ w.1, w.2)) '' (boundary W).cylinder.2 ∪
      (fun w => ((Block.tube fun _ => Block.rHalf) ∘ w.1, w.2)) ''
        (((⨆ z ∈ (places U).zip (ends U), legFigure false z.1 z.2).2 ∪
          (⨆ z ∈ (places V).zip (ends V), legFigure true z.1 z.2).2) ∪
            {(unitSquare.domRestrict square, Arrow.mk ((rowIso U).hom ≫ f ≫ (rowIso V).inv))}) :=
    rfl
  rw [e, iSup_legFigure_snd, iSup_legFigure_snd]
  simp only [Boundary.cylinder, image_empty, empty_union, union_empty, image_singleton]
  congr 2
  funext q
  simp only [Function.comp_apply, domRestrict_apply, Block.tube, Block.app, Block.rHalf,
    Block.rect, square]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try ring)

end RibbonDiagramB

end
