/-
The squares of the figures drawn by expressions in elementary graphs.
-/
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure

/-!
# The squares of drawn figures

Every square of the figure drawn by an expression in elementary graphs lies in the plane of first
coordinate `1 / 2` and is an axis-parallel rectangle there, read from left to right and from
bottom to top.

## Main results

* `RibbonDiagramB.exists_rectangle_of_mem_figure`: the shape of a square of a drawn figure.
* `RibbonDiagramB.fderiv_plaque_of_figure`: in a diagram that draws an expression a coupon goes
  up vertically in the middle plane.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A square of a drawn figure is an upright rectangle in the middle plane.** -/
theorem exists_rectangle_of_mem_figure {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ T.figure.2) :
    ∃ a b c d : ℝ, 0 < b ∧ 0 < d ∧
      ∀ q : unitSquare, w.1 q = (1 / 2, a + b * (q : ℝ × ℝ).1, c + d * (q : ℝ × ℝ).2) := by
  induction T generalizing w with
  | id X => exact hw.elim
  | comp f g ihf ihg =>
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · obtain ⟨a, b, c, d, hb, hd, h⟩ := ihf hw'
      exact ⟨a, b, (level false + c) / 2, d / 2, hb, half_pos hd, fun q => by
        simp only [Function.comp_apply, h q, squeeze]
        exact Prod.ext rfl (Prod.ext rfl (by ring))⟩
    · obtain ⟨a, b, c, d, hb, hd, h⟩ := ihg hw'
      exact ⟨a, b, (level true + c) / 2, d / 2, hb, half_pos hd, fun q => by
        simp only [Function.comp_apply, h q, squeeze]
        exact Prod.ext rfl (Prod.ext rfl (by ring))⟩
  | tensor f g ihf ihg =>
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · obtain ⟨a, b, c, d, hb, hd, h⟩ := ihf hw'
      exact ⟨a / 2, b / 2, c, d, half_pos hb, hd, fun q => by
        simp only [Function.comp_apply, h q, Block.tube, Block.lHalf, Block.app_rect]
        exact Prod.ext (by simp) (Prod.ext (by simp; ring) rfl)⟩
    · obtain ⟨a, b, c, d, hb, hd, h⟩ := ihg hw'
      exact ⟨1 / 2 + a / 2, b / 2, c, d, half_pos hb, hd, fun q => by
        simp only [Function.comp_apply, h q, Block.tube, Block.rHalf, Block.app_rect]
        exact Prod.ext (by simp) (Prod.ext (by simp; ring) rfl)⟩
  | struct s =>
    rw [(isUprightFigure_struct s).1] at hw
    exact hw.elim
  | crossing X Y =>
    rcases hw with ⟨w', hw', -⟩ | ⟨w', hw', -⟩ <;> exact hw'.elim
  | crossingInv X Y =>
    rcases hw with ⟨w', hw', -⟩ | ⟨w', hw', -⟩ <;> exact hw'.elim
  | twist X =>
    obtain ⟨w', hw', -⟩ := hw
    exact hw'.elim
  | twistInv X =>
    obtain ⟨w', hw', -⟩ := hw
    exact hw'.elim
  | cup V =>
    simp [RibbonDiagramB.figure, Boundary.arcsFigure, point, arcFigure] at hw
  | cap V =>
    simp [RibbonDiagramB.figure, Boundary.arcsFigure, point, arcFigure] at hw
  | coupon X Y f =>
    rcases hw with (hw | hw) | hw
    · rw [iSup_legFigure_snd] at hw
      exact hw.elim
    · rw [iSup_legFigure_snd] at hw
      exact hw.elim
    · obtain rfl : w = _ := hw
      exact ⟨1 / 4, 1 / 2, 1 / 3, 1 / 3, by norm_num, by norm_num, fun q => by
        simp only [domRestrict_apply, square]
        exact Prod.ext rfl (Prod.ext (by ring) (by ring))⟩

/-- In a diagram that draws an expression the points of a coupon are in the middle plane, and
the differential of the coupon carries the upward direction of the square upwards vertically. -/
theorem fderiv_plaque_of_figure {X Y : FreeMonoidalCategory (C × Bool)}
    {T : RibbonDiagramB C X Y} {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = T.figure) (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (D.plaque c q).1 = 1 / 2 ∧
      ∃ d : ℝ, 0 < d ∧ fderiv ℝ (D.plaque c) q (0, 1) = (0, 0, d) := by
  obtain ⟨a, b, e, d, -, hd, h⟩ := exists_rectangle_of_mem_figure T
    (w := (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)))
    (by rw [← hD]; exact ⟨c, rfl⟩)
  have heq : EqOn (D.plaque c) (fun p => (1 / 2, a + b * p.1, e + d * p.2)) unitSquare :=
    fun p hp => h ⟨p, hp⟩
  refine ⟨by rw [heq hq], d, hd, ?_⟩
  have hF : HasFDerivAt (fun p : ℝ × ℝ => ((1 / 2 : ℝ), a + b * p.1, e + d * p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.const_mul b).const_add a).prodMk
      ((hasFDerivAt_snd.const_mul d).const_add e))
  rw [Diagram.fderiv_eq_of_eqOn_unitSquare ((D.plaque_contDiff c).differentiable (by simp))
    (by fun_prop) heq hq, hF.fderiv]
  simp

end RibbonDiagramB

end
