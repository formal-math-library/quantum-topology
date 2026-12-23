/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.LinkPicture

/-!
# The figure of an expression without coupons

## Main results

* `RibbonDiagramB.figure_snd_eq_empty`: an expression without coupons draws no coupon.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of an expression without coupons has no coupon. -/
theorem figure_snd_eq_empty : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y),
    LinkPicture.NoCoupon f → f.figure.2 = ∅
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, h => by
    simp [figure, Figure.map, figure_snd_eq_empty f h.1, figure_snd_eq_empty g h.2]
  | _, _, .tensor f g, h => by
    simp [figure, Figure.map, figure_snd_eq_empty f h.1, figure_snd_eq_empty g h.2]
  | _, _, .struct _, _ => by
    simp only [figure, Prod.snd_iSup, Boundary.tubeFigure_snd]
    exact iSup₂_eq_bot.2 fun _ _ => rfl
  | _, _, .crossing _ _, _ => by simp [figure, Boundary.braidFigure, Boundary.tubeFigure_snd]
  | _, _, .crossingInv _ _, _ => by simp [figure, Boundary.tubeFigure_snd]
  | _, _, .twist _, _ => by simp [figure, Boundary.tubeFigure_snd]
  | _, _, .twistInv _, _ => by simp [figure, Boundary.tubeFigure_snd]
  | _, _, .cup _, _ => by simp [figure, arcsFigure_point, arcFigure]
  | _, _, .cap _, _ => by simp [figure, arcsFigure_point, arcFigure]

end RibbonDiagramB
