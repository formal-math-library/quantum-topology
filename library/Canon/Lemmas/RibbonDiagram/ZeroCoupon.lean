/-
An expression in elementary graphs with a coupon coloured by zero has the value zero.
-/
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.Eval
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Coupons coloured by zero

In a preadditive monoidal category with biadditive tensor product, the functor of Reshetikhin
and Turaev sends an expression to zero as soon as one square of its drawing is coloured by a
zero morphism.

## Main results

* `RibbonDiagramB.eval_eq_zero_of_mem_figure_snd`: the value is zero.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The colour of a morphism that is equal as an arrow to a zero morphism is zero. -/
theorem eq_zero_of_arrow_mk_eq_zero [Preadditive C] {S T P Q : C} {f : S ⟶ T}
    (h : Arrow.mk f = Arrow.mk (0 : P ⟶ Q)) : f = 0 := by
  obtain rfl : S = P := congrArg (fun φ : Arrow C => φ.left) h
  obtain rfl : T = Q := congrArg (fun φ : Arrow C => φ.right) h
  exact Arrow.mk_injective _ _ h

variable [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- **An expression whose drawing has a square coloured by zero has the value zero.** -/
theorem eval_eq_zero_of_mem_figure_snd (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ D.figure.2) {P Q : C}
    (h : w.2 = Arrow.mk (0 : P ⟶ Q)) : eval θ D = 0 := by
  induction D generalizing w with
  | id X => exact hw.elim
  | comp f g ihf ihg =>
    rcases hw with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [eval_comp, ihf ha h, Limits.zero_comp]
    · rw [eval_comp, ihg ha h, Limits.comp_zero]
  | tensor f g ihf ihg =>
    rcases hw with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact (eval_tensor θ f g).trans (by rw [ihf ha h]; exact MonoidalPreadditive.zero_tensor _)
    · exact (eval_tensor θ f g).trans (by rw [ihg ha h]; exact MonoidalPreadditive.tensor_zero _)
  | @struct X Y s =>
    have hw' : w ∈ (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).2 := hw
    simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, Boundary.tubeFigure_snd,
      mem_empty_iff_false, exists_const_iff, and_false] at hw'
  | crossing X Y => simp [RibbonDiagramB.figure, Boundary.braidFigure,
      Boundary.tubeFigure_snd] at hw
  | crossingInv X Y => simp [RibbonDiagramB.figure, Boundary.tubeFigure_snd] at hw
  | twist X => simp [RibbonDiagramB.figure, Boundary.tubeFigure_snd] at hw
  | twistInv X => simp [RibbonDiagramB.figure, Boundary.tubeFigure_snd] at hw
  | cup V => simp [RibbonDiagramB.figure, arcsFigure_point, arcFigure] at hw
  | cap V => simp [RibbonDiagramB.figure, arcsFigure_point, arcFigure] at hw
  | coupon X Y f =>
    rcases hw with (hw | hw) | hw
    · exact ((iSup_legFigure_snd false X).le hw).elim
    · exact ((iSup_legFigure_snd true Y).le hw).elim
    · rw [mem_singleton_iff] at hw
      rw [hw] at h
      have e := eq_zero_of_arrow_mk_eq_zero h
      rw [eval_coupon]
      have : (rowIso X).inv ≫ ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫ (rowIso Y).hom = 0 := by
        rw [e, Limits.zero_comp, Limits.comp_zero]
      simpa using this

end RibbonDiagramB

end
