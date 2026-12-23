/-
The drawings of the expressions in elementary graphs have their values.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponValue
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation

/-!
# The values of drawn expressions

In a ribbon category the value `RibbonGraphB.Diagram.presentedVal` of ribbon diagrams takes on
every drawing of an expression in elementary graphs the value of the expression under the functor
of Reshetikhin and Turaev.

* `RibbonDiagramB.hasValue_presentedVal`: the values.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The drawings of an expression have its value**: the value of ribbon diagrams is, on every
drawing of an expression in elementary graphs, the value of the expression, between the
comparisons of the evaluations of the rows with their objects. -/
theorem hasValue_presentedVal (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (V × Bool)} (T : RibbonDiagramB V X Y) :
    HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) T := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have hev := RibbonGraphB.isCentredEvaluation_presentedVal hθ
  induction T with
  | id X => exact hasValue_id hev X
  | comp _ _ ihf ihg => exact ihf.comp hev ihg
  | tensor _ _ ihf ihg => exact ihf.tensor hev ℤ ihg
  | struct s => exact hasValue_struct hev s
  | crossing X Y => exact hasValue_crossing hev ℤ X Y
  | crossingInv X Y => exact hasValue_crossingInv hev ℤ X Y
  | twist X => exact hasValue_twist hev ℤ hθ.1 X
  | twistInv X => exact hasValue_twistInv hev ℤ hθ.1 X
  | cup X => exact hasValue_cup hθ X
  | cap X => exact hasValue_cap hθ X
  | coupon X Y f => exact hasValue_coupon f hθ

end RibbonDiagramB

end
