/-
The value of ribbon diagrams satisfies the conditions on an evaluation.
-/
import Canon.Lemmas.RibbonGraph.Eval.Functor
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCouponCut
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorLeft
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree

/-!
# The value of ribbon diagrams is an evaluation

The value `RibbonGraphB.Diagram.presentedVal` of the ribbon diagrams between centred boundaries,
in a ribbon category, satisfies the conditions `RibbonGraphB.IsCentredEvaluation` on an
evaluation of diagrams. They follow from the properties of the value `RibbonGraphB.Diagram.val`
of the diagrams without annular ribbons:

* the value does not change when a mark is erased (`RibbonGraphB.Diagram.ErasesIn.val_eq`),
  depends only on the figure and is constant along smooth families, which give the invariance
  under isotopies (`RibbonGraphB.Diagram.IsotopicB.presentedVal_eq`);
* the value of a stack is the composite of the values (`RibbonGraphB.Diagram.IsStack.val_eq`);
* the value of the juxtaposition of vertical ribbons with a diagram on their right is the value
  of the diagram whiskered on the left (`RibbonGraphB.Diagram.IsTensor.val_eq_whiskerLeft`);
* the value of a planar diagram of one coupon between two ribbons is the colour of the coupon
  (`RibbonGraphB.Diagram.IsSingleCoupon.arrow_val_eq_coupon_of_planar`).

The diagrams of the conditions on monotone diagrams, crossings, full turns and coupons without
bottom legs have no annular ribbon, and their values have been computed.

* `RibbonGraphB.isCentredEvaluation_presentedVal`: the statement.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

open Boundary

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Diagram

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram of vertical ribbons over a centred boundary is monotone in the plane of the
centres. -/
theorem IsVertical.isMonotone {X : Boundary V} (hX : X.IsCentred) {F : Diagram X X}
    (hF : F.IsVertical) : F.IsMonotone :=
  fun r _ hs => F.upright_of_figure (fun z hz => hX.upright_cylinder z (hF ▸ hz)) r hs

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram of vertical ribbons over a centred boundary has no annular ribbon. -/
theorem IsVertical.annular_eq_false {X : Boundary V} (hX : X.IsCentred) {F : Diagram X X}
    (hF : F.IsVertical) (r : Fin F.graph.ribbons) : F.graph.annular r = false :=
  (hF.isMonotone hX).annular_eq_false r

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram of vertical ribbons has no coupon. -/
theorem IsVertical.coupons_eq_zero {X : Boundary V} {F : Diagram X X} (hF : F.IsVertical) :
    F.graph.coupons = 0 :=
  F.coupons_eq_zero_of_figure (by rw [hF]; rfl)

end Diagram

open RibbonGraphB.Diagram in
/-- **The value of ribbon diagrams is an evaluation.** In a ribbon category, the value
`RibbonGraphB.Diagram.presentedVal` of the ribbon diagrams between centred boundaries satisfies
the conditions on an evaluation of diagrams: it is invariant under isotopies, multiplicative for
stacks and for juxtapositions with vertical ribbons, and has the values of the identities, the
braiding, the twist and the coupons on the elementary diagrams. -/
theorem isCentredEvaluation_presentedVal :
    IsCentredEvaluation θ
      (fun {A B : Boundary V} hA hB (D : Diagram A B) => D.presentedVal hθ hA hB) where
  isotopic {A B} hA hB D D' h := h.presentedVal_eq hθ hA hB
  stack {A B E} hA hB hE F G H hS := hS.presentedVal_eq hθ hA hB hE
  tensorLeft {X A B} hX hA hB h h' F G H hF hT :=
    hT.presentedVal_eq_of_left hθ hA hB h h' (hF.annular_eq_false hX)
      (fun g => (evalObjTensor X A).inv ≫ X.evalObj ◁ g ≫ (evalObjTensor X B).hom)
      fun _ _ hT hH => hT.val_eq_whiskerLeft hθ hF (hT.annular_eq_false_right hH) hX hA hB h h'
  tensorRight {A B X} hA hB hX h h' F G H hF0 hF hG hT := by
    have hG0 := hG.coupons_eq_zero
    have hH0 := hT.coupons_eq_zero hF0 hG0
    have hH := hT.annular_eq_false hF (hG.annular_eq_false hX)
    show H.presentedVal hθ h h' =
      (evalObjTensor A X).inv ≫ F.presentedVal hθ hA hB ▷ X.evalObj ≫ (evalObjTensor B X).hom
    rw [presentedVal_eq_val hθ h h' hH, presentedVal_eq_val hθ hA hB hF,
      val_eq_freeVal hθ hH0, val_eq_freeVal hθ hF0,
      hT.freeVal_eq hθ hF0 hG0 hH0 hA hB hX hX h h' hH,
      (hG.isMonotone hX).freeVal_eq hθ hG0 hX hX rfl, eqToHom_refl, tensorHom_id]
  monotone {A B} hA hB D h h0 hD := by
    have hD' : D.IsMonotone := hD
    show D.presentedVal hθ hA hB = _
    rw [presentedVal_eq_val hθ hA hB hD'.annular_eq_false]
    exact hD'.val_eq hθ h0 hA hB h
  braid P Q X Y d e hP hQ h h' E hE := by
    show E.presentedVal hθ h h' = _
    rw [presentedVal_eq_val hθ h h' (annular_eq_false_of_figure_eq_braidFigure hP hQ hE h h')]
    exact val_eq_of_figure_eq_braidFigure hθ hP hQ hE h h'
  twist P X d hP h E hE := by
    show E.presentedVal hθ h h = _
    rw [presentedVal_eq_val hθ h h (annular_eq_false_of_figure_eq_tubeFigure_fullTurn hP hE h)]
    exact val_eq_of_figure_eq_tubeFigure_fullTurn hθ hP hE h
  coupon {B} hB f := by
    refine ⟨standardCoupon hB f, ?_⟩
    show (standardCoupon hB f).presentedVal hθ isCentred_empty hB = f
    rw [presentedVal_eq_val hθ isCentred_empty hB (standardCoupon_annular hB f)]
    exact val_standardCoupon hB f hθ
  planarCoupon {A B} hA hB D c r r' h2 h1 hr hr' hbot htop hr0 hr1 hD hc := by
    have hS : D.IsSingleCoupon c r r' := ⟨h2, h1, hr, hr', hbot, htop, hr0, hr1⟩
    show Arrow.mk (D.presentedVal hθ hA hB) = _
    rw [presentedVal_eq_val hθ hA hB hS.annular_eq]
    exact hS.arrow_val_eq_coupon_of_planar hθ hA hB hD hc

end RibbonGraphB

end
