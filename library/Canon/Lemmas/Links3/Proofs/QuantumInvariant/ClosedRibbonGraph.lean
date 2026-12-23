/-
Closed coloured ribbon graphs as sliced diagrams and as expressions in elementary graphs.
-/
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.CuttingPresentation
import Canon.RibbonDiagram.GraphCat

/-!
# Diagrams of closed coloured ribbon graphs

A closed ribbon graph coloured by a ribbon category is presented by a sliced diagram,
`Canon.ClosedRibbonGraphDiagram`, and by an expression in elementary graphs, `RibbonDiagramB`, from
the empty row to itself.  A sliced diagram is read as an expression slice by slice.  Up to isotopy
this is a bijection, which respects stacking, and both presentations have the same
Reshetikhin–Turaev value.

## Main results

* `Published3.Links.ClosedRibbonGraph.equivalent_iff_isotopicB`: sliced diagrams are isotopic
  exactly when their expressions are.
* `Published3.Links.ClosedRibbonGraph.classEquiv`: the bijection of isotopy classes.
* `Published3.Links.ClosedRibbonGraph.eval_expression`: the values agree.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published3.Links.ClosedRibbonGraph

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge RibbonDiagramB
open Canon.RenormalizedInvariant (couponColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The expression in elementary graphs of a closed sliced diagram. -/
abbrev expression (L : ClosedRibbonGraphDiagram C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  wordExpression L.slices L.isPath

/-- A closed sliced diagram is in the class of its expression. -/
theorem sliced_expression (L : ClosedRibbonGraphDiagram C) :
    sliced (expression L) = homMk (X := 𝟙_ _) (Y := 𝟙_ _) L :=
  (CuttingPresentation.homMk_eq_sliced_wordExpression L).symm

/-- **Closed sliced diagrams are isotopic exactly when their expressions are.** -/
theorem equivalent_iff_isotopicB (L L' : ClosedRibbonGraphDiagram C) :
    SlicedTangle.Equivalent L L' ↔ IsotopicB (expression L) (expression L') := by
  rw [← SharedLemmasB.sliced_eq_iff, sliced_expression, sliced_expression]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- Every closed expression is isotopic to that of a sliced diagram. -/
theorem exists_isotopicB_expression
    (M : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ L : ClosedRibbonGraphDiagram C, IsotopicB (expression L) M := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep (sliced M)
  exact ⟨L, SharedLemmasB.sliced_eq_iff.1 ((sliced_expression L).trans hL)⟩

/-- **The isotopy classes of closed sliced diagrams are those of closed expressions.** -/
def classEquiv : Quotient (isotopySetoid (Coupon := CouponColour C) [] []) ≃
    GraphCat.Hom (C := C) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  Equiv.ofBijective
    (Quotient.lift (fun L => GraphCat.Hom.mk (expression L)) fun L L' h =>
      GraphCat.Hom.sound ((equivalent_iff_isotopicB L L').1 h)) <| by
    constructor
    · rintro ⟨L⟩ ⟨L'⟩ h
      exact Quotient.sound ((equivalent_iff_isotopicB L L').2 (Quotient.exact h))
    · rintro ⟨M⟩
      obtain ⟨L, hL⟩ := exists_isotopicB_expression M
      exact ⟨Quotient.mk _ L, GraphCat.Hom.sound hL⟩

/-- The class of a sliced diagram goes to the class of its expression. -/
theorem classEquiv_mk (L : ClosedRibbonGraphDiagram C) :
    classEquiv (Quotient.mk _ L) = GraphCat.Hom.mk (expression L) :=
  rfl

/-- Stacking of sliced diagrams goes to stacking of expressions. -/
theorem expression_comp (L L' : ClosedRibbonGraphDiagram C) :
    IsotopicB (expression (L.comp L')) ((expression L).comp (expression L')) :=
  SharedLemmasB.sliced_eq_iff.1 ((sliced_expression (L.comp L')).trans
    (congrArg₂ (· ≫ ·) (sliced_expression L) (sliced_expression L')).symm)

/-- **The Reshetikhin–Turaev values agree.** -/
theorem eval_expression (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom) (L : ClosedRibbonGraphDiagram C) :
    RibbonDiagramB.eval θ (expression L) = SlicedTangle.eval _root_.id couponColour L := by
  have h := evaluation_map_sliced θ hθ (expression L)
  rw [sliced_expression] at h
  exact ((Category.id_comp _).symm.trans h.symm).trans (Category.comp_id _)

end Published3.Links.ClosedRibbonGraph
