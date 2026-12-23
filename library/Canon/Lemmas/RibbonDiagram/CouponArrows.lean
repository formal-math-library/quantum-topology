import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.RibbonDiagram.Figure

/-!
# The colours of the coupons of a drawn diagram

A diagram of a coloured ribbon graph (`RibbonDiagramB`) is drawn in the cube by
`RibbonDiagramB.figure`.  The squares of the figure are the coupons of the expression, and the
morphisms that colour them are the colours of the coupons, composed with the rebracketings of
their rows.

* `RibbonGraphB.Figure.arrows T`: the set of the morphisms that colour the squares of a figure.
* `RibbonDiagramB.couponArrows T`: the set of the colours of the coupons of an expression, by
  recursion.
* `RibbonDiagramB.arrows_figure`: the two agree.
-/

universe v u

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The morphisms that colour the squares of a figure. -/
def Figure.arrows (T : Figure C) : Set (Arrow C) :=
  (fun w => w.2) '' T.2

/-- A figure without squares has no colour of a square. -/
theorem Figure.arrows_eq_empty {T : Figure C} (h : T.2 = ∅) : T.arrows = ∅ := by
  rw [Figure.arrows, h, image_empty]

/-- Moving a figure by a map of space keeps the colours of its squares. -/
theorem Figure.arrows_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    (T.map h).arrows = T.arrows := by
  rw [Figure.arrows, Figure.arrows, Figure.map, image_image]

/-- The colours of the squares of a union of two figures. -/
theorem Figure.arrows_sup (T U : Figure C) : (T ⊔ U).arrows = T.arrows ∪ U.arrows := by
  rw [Figure.arrows, Figure.arrows, Figure.arrows, ← image_union]
  rfl

/-- The colours of the squares of a union of a family of figures. -/
theorem Figure.arrows_iSup {ι : Sort*} (f : ι → Figure C) :
    (⨆ i, f i).arrows = ⋃ i, (f i).arrows := by
  rw [Figure.arrows, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]
  rfl

/-- The empty figure has no colour of a square. -/
theorem Figure.arrows_bot : (⊥ : Figure C).arrows = ∅ :=
  Figure.arrows_eq_empty rfl

/-- The figure of vertical ribbons has no square. -/
theorem Boundary.arrows_cylinder (A : Boundary C) : A.cylinder.arrows = ∅ :=
  Figure.arrows_eq_empty rfl

/-- The figure of ribbons carried along a path of blocks has no square. -/
theorem Boundary.arrows_tubeFigure (A : Boundary C) (P : ℝ → Block) :
    (A.tubeFigure P).arrows = ∅ := by
  rw [Boundary.tubeFigure, Figure.arrows_map, Boundary.arrows_cylinder]

/-- The figure of a braiding has no square. -/
theorem Boundary.arrows_braidFigure (A B : Boundary C) : (A.braidFigure B).arrows = ∅ := by
  rw [Boundary.braidFigure, Figure.arrows_sup, Boundary.arrows_tubeFigure,
    Boundary.arrows_tubeFigure, union_empty]

/-- The figure of the arcs over a boundary has no square. -/
theorem Boundary.arrows_arcsFigure (top : Bool) (c : ℝ) (A : Boundary C) :
    (Boundary.arcsFigure top c A).arrows = ∅ := by
  simp only [Boundary.arcsFigure, Figure.arrows_iSup, iUnion_eq_empty]
  intro a _
  exact Figure.arrows_eq_empty rfl

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the coupons of a diagram, as they colour the squares of its figure: the
coupon `coupon X Y f` contributes the morphism `f` composed with the rebracketings of the rows
`X` and `Y`, and the other elementary graphs contribute nothing. -/
def couponArrows : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Set (Arrow C)
  | _, _, RibbonDiagramB.comp f g => couponArrows f ∪ couponArrows g
  | _, _, RibbonDiagramB.tensor f g => couponArrows f ∪ couponArrows g
  | X, Y, RibbonDiagramB.coupon _ _ f => {Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)}
  | _, _, RibbonDiagramB.id _ => ∅
  | _, _, RibbonDiagramB.struct _ => ∅
  | _, _, RibbonDiagramB.crossing _ _ => ∅
  | _, _, RibbonDiagramB.crossingInv _ _ => ∅
  | _, _, RibbonDiagramB.twist _ => ∅
  | _, _, RibbonDiagramB.twistInv _ => ∅
  | _, _, RibbonDiagramB.cup _ => ∅
  | _, _, RibbonDiagramB.cap _ => ∅

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of a leg of a coupon has no square. -/
theorem arrows_legFigure (top : Bool) (m : Block) (a : C × Bool) :
    (legFigure top m a).arrows = ∅ :=
  Figure.arrows_eq_empty rfl

/-- The morphisms that colour the squares of the figure of a diagram are the colours of its
coupons. -/
theorem arrows_figure : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y),
    (figure T).arrows = couponArrows T
  | _, _, RibbonDiagramB.comp f g => by
    rw [figure, couponArrows, Figure.arrows_sup, Figure.arrows_map, Figure.arrows_map,
      arrows_figure f, arrows_figure g]
  | _, _, RibbonDiagramB.tensor f g => by
    rw [figure, couponArrows, Figure.arrows_sup, Figure.arrows_map, Figure.arrows_map,
      arrows_figure f, arrows_figure g]
  | X, Y, RibbonDiagramB.coupon _ _ f => by
    simp only [figure, couponArrows, Figure.arrows_sup, Figure.arrows_iSup, arrows_legFigure,
      iUnion_empty, empty_union]
    simp [Figure.arrows]
  | _, _, RibbonDiagramB.id X => by
    rw [figure, couponArrows, Boundary.arrows_cylinder]
  | _, _, RibbonDiagramB.struct _ => by
    simp only [figure, couponArrows, Figure.arrows_iSup, Boundary.arrows_tubeFigure,
      iUnion_empty]
  | _, _, RibbonDiagramB.crossing X Y => by
    rw [figure, couponArrows, Boundary.arrows_braidFigure]
  | _, _, RibbonDiagramB.crossingInv X Y => by
    rw [figure, couponArrows, Figure.arrows_sup, Boundary.arrows_tubeFigure,
      Boundary.arrows_tubeFigure, union_empty]
  | _, _, RibbonDiagramB.twist X => by
    rw [figure, couponArrows, Boundary.arrows_tubeFigure]
  | _, _, RibbonDiagramB.twistInv X => by
    rw [figure, couponArrows, Boundary.arrows_tubeFigure]
  | _, _, RibbonDiagramB.cup V => by
    rw [figure, couponArrows, Boundary.arrows_arcsFigure]
  | _, _, RibbonDiagramB.cap V => by
    rw [figure, couponArrows, Boundary.arrows_arcsFigure]

end RibbonDiagramB

end
