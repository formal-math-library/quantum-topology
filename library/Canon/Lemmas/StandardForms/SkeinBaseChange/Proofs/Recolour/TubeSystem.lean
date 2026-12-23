/-
Coordinate boxes at the coupons and along the ribbons of a ribbon graph, which agree where they
meet.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StraightThrough
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Systems of tubes of loose data

The data of a ribbon graph are coherent when every ribbon leaves the top base of a coupon and
enters the bottom base of a coupon. Coherent data have a system of tubes when there are a box at
every coupon, in which the coupon and its legs are drawn by a standard expression, and a box along
every ribbon, in which the ribbon runs straight and which agrees near its two faces with strips
of the boxes of the two coupons, by translations in the height.

Such systems serve to change the colours of all ribbons at once: a relation in the box of a
ribbon changes its colour between two little coupons, and these little coupons lie in the boxes
of the coupons as drawn there by elementary expressions.

## Main definitions

* `StandardForms.SkeinBaseChange.IsCoherent`: every ribbon runs from a top base to a bottom base.
* `StandardForms.SkeinBaseChange.standardCoupon`: the standard expression of a coupon with
  straight legs below and above.
* `StandardForms.SkeinBaseChange.standardPoints`: its coloured points, continued into the collars.
* `StandardForms.SkeinBaseChange.stripMap`: the strip of one leg of a box.
* `StandardForms.SkeinBaseChange.TubeSystem`: a system of tubes.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u}

/-- The place of the entry `i` of a row of `n` entries that is bracketed to the right. -/
def listPlace : ℕ → ℕ → Block
  | 0, _ => Block.one
  | 1, _ => Block.one
  | _ + 2, 0 => Block.lHalf.comp Block.one
  | n + 2, i + 1 => Block.rHalf.comp (listPlace (n + 1) i)

/-- The strip of the leg `i` among `n` in a box, moved up by `d`: the height is translated and the
second coordinate is squeezed by `prof` and then carried into the place of the leg. -/
def stripMap (prof : ℝ → ℝ) (n i : ℕ) (d : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, ((listPlace n i).app (1 / 2, prof p.2.1)).2, p.2.2 + d)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every ribbon of the data leaves the top base of a coupon by one end and enters the bottom
base of a coupon by the other end. -/
def IsCoherent (S : Shape C) : Prop :=
  ∀ r, ∃ e c c', (r, e) ∈ S.graph.legs c true ∧ (r, !e) ∈ S.graph.legs c' false

/-- The signed colour of a leg: the colour of its ribbon, with the sign `+` when the ribbon points
upwards there. -/
def legLetter (S : Shape C) (top : Bool) (b : Fin S.graph.ribbons × Bool) : C × Bool :=
  (S.colouring.ribbon b.1, S.graph.upward b !top)

/-- The row of the legs of a base, bracketed to the right. -/
def legsRow (S : Shape C) (c : Fin S.graph.coupons) (top : Bool) :
    FreeMonoidalCategory (C × Bool) :=
  listRow ((S.graph.legs c top).map (legLetter S top))

/-- The object of the row of the legs of a base is the object of the base. -/
theorem obj_legsRow (S : Shape C) (c : Fin S.graph.coupons) (top : Bool) :
    RibbonDiagramB.obj (legsRow S c top) = S.graph.baseColour S.colouring.ribbon c top := by
  refine (obj_listRow _).trans (congrArg tensorList ?_)
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, legLetter, RibbonGraphB.legColour]
  cases S.graph.upward b !top <;> rfl

/-- The morphism of a coupon, between the rows of its legs. -/
def legsMorphism (S : Shape C) (c : Fin S.graph.coupons) :
    RibbonDiagramB.obj (legsRow S c false) ⟶ RibbonDiagramB.obj (legsRow S c true) :=
  eqToHom (obj_legsRow S c false) ≫ S.colouring.coupon c ≫ eqToHom (obj_legsRow S c true).symm

/-- The standard expression of a coupon: straight legs in the lowest quarter of the cube and in
the upper half, the coupon between. -/
def standardCoupon {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : RibbonDiagramB C X Y :=
  ((RibbonDiagramB.id X).comp (RibbonDiagramB.coupon X Y f)).comp
    ((RibbonDiagramB.id Y).comp (RibbonDiagramB.id Y))

/-- The square of the standard expression of a coupon. -/
def standardSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  RibbonGraphB.squeeze false (RibbonGraphB.squeeze true (RibbonDiagramB.square q))

/-- The coloured points of the standard expression of a coupon of the data, with the vertical
lines that continue them below and above the cube. -/
def standardPoints (S : Shape C) (c : Fin S.graph.coupons) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  (standardCoupon (legsMorphism S c)).figure.1 ∪
    ({z ∈ (boundary (legsRow S c false)).column | z.1.2.2 ≤ 0} ∪
      {z ∈ (boundary (legsRow S c true)).column | 1 ≤ z.1.2.2})

/-- **A system of tubes** of coherent data `S` in the open set `N`.

* `box c` is a box at the coupon `c`: the coloured points of `S` in the collared box are those of
  the standard expression, and the square of `c` is the standard square.
* `tube r` is a box along the ribbon `r`, straight through which the data run, over the colour of
  the ribbon with the sign of its leg at a top base.
* Near its lower face a tube is the strip of the top leg of the ribbon in the box of that coupon,
  moved up by `3/4`, and near its upper face the strip of the bottom leg, moved down by `3/4`.
  Otherwise the collared boxes are disjoint.
* Every coloured point lies in one of these boxes. -/
structure TubeSystem (S : Shape C) (N : Set (ℝ × ℝ × ℝ)) where
  /-- The boxes at the coupons. -/
  box : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The boxes along the ribbons. -/
  tube : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The height of the collars. -/
  collar : ℝ
  /-- The squeeze of the second coordinate inside a strip. -/
  prof : ℝ → ℝ
  collar_pos : 0 < collar
  collar_le : collar ≤ 1 / 64
  prof_strictMono : StrictMono prof
  prof_contDiff : ContDiff ℝ ∞ prof
  prof_eq : ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), prof y = y
  prof_mem : ∀ y ∈ Icc (0 : ℝ) 1, prof y ∈ Ioo (0 : ℝ) 1
  isBoxes_box : IsBoxes box
  isBoxes_tube : IsBoxes tube
  injOn_box : ∀ c, InjOn (box c) (collaredCube collar)
  injOn_tube : ∀ r, InjOn (tube r) (collaredCube collar)
  disjoint_box : Pairwise fun c c' =>
    Disjoint (box c '' collaredCube collar) (box c' '' collaredCube collar)
  disjoint_tube : Pairwise fun r r' =>
    Disjoint (tube r '' collaredCube collar) (tube r' '' collaredCube collar)
  range_box : ∀ c, range (box c) ⊆ N
  range_tube : ∀ r, range (tube r) ⊆ N
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, S.plaque c q = box c (standardSquare q)
  points_box : ∀ c, {z ∈ (shapeFigure S).1 | z.1 ∈ box c '' collaredCube collar} =
    (fun z => (box c z.1, fderiv ℝ (box c) z.1 z.2.1, fderiv ℝ (box c) z.1 z.2.2.1, z.2.2.2)) ''
      {z ∈ standardPoints S c | z.1 ∈ collaredCube collar}
  straight : ∀ r e c, (r, e) ∈ S.graph.legs c true →
    IsStraightThrough (tube r) (boundary (.of (legLetter S true (r, e)))) collar (shapeFigure S)
  lower : ∀ c (i : Fin (S.graph.legs c true).length), ∀ p ∈ collaredCube collar,
    p.2.2 ≤ 1 / 4 + collar →
      tube ((S.graph.legs c true).get i).1 p =
        box c (stripMap prof (S.graph.legs c true).length i (3 / 4) p)
  upper : ∀ c (i : Fin (S.graph.legs c false).length), ∀ p ∈ collaredCube collar,
    3 / 4 - collar ≤ p.2.2 →
      tube ((S.graph.legs c false).get i).1 p =
        box c (stripMap prof (S.graph.legs c false).length i (-(3 / 4)) p)
  meet : ∀ r c, ∀ p ∈ collaredCube collar, ∀ p' ∈ collaredCube collar, tube r p = box c p' →
    (∃ e, ∃ i : Fin (S.graph.legs c true).length, (S.graph.legs c true).get i = (r, e) ∧
      p.2.2 ≤ 1 / 4 + collar) ∨
    (∃ e, ∃ i : Fin (S.graph.legs c false).length, (S.graph.legs c false).get i = (r, e) ∧
      3 / 4 - collar ≤ p.2.2)
  cover : ∀ z ∈ (shapeFigure S).1,
    (∃ c, z.1 ∈ box c '' Icc 0 1) ∨ ∃ r, z.1 ∈ tube r '' Icc 0 1

end StandardForms.SkeinBaseChange

end
