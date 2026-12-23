import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageBundled
import Canon.Published3.TensorCat.HomBimodule

/-!
# The bicategory of a collage

The proof that the Morita 3-category of tensor categories exists uses collages `Canon.Collage`. A
collage is a bicategory: its objects are the points and its 1-morphisms are the cells over two
points. The bimodule category `Canon.Collage.bimoduleCategory` of the cells over two points is the
official one of the 1-morphisms between two objects of this bicategory.

## Main definitions

* `Published3.Links.CollagePoint B`: the points of the collage `B`, a bicategory.
* `Published3.Links.CollagePoint.ofCell`: the cells over two points as 1-morphisms.

## Main results

* `Published3.Links.CollagePoint.bijective_ofCell`: these are all 1-morphisms.
* `Published3.Links.CollagePoint.leftAction_agreement`,
  `Published3.Links.CollagePoint.rightAction_agreement`: the actions agree.
* `Published3.Links.CollagePoint.bimoduleCategory_agreement`: the middle associators agree.
-/

universe w

namespace Published3.Links

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {P : Type} [Preorder P]

/-- The points of a collage, as the objects of a bicategory. -/
structure CollagePoint (B : Canon.Collage k P) where
  /-- The point. -/
  point : P

namespace CollagePoint

variable {B : Canon.Collage k P}

/-- A 1-morphism of the bicategory of a collage: a cell over two points, the first of which is at
most the second. -/
structure Hom (i j : CollagePoint B) where
  /-- The first point is at most the second. -/
  leq : i.point ≤ j.point
  /-- The cell. -/
  cell : B.Cell i.point j.point leq

instance (i j : CollagePoint B) : Category.{w} (Hom i j) where
  Hom X Y := (X.cell ⟶ Y.cell : Type w)
  id X := 𝟙 X.cell
  comp {X Y Z} f g := (show X.cell ⟶ Y.cell from f) ≫ (show Y.cell ⟶ Z.cell from g)
  id_comp {X Y} f := Category.id_comp (show X.cell ⟶ Y.cell from f)
  comp_id {X Y} f := Category.comp_id (show X.cell ⟶ Y.cell from f)
  assoc {X Y Z W} f g h := Category.assoc (show X.cell ⟶ Y.cell from f)
    (show Y.cell ⟶ Z.cell from g) (show Z.cell ⟶ W.cell from h)

/-- The cells over two points as 1-morphisms. -/
def ofCell (i j : CollagePoint B) (h : i.point ≤ j.point) :
    B.Cell i.point j.point h ⥤ Hom i j where
  obj X := ⟨h, X⟩
  map f := f

/-- A collage is a bicategory. -/
instance : Bicategory.{w, w} (CollagePoint B) where
  Hom := Hom
  id i := ⟨le_rfl, B.unit i.point⟩
  comp X Y := ⟨X.leq.trans Y.leq, B.mul X.leq Y.leq X.cell Y.cell⟩
  homCategory i j := inferInstanceAs (Category (Hom i j))
  whiskerLeft X Y _ η := B.mulLeft X.leq Y.leq X.cell η
  whiskerRight {_ _ _ X _} η Y := B.mulRight X.leq Y.leq η Y.cell
  associator X Y Z := (ofCell _ _ _).mapIso (B.assoc X.leq Y.leq Z.leq X.cell Y.cell Z.cell)
  leftUnitor X := (ofCell _ _ _).mapIso (B.lu X.leq X.cell)
  rightUnitor X := (ofCell _ _ _).mapIso (B.ru X.leq X.cell)
  whiskerLeft_id X Y := ((B.comp X.leq Y.leq).obj X.cell).map_id Y.cell
  whiskerLeft_comp X Y _ _ η θ := ((B.comp X.leq Y.leq).obj X.cell).map_comp η θ
  id_whiskerLeft {_ _ X Y} η :=
    ((B.lu Y.leq Y.cell).eq_comp_inv.2 (B.lu_naturality X.leq η)).trans (Category.assoc _ _ _)
  comp_whiskerLeft X Y Z Z' η :=
    ((B.assoc X.leq Y.leq Z.leq X.cell Y.cell Z'.cell).eq_comp_inv.2
      (B.assoc_naturality_right X.leq Y.leq Z.leq X.cell Y.cell η)).trans (Category.assoc _ _ _)
  id_whiskerRight X Y :=
    congrArg (fun f => NatTrans.app f Y.cell) ((B.comp X.leq Y.leq).map_id X.cell)
  comp_whiskerRight {_ _ _ X _ _} η θ Y :=
    congrArg (fun f => NatTrans.app f Y.cell) ((B.comp X.leq Y.leq).map_comp η θ)
  whiskerRight_id {_ _ X Y} η :=
    ((B.ru Y.leq Y.cell).eq_comp_inv.2 (B.ru_naturality X.leq η)).trans (Category.assoc _ _ _)
  whiskerRight_comp {_ _ _ _ X _} η Y Z :=
    (B.assoc X.leq Y.leq Z.leq X.cell Y.cell Z.cell).eq_inv_comp.2
      (B.assoc_naturality_left X.leq Y.leq Z.leq η Y.cell Z.cell).symm
  whisker_assoc X Y Y' η Z :=
    ((B.assoc X.leq Y.leq Z.leq X.cell Y'.cell Z.cell).eq_comp_inv.2
      (B.assoc_naturality_middle X.leq Y.leq Z.leq X.cell η Z.cell)).trans (Category.assoc _ _ _)
  whisker_exchange {_ _ _ X _ Y _} η θ := B.exchange X.leq Y.leq η θ
  pentagon X Y Z W := B.pentagon X.leq Y.leq Z.leq W.leq X.cell Y.cell Z.cell W.cell
  triangle X Y := B.triangle X.leq Y.leq X.cell Y.cell

variable (i j : CollagePoint B) (h : i.point ≤ j.point)

/-- The cells over two points are the 1-morphisms between them: `ofCell` is an isomorphism of
categories. -/
theorem bijective_ofCell : Function.Bijective (ofCell i j h).obj ∧
    ∀ X Y, Function.Bijective fun f : X ⟶ Y => (ofCell i j h).map f :=
  ⟨⟨fun _ _ e => by cases e; rfl, fun X => ⟨X.cell, rfl⟩⟩, fun _ _ => Function.bijective_id⟩

attribute [local instance] Canon.Collage.monoidal Canon.Collage.leftAction
  Canon.Collage.rightAction homLeftAction homRightAction

/-- The left action on the cells over two points is the official left action on the 1-morphisms
between them: the actions of objects and arrows agree, the associators and the unitors. -/
theorem leftAction_agreement :
    (∀ {x x' : B.Cell i.point i.point le_rfl} (f : x ⟶ x') {m m' : B.Cell i.point j.point h}
      (g : m ⟶ m'), (ofCell i j h).map (f ⊙ₗₘ g) =
        (homLeftAction i j).actionHom ((ofCell i i le_rfl).map f) ((ofCell i j h).map g)) ∧
    (∀ (x x' : B.Cell i.point i.point le_rfl) (m : B.Cell i.point j.point h),
      (ofCell i j h).mapIso (αₗ x x' m) = (homLeftAction i j).actionAssocIso
        ((ofCell i i le_rfl).obj x) ((ofCell i i le_rfl).obj x') ((ofCell i j h).obj m)) ∧
    ∀ m : B.Cell i.point j.point h, (ofCell i j h).mapIso (λₗ[B.Cell i.point i.point le_rfl] m) =
      (homLeftAction i j).actionUnitIso ((ofCell i j h).obj m) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- The right action on the cells over two points is the official right action on the 1-morphisms
between them: the actions of objects and arrows agree, the associators and the unitors. -/
theorem rightAction_agreement :
    (∀ {m m' : B.Cell i.point j.point h} (g : m ⟶ m') {y y' : B.Cell j.point j.point le_rfl}
      (f : y ⟶ y'), (ofCell i j h).map (g ⊙ᵣₘ f) =
        (homRightAction i j).actionHom ((ofCell i j h).map g) ((ofCell j j le_rfl).map f)) ∧
    (∀ (m : B.Cell i.point j.point h) (y y' : B.Cell j.point j.point le_rfl),
      (ofCell i j h).mapIso (αᵣ m y y') = (homRightAction i j).actionAssocIso
        ((ofCell i j h).obj m) ((ofCell j j le_rfl).obj y) ((ofCell j j le_rfl).obj y')) ∧
    ∀ m : B.Cell i.point j.point h, (ofCell i j h).mapIso (ρᵣ[B.Cell j.point j.point le_rfl] m) =
      (homRightAction i j).actionUnitIso ((ofCell i j h).obj m) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- **The bimodule category of the cells over two points.** It is the official bimodule category of
the 1-morphisms between the two points: the actions agree by `leftAction_agreement` and
`rightAction_agreement`, and so do the middle associators. -/
theorem bimoduleCategory_agreement (x : B.Cell i.point i.point le_rfl)
    (m : B.Cell i.point j.point h) (y : B.Cell j.point j.point le_rfl) :
    (ofCell i j h).mapIso ((B.bimoduleCategory i.point j.point h).middle x m y) =
      (homBimodule i j).middleAssocIso ((ofCell i i le_rfl).obj x) ((ofCell i j h).obj m)
        ((ofCell j j le_rfl).obj y) :=
  rfl

end CollagePoint

end Published3.Links
