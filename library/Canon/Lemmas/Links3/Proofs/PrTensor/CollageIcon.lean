/-
Icons between morphisms of collages of presentable categories.
-/
import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.Published3.CategoryTheory.Icon

/-!
# Icons between morphisms of collages of presentable categories

A collage of presentable categories is a bicategory whose objects are points and whose 1-morphisms
are the cells over two points.  A morphism of collages is a lax functor between these bicategories
that is the identity on points, and the icons between morphisms of collages are the official icons
between these lax functors.

## Main definitions

* `Published3.Links.PresentableCollage.Point B`: the points of the collage `B`, a bicategory.
* `Published3.Links.PresentableCollage.laxFunctor`: the lax functor of a morphism of collages.
* `Published3.Links.PresentableCollage.iconEquiv`: icons between morphisms of collages as official
  icons.

## Main results

* `Published3.Links.PresentableCollage.iconEquiv_id`,
  `Published3.Links.PresentableCollage.iconEquiv_comp`: identities and vertical composites agree.
* `Published3.Links.PresentableCollage.iconEquiv_hcomp`: horizontal composites agree.
-/

universe u

open CategoryTheory Bicategory BraidedDualizability.TensModel

namespace Published3.Links.PresentableCollage

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The points of a collage, as the objects of a bicategory. -/
structure Point (B : Collage k P) where
  /-- The point. -/
  point : P

variable {B B' B'' : Collage k P}

/-- A 1-morphism of the bicategory of a collage: a cell over two points, the first of which is at
most the second. -/
structure PointHom (i j : Point B) where
  /-- The first point is at most the second. -/
  leq : i.point ≤ j.point
  /-- The cell. -/
  cell : B.Cell i.point j.point leq

instance (i j : Point B) : Category.{u} (PointHom i j) where
  Hom X Y := (X.cell ⟶ Y.cell : Type u)
  id X := 𝟙 X.cell
  comp {X Y Z} f g := (show X.cell ⟶ Y.cell from f) ≫ (show Y.cell ⟶ Z.cell from g)
  id_comp {X Y} f := Category.id_comp (show X.cell ⟶ Y.cell from f)
  comp_id {X Y} f := Category.comp_id (show X.cell ⟶ Y.cell from f)
  assoc {X Y Z W} f g h := Category.assoc (show X.cell ⟶ Y.cell from f)
    (show Y.cell ⟶ Z.cell from g) (show Z.cell ⟶ W.cell from h)

/-- The cells over two points as 1-morphisms. -/
def ofCell (i j : Point B) (h : i.point ≤ j.point) : B.Cell i.point j.point h ⥤ PointHom i j where
  obj X := ⟨h, X⟩
  map f := f

/-- A collage is a bicategory. -/
instance : Bicategory.{u, u + 1} (Point B) where
  Hom := PointHom
  id i := ⟨le_rfl, B.unit i.point⟩
  comp X Y := ⟨X.leq.trans Y.leq, B.mul X.leq Y.leq X.cell Y.cell⟩
  homCategory i j := inferInstanceAs (Category (PointHom i j))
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

private theorem inv_eq_inv_comp {C : Type*} [Category* C] {X Y Z : C} (e : X ≅ Y) (e' : Z ≅ Y)
    {f : Z ⟶ X} (h : f ≫ e.hom = e'.hom) : e.inv = e'.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The lax functor of a morphism of collages. -/
def laxFunctor (F : CollageHom B B') : Point B ⥤ᴸ Point B' where
  obj i := ⟨i.point⟩
  map X := ⟨X.leq, (F.app _ _ X.leq).obj X.cell⟩
  map₂ {_ _ X Y} η := (F.app _ _ X.leq).map (show X.cell ⟶ Y.cell from η)
  map₂_id X := (F.app _ _ X.leq).map_id X.cell
  map₂_comp {_ _ X Y Z} η θ := (F.app _ _ X.leq).map_comp (show X.cell ⟶ Y.cell from η)
    (show Y.cell ⟶ Z.cell from θ)
  mapId i := (F.ε i.point).hom
  mapComp X Y := (F.μ X.leq Y.leq X.cell Y.cell).hom
  mapComp_naturality_left η Y := (F.μ_naturality_left _ Y.leq η Y.cell).symm
  mapComp_naturality_right X _ _ η := (F.μ_naturality_right X.leq _ X.cell η).symm
  map₂_associator X Y Z := F.μ_assoc X.leq Y.leq Z.leq X.cell Y.cell Z.cell
  map₂_leftUnitor X := inv_eq_inv_comp ((F.app _ _ X.leq).mapIso (B.lu X.leq X.cell))
    (B'.lu X.leq _) ((Category.assoc _ _ _).trans (F.μ_lu X.leq X.cell))
  map₂_rightUnitor X := inv_eq_inv_comp ((F.app _ _ X.leq).mapIso (B.ru X.leq X.cell))
    (B'.ru X.leq _) ((Category.assoc _ _ _).trans (F.μ_ru X.leq X.cell))

variable {F F' F'' : CollageHom B B'} {G G' : CollageHom B' B''}

/-- **Icons between morphisms of collages** are the official icons between their lax functors. -/
def iconEquiv : F.Icon F' ≃ Icon (laxFunctor F) (laxFunctor F') where
  toFun η :=
    { obj_eq := fun _ => rfl
      app := fun X => (η.app _ _ X.leq).app X.cell
      naturality := fun {_ _ X _} θ => (η.app _ _ X.leq).naturality θ
      mapId_app := fun i => (η.ε_comm i.point).trans (Category.id_comp _).symm
      mapComp_app := fun X Y => (η.μ_comm X.leq Y.leq X.cell Y.cell).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)) }
  invFun α :=
    { app := fun i j h =>
        { app := fun X => α.app (a := ⟨i⟩) (b := ⟨j⟩) ⟨h, X⟩
          naturality := fun X Y f =>
            α.naturality (a := ⟨i⟩) (b := ⟨j⟩) (f := ⟨h, X⟩) (g := ⟨h, Y⟩) f }
      μ_comm := fun {i j l} h h' X Y =>
        (α.mapComp_app (a := ⟨i⟩) (b := ⟨j⟩) (c := ⟨l⟩) ⟨h, X⟩ ⟨h', Y⟩).trans
          ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _))
      ε_comm := fun i => (α.mapId_app ⟨i⟩).trans (Category.id_comp _) }

/-- Identities agree. -/
theorem iconEquiv_id : iconEquiv (𝟙 F) = Icon.refl (laxFunctor F) :=
  rfl

/-- Vertical composites agree. -/
theorem iconEquiv_comp (η : F ⟶ F') (θ : F' ⟶ F'') :
    iconEquiv (η ≫ θ) = (iconEquiv η).trans (iconEquiv θ) := by
  refine Icon.ext ?_
  funext a b X
  exact congrArg ((η.app _ _ X.leq).app X.cell ≫ ·) (Category.comp_id _).symm

/-- The lax functor of a composite. -/
theorem laxFunctor_comp (F : CollageHom B B') (G : CollageHom B' B'') :
    laxFunctor (F.comp G) = (laxFunctor F).comp (laxFunctor G) :=
  rfl

/-- **Horizontal composites** agree. -/
theorem iconEquiv_hcomp (η : F ⟶ F') (θ : G ⟶ G') :
    iconEquiv (CollageHom.hcomp η θ) = (iconEquiv η).hcomp (iconEquiv θ) := by
  refine Icon.ext ?_
  funext a b X
  exact ((θ.app _ _ X.leq).naturality ((η.app _ _ X.leq).app X.cell)).symm.trans
    (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.comp_id _).symm)

end Published3.Links.PresentableCollage
