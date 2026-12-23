/-
Icons between morphisms of collages.
-/
import Canon.Lemmas.Links3.Proofs.TensorMorita.CollageBicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageIcon
import Canon.Published3.CategoryTheory.Icon

/-!
# Icons between morphisms of collages

A collage is a bicategory whose objects are points.  A morphism of collages is a lax functor between
these bicategories that is the identity on points, and the icons between morphisms of collages are
the official icons between these lax functors, with the same horizontal composition.

## Main definitions

* `Published3.Links.CollageIcon.laxFunctor`: the lax functor of a morphism of collages.
* `Published3.Links.CollageIcon.iconEquiv`: icons between morphisms of collages as official icons.

## Main results

* `Published3.Links.CollageIcon.iconEquiv_id`, `Published3.Links.CollageIcon.iconEquiv_comp`:
  identities and vertical composites agree.
* `Published3.Links.CollageIcon.iconEquiv_hcomp`: horizontal composites agree.
-/

universe w

open CategoryTheory Bicategory

namespace Published3.Links.CollageIcon

private theorem inv_eq_inv_comp {C : Type*} [Category* C] {X Y Z : C} (e : X ≅ Y) (e' : Z ≅ Y)
    {f : Z ⟶ X} (h : f ≫ e.hom = e'.hom) : e.inv = e'.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' B'' : Canon.Collage k P}

/-- The lax functor of a morphism of collages. -/
def laxFunctor (F : Canon.CollageHom B B') : CollagePoint B ⥤ᴸ CollagePoint B' where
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

variable {F F' F'' : Canon.CollageHom B B'} {G G' : Canon.CollageHom B' B''}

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
theorem laxFunctor_comp (F : Canon.CollageHom B B') (G : Canon.CollageHom B' B'') :
    laxFunctor (F.comp G) = (laxFunctor F).comp (laxFunctor G) :=
  rfl

/-- **Horizontal composites** agree. -/
theorem iconEquiv_hcomp (η : F ⟶ F') (θ : G ⟶ G') :
    iconEquiv (Canon.CollageHom.hcomp η θ) = (iconEquiv η).hcomp (iconEquiv θ) := by
  refine Icon.ext ?_
  funext a b X
  exact ((θ.app _ _ X.leq).naturality ((η.app _ _ X.leq).app X.cell)).symm.trans
    (congrArg₂ (· ≫ ·) (Category.comp_id _).symm (Category.comp_id _).symm)

end Published3.Links.CollageIcon
