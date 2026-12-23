/-
The unit of the tensor product of objects with idempotents.
-/
import Canon.Models.FurtherNotions.IdempotentObject.Tensor

/-!
# The unit of objects with idempotents

The unit of a tensor product, with the identity as idempotent, is a unit for the tensor product of
objects with idempotents.

## Main definitions

* `CategoryTheory.Bicategory.IdempotentObject.tensorUnit U`: the unit with its unitors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.IdempotentObject

variable {B : Type u} [Bicategory.{w, v} B]

/-- An object with the identity idempotent. -/
def whole (I : B) : IdempotentObject B := ⟨I, 𝟙 _, Category.comp_id _⟩

/-- Tensoring on the left with `I`. -/
abbrev tensL (T : B × B ⥤ᵖ B) (I : B) : B ⥤ᵖ B :=
  (CategoryTheory.Bicategory.Prod.sectR I B).toPseudofunctor.comp T

/-- Tensoring on the right with `I`. -/
abbrev tensR (T : B × B ⥤ᵖ B) (I : B) : B ⥤ᵖ B :=
  (CategoryTheory.Bicategory.Prod.sectL B I).toPseudofunctor.comp T

theorem mapEnd_tensL (T : B × B ⥤ᵖ B) (I : B) (X : IdempotentObject B) :
    mapEnd (tensL T I) X.idem = ((tensL (tensor T) (whole I)).obj X).idem :=
  (mapEnd_comp _ _ _).trans
    (congrArg (mapEnd T) ((Category.id_comp _).trans (Category.comp_id _)))

theorem mapEnd_tensR (T : B × B ⥤ᵖ B) (I : B) (X : IdempotentObject B) :
    mapEnd (tensR T I) X.idem = ((tensR (tensor T) (whole I)).obj X).idem :=
  (mapEnd_comp _ _ _).trans
    (congrArg (mapEnd T) ((Category.id_comp _).trans (Category.comp_id _)))

variable {T : B × B ⥤ᵖ B} {I : B}

open StatementNotions.CentralTransformation (appIso)

/-- The left unitor of objects with idempotents. -/
def leftTrans (θ : tensL T I ⟶ Pseudofunctor.id B) :
    tensL (tensor T) (whole I) ⟶ Pseudofunctor.id (IdempotentObject B) where
  app X := ⟨θ.app X.obj, by
    have h := actLeft_mapEnd_app θ X.idem
    rw [mapEnd_tensL, mapEnd_id] at h
    exact h⟩
  naturality f := isoMk (θ.naturality f.1)
  naturality_naturality η := θ.naturality_naturality η
  naturality_id X := θ.naturality_id X.obj
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (f.1 ≫ g.1)).hom ≫ θ.app X.obj ◁ 𝟙 (f.1 ≫ g.1) =
      ((tensL T I).mapComp f.1 g.1).hom ▷ θ.app Z.obj ≫ (α_ _ _ _).hom ≫
        (tensL T I).map f.1 ◁ (θ.naturality g.1).hom ≫ (α_ _ _ _).inv ≫
          (θ.naturality f.1).hom ▷ g.1 ≫ (α_ _ _ _).hom
    exact θ.naturality_comp f.1 g.1

/-- The inverse left unitor of objects with idempotents. -/
def leftInvTrans (θ : Pseudofunctor.id B ⟶ tensL T I) :
    Pseudofunctor.id (IdempotentObject B) ⟶ tensL (tensor T) (whole I) where
  app X := ⟨θ.app X.obj, by
    have h := actLeft_mapEnd_app θ X.idem
    rw [mapEnd_tensL, mapEnd_id] at h
    exact h⟩
  naturality f := isoMk (θ.naturality f.1)
  naturality_naturality η := θ.naturality_naturality η
  naturality_id X := θ.naturality_id X.obj
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (f.1 ≫ g.1)).hom ≫ θ.app X.obj ◁ ((tensL T I).mapComp f.1 g.1).hom =
      𝟙 (f.1 ≫ g.1) ▷ θ.app Z.obj ≫ (α_ _ _ _).hom ≫ f.1 ◁ (θ.naturality g.1).hom ≫
        (α_ _ _ _).inv ≫ (θ.naturality f.1).hom ▷ (tensL T I).map g.1 ≫ (α_ _ _ _).hom
    exact θ.naturality_comp f.1 g.1

/-- The right unitor of objects with idempotents. -/
def rightTrans (θ : tensR T I ⟶ Pseudofunctor.id B) :
    tensR (tensor T) (whole I) ⟶ Pseudofunctor.id (IdempotentObject B) where
  app X := ⟨θ.app X.obj, by
    have h := actLeft_mapEnd_app θ X.idem
    rw [mapEnd_tensR, mapEnd_id] at h
    exact h⟩
  naturality f := isoMk (θ.naturality f.1)
  naturality_naturality η := θ.naturality_naturality η
  naturality_id X := θ.naturality_id X.obj
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (f.1 ≫ g.1)).hom ≫ θ.app X.obj ◁ 𝟙 (f.1 ≫ g.1) =
      ((tensR T I).mapComp f.1 g.1).hom ▷ θ.app Z.obj ≫ (α_ _ _ _).hom ≫
        (tensR T I).map f.1 ◁ (θ.naturality g.1).hom ≫ (α_ _ _ _).inv ≫
          (θ.naturality f.1).hom ▷ g.1 ≫ (α_ _ _ _).hom
    exact θ.naturality_comp f.1 g.1

/-- The inverse right unitor of objects with idempotents. -/
def rightInvTrans (θ : Pseudofunctor.id B ⟶ tensR T I) :
    Pseudofunctor.id (IdempotentObject B) ⟶ tensR (tensor T) (whole I) where
  app X := ⟨θ.app X.obj, by
    have h := actLeft_mapEnd_app θ X.idem
    rw [mapEnd_tensR, mapEnd_id] at h
    exact h⟩
  naturality f := isoMk (θ.naturality f.1)
  naturality_naturality η := θ.naturality_naturality η
  naturality_id X := θ.naturality_id X.obj
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (f.1 ≫ g.1)).hom ≫ θ.app X.obj ◁ ((tensR T I).mapComp f.1 g.1).hom =
      𝟙 (f.1 ≫ g.1) ▷ θ.app Z.obj ≫ (α_ _ _ _).hom ≫ f.1 ◁ (θ.naturality g.1).hom ≫
        (α_ _ _ _).inv ≫ (θ.naturality f.1).hom ▷ (tensR T I).map g.1 ≫ (α_ _ _ _).hom
    exact θ.naturality_comp f.1 g.1

/-- The left unitor equivalence of objects with idempotents. -/
def leftUnitor (e : Bicategory.Equivalence (tensL T I) (Pseudofunctor.id B)) :
    Bicategory.Equivalence (tensL (tensor T) (whole I))
      (Pseudofunctor.id (IdempotentObject B)) :=
  .mkOfAdjointifyCounit (f := leftTrans e.hom) (g := leftInvTrans e.inv)
    (Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e.unit X.obj))
      fun f => e.unit.hom.as.naturality f.1)
    (Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e.counit X.obj))
      fun f => e.counit.hom.as.naturality f.1)

/-- The right unitor equivalence of objects with idempotents. -/
def rightUnitor (e : Bicategory.Equivalence (tensR T I) (Pseudofunctor.id B)) :
    Bicategory.Equivalence (tensR (tensor T) (whole I))
      (Pseudofunctor.id (IdempotentObject B)) :=
  .mkOfAdjointifyCounit (f := rightTrans e.hom) (g := rightInvTrans e.inv)
    (Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e.unit X.obj))
      fun f => e.unit.hom.as.naturality f.1)
    (Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e.counit X.obj))
      fun f => e.counit.hom.as.naturality f.1)

/-- The unit of objects with idempotents. -/
def tensorUnit {S : TensorAssociator B} (U : TensorUnit S) :
    TensorUnit (tensorAssociator S) where
  unit := whole U.unit
  leftUnitor := leftUnitor U.leftUnitor
  rightUnitor := rightUnitor U.rightUnitor

end CategoryTheory.Bicategory.IdempotentObject
