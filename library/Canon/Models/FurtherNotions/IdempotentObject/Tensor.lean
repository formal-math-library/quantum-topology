/-
The tensor product of objects with idempotents.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.StatementNotions.CentralTransformation
import Canon.Models.FurtherNotions.IdempotentObject.Basic

/-!
# The tensor product of objects with idempotents

A tensor product with an associator on a bicategory `B` gives one on the objects of `B` with
idempotents: the idempotent of `X ⊗ Y` is the tensor product of those of `X` and `Y`.  All
structure 2-morphisms are those of `B`, and the associators intertwine as they are natural.

## Main definitions

* `CategoryTheory.Bicategory.IdempotentObject.tensor T`: the tensor product.
* `CategoryTheory.Bicategory.IdempotentObject.tensorAssociator S`: with its associator.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.IdempotentObject

variable {B : Type u} [Bicategory.{w, v} B]

/-- The pair of objects under a pair of objects with idempotents. -/
abbrev base₂ (X : IdempotentObject B × IdempotentObject B) : B × B := (X.1.obj, X.2.obj)

variable {X Y : IdempotentObject B × IdempotentObject B}

/-- The 1-morphism under a 1-morphism of pairs. -/
abbrev hom₂ (f : X ⟶ Y) : base₂ X ⟶ base₂ Y := f.1.1 ×ₘ f.2.1

/-- The 2-morphism under a 2-morphism of pairs. -/
abbrev cell₂ {f g : X ⟶ Y} (η : f ⟶ g) : hom₂ f ⟶ hom₂ g := η.1 ×ₘ η.2

variable (T : B × B ⥤ᵖ B)

/-- The tensor product of objects with idempotents. -/
def tensor : IdempotentObject B × IdempotentObject B ⥤ᵖ IdempotentObject B where
  obj X := ⟨T.obj (base₂ X), mapEnd T (a := base₂ X) (X.1.idem ×ₘ X.2.idem), by
    rw [← mapEnd_mul]
    exact congrArg (mapEnd T) (Prod.ext X.1.idem_comp X.2.idem_comp)⟩
  map f := ⟨T.map (hom₂ f), by
    rw [← map₂_actLeft, ← map₂_actRight]
    exact congrArg T.map₂ (Prod.ext f.1.2 f.2.2)⟩
  map₂ η := T.map₂ (cell₂ η)
  map₂_id f := T.map₂_id (hom₂ f)
  map₂_comp η θ := T.map₂_comp (cell₂ η) (cell₂ θ)
  mapId X := isoMk (T.mapId (base₂ X))
  mapComp f g := isoMk (T.mapComp (hom₂ f) (hom₂ g))
  map₂_whisker_left f _ _ η := T.map₂_whisker_left (hom₂ f) (cell₂ η)
  map₂_whisker_right η h := T.map₂_whisker_right (cell₂ η) (hom₂ h)
  map₂_associator f g h := T.map₂_associator (hom₂ f) (hom₂ g) (hom₂ h)
  map₂_left_unitor f := T.map₂_left_unitor (hom₂ f)
  map₂_right_unitor f := T.map₂_right_unitor (hom₂ f)

/-- The triple of objects under a triple of objects with idempotents. -/
abbrev base₃ (X : (IdempotentObject B × IdempotentObject B) × IdempotentObject B) :
    (B × B) × B := (base₂ X.1, X.2.obj)

section

variable {X Y : (IdempotentObject B × IdempotentObject B) × IdempotentObject B}

/-- The 1-morphism under a 1-morphism of triples. -/
abbrev hom₃ (f : X ⟶ Y) : base₃ X ⟶ base₃ Y := hom₂ f.1 ×ₘ f.2.1

/-- The 2-morphism under a 2-morphism of triples. -/
abbrev cell₃ {f g : X ⟶ Y} (η : f ⟶ g) : hom₃ f ⟶ hom₃ g := cell₂ η.1 ×ₘ η.2

variable (X) in
/-- The idempotents of a triple. -/
abbrev idem₃ : 𝟙 (base₃ X) ⟶ 𝟙 (base₃ X) := (X.1.1.idem ×ₘ X.1.2.idem) ×ₘ X.2.idem

variable (X) in
theorem mapEnd_tensorLeftAssoc : mapEnd (tensorLeftAssoc T) (idem₃ X) =
    ((tensorLeftAssoc (tensor T)).obj X).idem := by
  refine (mapEnd_comp _ _ _).trans (congrArg (mapEnd T) (Prod.ext rfl ?_))
  exact mapEnd_id _

variable (X) in
theorem mapEnd_tensorRightAssoc : mapEnd (tensorRightAssoc T) (idem₃ X) =
    ((tensorRightAssoc (tensor T)).obj X).idem := by
  have h : mapEnd (CategoryTheory.Bicategory.Prod.reassoc B B B).toPseudofunctor (idem₃ X) =
      X.1.1.idem ×ₘ (X.1.2.idem ×ₘ X.2.idem) := (Category.id_comp _).trans (Category.comp_id _)
  refine (mapEnd_comp _ _ _).trans ((congrArg _ h).trans ((mapEnd_comp _ _ _).trans ?_))
  exact congrArg (mapEnd T) (Prod.ext (mapEnd_id _) rfl)

end

variable {T}

open StatementNotions.CentralTransformation (appIso)

/-- The associator of objects with idempotents. -/
def assocTrans (θ : tensorLeftAssoc T ⟶ tensorRightAssoc T) :
    tensorLeftAssoc (tensor T) ⟶ tensorRightAssoc (tensor T) where
  app X := ⟨θ.app (base₃ X), by
    have h := actLeft_mapEnd_app θ (idem₃ X)
    rw [mapEnd_tensorLeftAssoc, mapEnd_tensorRightAssoc] at h
    exact h⟩
  naturality f := isoMk (θ.naturality (hom₃ f))
  naturality_naturality η := θ.naturality_naturality (cell₃ η)
  naturality_id X := θ.naturality_id (base₃ X)
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (hom₃ f ≫ hom₃ g)).hom ≫ θ.app (base₃ X) ◁
      ((tensorRightAssoc T).mapComp (hom₃ f) (hom₃ g)).hom =
      ((tensorLeftAssoc T).mapComp (hom₃ f) (hom₃ g)).hom ▷ θ.app (base₃ Z) ≫ (α_ _ _ _).hom ≫
        (tensorLeftAssoc T).map (hom₃ f) ◁ (θ.naturality (hom₃ g)).hom ≫
        (α_ _ _ _).inv ≫ (θ.naturality (hom₃ f)).hom ▷ (tensorRightAssoc T).map (hom₃ g) ≫
          (α_ _ _ _).hom
    exact θ.naturality_comp (hom₃ f) (hom₃ g)

/-- The inverse associator of objects with idempotents. -/
def assocInvTrans (θ : tensorRightAssoc T ⟶ tensorLeftAssoc T) :
    tensorRightAssoc (tensor T) ⟶ tensorLeftAssoc (tensor T) where
  app X := ⟨θ.app (base₃ X), by
    have h := actLeft_mapEnd_app θ (idem₃ X)
    rw [mapEnd_tensorLeftAssoc, mapEnd_tensorRightAssoc] at h
    exact h⟩
  naturality f := isoMk (θ.naturality (hom₃ f))
  naturality_naturality η := θ.naturality_naturality (cell₃ η)
  naturality_id X := θ.naturality_id (base₃ X)
  naturality_comp {X Y Z} f g := by
    change (θ.naturality (hom₃ f ≫ hom₃ g)).hom ≫ θ.app (base₃ X) ◁
      ((tensorLeftAssoc T).mapComp (hom₃ f) (hom₃ g)).hom =
      ((tensorRightAssoc T).mapComp (hom₃ f) (hom₃ g)).hom ▷ θ.app (base₃ Z) ≫ (α_ _ _ _).hom ≫
        (tensorRightAssoc T).map (hom₃ f) ◁ (θ.naturality (hom₃ g)).hom ≫
        (α_ _ _ _).inv ≫ (θ.naturality (hom₃ f)).hom ▷ (tensorLeftAssoc T).map (hom₃ g) ≫
          (α_ _ _ _).hom
    exact θ.naturality_comp (hom₃ f) (hom₃ g)

/-- The unit of the associator of objects with idempotents. -/
def assocUnit {θ : tensorLeftAssoc T ⟶ tensorRightAssoc T}
    {θ' : tensorRightAssoc T ⟶ tensorLeftAssoc T} (e : 𝟙 _ ≅ θ ≫ θ') :
    𝟙 _ ≅ assocTrans θ ≫ assocInvTrans θ' :=
  Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e (base₃ X)))
    fun f => e.hom.as.naturality (hom₃ f)

/-- The counit of the associator of objects with idempotents. -/
def assocCounit {θ : tensorLeftAssoc T ⟶ tensorRightAssoc T}
    {θ' : tensorRightAssoc T ⟶ tensorLeftAssoc T} (e : θ' ≫ θ ≅ 𝟙 _) :
    assocInvTrans θ' ≫ assocTrans θ ≅ 𝟙 _ :=
  Pseudofunctor.StrongTrans.isoMk (fun X => isoMk (appIso e (base₃ X)))
    fun f => e.hom.as.naturality (hom₃ f)

/-- The tensor product of objects with idempotents, with its associator. -/
def tensorAssociator (S : TensorAssociator B) : TensorAssociator (IdempotentObject B) where
  tensor := tensor S.tensor
  associator := .mkOfAdjointifyCounit (assocUnit S.associator.unit)
    (assocCounit S.associator.counit)

end CategoryTheory.Bicategory.IdempotentObject
