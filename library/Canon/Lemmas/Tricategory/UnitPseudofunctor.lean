/-
Tricategory data with unit objects, with the units recast as pseudofunctors out of the terminal
bicategory.
-/
import Canon.CategoryTheory.Tricategory.Gray
import Canon.Lemmas.Bicategory.CopyPseudofunctor
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal

/-!
# Unit objects as pseudofunctors out of the terminal bicategory

`TricategoryData` records the unit of an object `a` as an object `T.id a` of `T.Hom a a`, and
its unitors as equivalences out of the pseudofunctors `f ↦ T.id a ⊗ f` and `f ↦ f ⊗ T.id b`
built with `Bicategory.Prod.sectR` and `Bicategory.Prod.sectL`. This file recasts the unit as
the constant pseudofunctor `Pseudofunctor.constPt (T.id a)` out of the terminal bicategory,
and the unitors as equivalences, with the same components, out of the composites of the
inclusion `f ↦ (pt, f)`, the product of the unit pseudofunctor with an identity, and the
composition pseudofunctor.

* `TricategoryData.leftUnitorPt`, `TricategoryData.rightUnitorPt`: the unitors of tricategory
  data, out of the composites through the terminal bicategory.
* `Bicategory.DoubleDeloop.tricategoryData ι c e eₗ eᵣ`: tricategory data on a set `ι` of
  objects, all of whose hom-bicategories are the double delooping `B²A` of an abelian group,
  with the tensor homomorphism `tensor c id` of `B²A` as composition.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u u₀

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

namespace TricategoryData

variable (T : TricategoryData.{w, v, u, u₀}) (a b : T.Obj)

/-- The pseudofunctor `f ↦ T.id a ⊗ f` on `T.Hom a b`, as the composite of `f ↦ (pt, f)`, of
the product of the constant pseudofunctor at `T.id a` with the identity, and of the
composition. -/
abbrev idCompPt : T.Hom a b ⥤ᵖ T.Hom a b :=
  (Bicategory.Prod.sectR (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))
      (T.Hom a b)).toPseudofunctor.comp
    (((Pseudofunctor.constPt (T.id a)).prod (Pseudofunctor.id (T.Hom a b))).comp (T.comp a a b))

/-- The unit constraint of `T.idCompPt a b` is that of `f ↦ T.id a ⊗ f`. -/
theorem idCompPt_mapId (f : T.Hom a b) :
    (T.idCompPt a b).mapId f =
      ((Bicategory.Prod.sectR (T.id a) (T.Hom a b)).toPseudofunctor.comp
        (T.comp a a b)).mapId f := by
  ext
  refine (?_ : _ = ((T.comp a a b).mapId (T.id a, f)).hom).trans
    (?_ : ((T.comp a a b).mapId (T.id a, f)).hom = _)
  · show (T.comp a a b).map₂ (𝟙 (𝟙 (T.id a, f))) ≫ (T.comp a a b).map₂ (𝟙 (𝟙 (T.id a, f))) ≫
      ((T.comp a a b).mapId (T.id a, f)).hom = ((T.comp a a b).mapId (T.id a, f)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]
  · show _ = (T.comp a a b).map₂ (𝟙 (𝟙 (T.id a, f))) ≫ ((T.comp a a b).mapId (T.id a, f)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The composition constraint of `T.idCompPt a b` is that of `f ↦ T.id a ⊗ f`. -/
theorem idCompPt_mapComp {f g h : T.Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    (T.idCompPt a b).mapComp x y =
      ((Bicategory.Prod.sectR (T.id a) (T.Hom a b)).toPseudofunctor.comp
        (T.comp a a b)).mapComp x y := by
  ext
  refine Eq.trans (b := (T.comp a a b).map₂
      (𝟙 ((Bicategory.Prod.sectR (T.id a) (T.Hom a b)).map (x ≫ y))) ≫
    (((Bicategory.Prod.sectR (T.id a) (T.Hom a b)).toPseudofunctor.comp
        (T.comp a a b)).mapComp x y).hom) rfl ?_
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The left unitor of tricategory data, as an adjoint equivalence out of `T.idCompPt a b`:
its components and naturality cells are those of `T.leftUnitor a b`. -/
def leftUnitorPt : Bicategory.Equivalence (T.idCompPt a b) (Pseudofunctor.id (T.Hom a b)) :=
  Pseudofunctor.copyEquivalence
    (F := (Bicategory.Prod.sectR (T.id a) (T.Hom a b)).toPseudofunctor.comp (T.comp a a b))
    (mapId' := fun f => (T.idCompPt a b).mapId f)
    (mapComp' := fun x y => (T.idCompPt a b).mapComp x y)
    (T.idCompPt_mapId a b) (T.idCompPt_mapComp a b) (T.leftUnitor a b)

/-- The components of `T.leftUnitorPt a b` are those of the left unitor. -/
theorem leftUnitorPt_hom_app (f : T.Hom a b) : (T.leftUnitorPt a b).hom.app f = T.lApp f :=
  rfl

/-- The naturality cells of `T.leftUnitorPt a b` are those of the left unitor. -/
theorem leftUnitorPt_hom_naturality {f f' : T.Hom a b} (x : f ⟶ f') :
    (T.leftUnitorPt a b).hom.naturality x = T.lNat x :=
  rfl

/-- The pseudofunctor `f ↦ f ⊗ T.id b` on `T.Hom a b`, as the composite of `f ↦ (f, pt)`, of
the product of the identity with the constant pseudofunctor at `T.id b`, and of the
composition. -/
abbrev compIdPt : T.Hom a b ⥤ᵖ T.Hom a b :=
  (Bicategory.Prod.sectL (T.Hom a b)
      (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))).toPseudofunctor.comp
    (((Pseudofunctor.id (T.Hom a b)).prod (Pseudofunctor.constPt (T.id b))).comp (T.comp a b b))

/-- The unit constraint of `T.compIdPt a b` is that of `f ↦ f ⊗ T.id b`. -/
theorem compIdPt_mapId (f : T.Hom a b) :
    (T.compIdPt a b).mapId f =
      ((Bicategory.Prod.sectL (T.Hom a b) (T.id b)).toPseudofunctor.comp
        (T.comp a b b)).mapId f := by
  ext
  refine (?_ : _ = ((T.comp a b b).mapId (f, T.id b)).hom).trans
    (?_ : ((T.comp a b b).mapId (f, T.id b)).hom = _)
  · show (T.comp a b b).map₂ (𝟙 (𝟙 (f, T.id b))) ≫ (T.comp a b b).map₂ (𝟙 (𝟙 (f, T.id b))) ≫
      ((T.comp a b b).mapId (f, T.id b)).hom = ((T.comp a b b).mapId (f, T.id b)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp, Category.id_comp]
  · show _ = (T.comp a b b).map₂ (𝟙 (𝟙 (f, T.id b))) ≫ ((T.comp a b b).mapId (f, T.id b)).hom
    rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The composition constraint of `T.compIdPt a b` is that of `f ↦ f ⊗ T.id b`. -/
theorem compIdPt_mapComp {f g h : T.Hom a b} (x : f ⟶ g) (y : g ⟶ h) :
    (T.compIdPt a b).mapComp x y =
      ((Bicategory.Prod.sectL (T.Hom a b) (T.id b)).toPseudofunctor.comp
        (T.comp a b b)).mapComp x y := by
  ext
  have e : (ρ_ (𝟙 (T.id b))).inv = (λ_ (𝟙 (T.id b))).inv := unitors_inv_equal.symm
  refine Eq.trans (b := (T.comp a b b).map₂
      (𝟙 ((Bicategory.Prod.sectL (T.Hom a b) (T.id b)).map (x ≫ y))) ≫
    (T.comp a b b).map₂ (𝟙 (x ≫ y) ×ₘ (ρ_ (𝟙 (T.id b))).inv) ≫
    ((T.comp a b b).mapComp (x ×ₘ 𝟙 (T.id b)) (y ×ₘ 𝟙 (T.id b))).hom) rfl ?_
  rw [PrelaxFunctor.map₂_id, e]
  exact Category.id_comp _

/-- The right unitor of tricategory data, as an adjoint equivalence out of `T.compIdPt a b`:
its components and naturality cells are those of `T.rightUnitor a b`. -/
def rightUnitorPt : Bicategory.Equivalence (T.compIdPt a b) (Pseudofunctor.id (T.Hom a b)) :=
  Pseudofunctor.copyEquivalence
    (F := (Bicategory.Prod.sectL (T.Hom a b) (T.id b)).toPseudofunctor.comp (T.comp a b b))
    (mapId' := fun f => (T.compIdPt a b).mapId f)
    (mapComp' := fun x y => (T.compIdPt a b).mapComp x y)
    (T.compIdPt_mapId a b) (T.compIdPt_mapComp a b) (T.rightUnitor a b)

/-- The components of `T.rightUnitorPt a b` are those of the right unitor. -/
theorem rightUnitorPt_hom_app (f : T.Hom a b) : (T.rightUnitorPt a b).hom.app f = T.rApp f :=
  rfl

/-- The naturality cells of `T.rightUnitorPt a b` are those of the right unitor. -/
theorem rightUnitorPt_hom_naturality {f f' : T.Hom a b} (x : f ⟶ f') :
    (T.rightUnitorPt a b).hom.naturality x = T.rNat x :=
  rfl

end TricategoryData

namespace Bicategory.DoubleDeloop

variable {A : Type u} [AddCommGroup A]

/-- Tricategory data on a set `ι` of objects with every hom-bicategory the double delooping
`B²A`: the composition is the tensor homomorphism `tensor c id`, whose tensorator is `-c`, the
associator is that of `tensorAssociator c id e`, with naturality cells `0`, and the identities
and unitors are those of `tensorUnit c e eₗ eᵣ`, with naturality cells `-c`. -/
def tricategoryData (ι : Type u₀) (c e eₗ eᵣ : A) : TricategoryData where
  Obj := ι
  Hom _ _ := DoubleDeloop A
  comp _ _ _ := tensor c (AddMonoidHom.id A)
  id _ := (tensorUnit c e eₗ eᵣ).unit
  associator _ _ _ _ := (tensorAssociator c (AddMonoidHom.id A) (fun _ => rfl) e).associator
  leftUnitor _ _ := (tensorUnit c e eₗ eᵣ).leftUnitor
  rightUnitor _ _ := (tensorUnit c e eₗ eᵣ).rightUnitor

end Bicategory.DoubleDeloop

end CategoryTheory

