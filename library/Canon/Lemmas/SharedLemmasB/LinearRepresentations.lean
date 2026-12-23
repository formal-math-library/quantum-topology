/-
Linear representations of linear bicategories as linear pseudofunctors.
-/
import Canon.Bicategory.LinearRepresentation
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable

/-!
# Linear representations as linear pseudofunctors

A `k`-linear representation of a `k`-linear bicategory is a pseudofunctor to categories with
`k`-linear structures on its values. It is the same thing as a `k`-linear pseudofunctor to the
bicategory of `k`-linear categories, `k`-linear functors and natural transformations.

* `SharedLemmasB.LinearRepresentations.linearRepresentationEquiv`
-/

namespace SharedLemmasB.LinearRepresentations

open CategoryTheory Bicategory

universe w v u v' u' uk

section Target

variable {k : Type uk} [CommRing k] (C D : LinearCat.{uk, v', u'} k)

/-- The natural transformations between two `k`-linear functors form an abelian group, and
composition is biadditive. -/
instance preadditiveHom : Preadditive (C ⟶ D) where
  homGroup F G := inferInstanceAs (AddCommGroup (F.functor ⟶ G.functor))
  add_comp F G H α β γ := Preadditive.add_comp F.functor G.functor H.functor α β γ
  comp_add F G H α β γ := Preadditive.comp_add F.functor G.functor H.functor α β γ

/-- The natural transformations between two `k`-linear functors form a `k`-module, and composition
is bilinear. -/
instance linearHom : Linear k (C ⟶ D) where
  homModule F G := inferInstanceAs (Module k (F.functor ⟶ G.functor))
  smul_comp F G H r α β := Linear.smul_comp F.functor G.functor H.functor r α β
  comp_smul F G H α r β := Linear.comp_smul F.functor G.functor H.functor α r β

end Target

variable {k : Type uk} [CommRing k] {A : Type u} [Bicategory.{w, v} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] [BicategoryLinear k A]

/-- The pseudofunctor to `k`-linear categories of a `k`-linear representation. -/
def toLinearCat (Φ : LinearRepresentation.{w, v, u, v', u'} k A) :
    Pseudofunctor A (LinearCat.{uk, v', u'} k) where
  obj a := ⟨Φ.obj a⟩
  map f := ⟨(Φ.map f).toFunctor⟩
  map₂ x := (Φ.map₂ x).toNatTrans
  map₂_id f := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_id f)
  map₂_comp x y := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_comp x y)
  mapId a :=
    { hom := (Φ.mapId a).hom.toNatTrans
      inv := (Φ.mapId a).inv.toNatTrans
      hom_inv_id := congrArg Cat.Hom₂.toNatTrans (Φ.mapId a).hom_inv_id
      inv_hom_id := congrArg Cat.Hom₂.toNatTrans (Φ.mapId a).inv_hom_id }
  mapComp f g :=
    { hom := (Φ.mapComp f g).hom.toNatTrans
      inv := (Φ.mapComp f g).inv.toNatTrans
      hom_inv_id := congrArg Cat.Hom₂.toNatTrans (Φ.mapComp f g).hom_inv_id
      inv_hom_id := congrArg Cat.Hom₂.toNatTrans (Φ.mapComp f g).inv_hom_id }
  map₂_whisker_left f _ _ η := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_associator f g h)
  map₂_left_unitor f := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Cat.Hom₂.toNatTrans (Φ.map₂_right_unitor f)

/-- The pseudofunctor to `k`-linear categories of a `k`-linear representation is `k`-linear. -/
theorem isLinear_toLinearCat (Φ : LinearRepresentation.{w, v, u, v', u'} k A) :
    (toLinearCat Φ).IsLinear k where
  additive _ _ := ⟨fun {_ _ x y} => Φ.map₂_add x y⟩
  linear _ _ := ⟨fun x r => Φ.map₂_smul r x⟩

/-- The `k`-linear representation of a `k`-linear pseudofunctor to `k`-linear categories. -/
def ofLinearCat (F : Pseudofunctor A (LinearCat.{uk, v', u'} k)) (hF : F.IsLinear k) :
    LinearRepresentation.{w, v, u, v', u'} k A where
  obj a := Cat.of (F.obj a).carrier
  map f := (F.map f).functor.toCatHom
  map₂ x := NatTrans.toCatHom₂ (F.map₂ x)
  map₂_id f := congrArg NatTrans.toCatHom₂ (F.map₂_id f)
  map₂_comp x y := congrArg NatTrans.toCatHom₂ (F.map₂_comp x y)
  mapId a := Cat.Hom.isoMk
    { hom := (F.mapId a).hom
      inv := (F.mapId a).inv
      hom_inv_id := (F.mapId a).hom_inv_id
      inv_hom_id := (F.mapId a).inv_hom_id }
  mapComp f g := Cat.Hom.isoMk
    { hom := (F.mapComp f g).hom
      inv := (F.mapComp f g).inv
      hom_inv_id := (F.mapComp f g).hom_inv_id
      inv_hom_id := (F.mapComp f g).inv_hom_id }
  map₂_whisker_left f _ _ η := congrArg NatTrans.toCatHom₂ (F.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg NatTrans.toCatHom₂ (F.map₂_whisker_right η h)
  map₂_associator f g h := congrArg NatTrans.toCatHom₂ (F.map₂_associator f g h)
  map₂_left_unitor f := congrArg NatTrans.toCatHom₂ (F.map₂_left_unitor f)
  map₂_right_unitor f := congrArg NatTrans.toCatHom₂ (F.map₂_right_unitor f)
  preadditive a := (F.obj a).preadditive
  linear a := (F.obj a).linear
  map_additive f := (F.map f).additive
  map_linear f := (F.map f).linear
  map₂_add {a b _ _} x y := (hF.additive a b).map_add (f := x) (g := y)
  map₂_smul {a b _ _} r x := (hF.linear a b).map_smul x r

/-- **The `k`-linear representations of a `k`-linear bicategory are the `k`-linear pseudofunctors
to the bicategory of `k`-linear categories.** -/
def linearRepresentationEquiv :
    LinearRepresentation.{w, v, u, v', u'} k A ≃
      {F : Pseudofunctor A (LinearCat.{uk, v', u'} k) // F.IsLinear k} where
  toFun Φ := ⟨toLinearCat Φ, isLinear_toLinearCat Φ⟩
  invFun F := ofLinearCat F.1 F.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representation and its pseudofunctor have the same categories, the same functors and the
same natural transformations. -/
theorem linearRepresentationEquiv_spec (Φ : LinearRepresentation.{w, v, u, v', u'} k A) :
    (∀ a, Cat.of ((linearRepresentationEquiv Φ).1.obj a).carrier = Φ.obj a) ∧
      (∀ {a b : A} (f : a ⟶ b),
        ((linearRepresentationEquiv Φ).1.map f).functor = (Φ.map f).toFunctor) ∧
      ∀ {a b : A} {f g : a ⟶ b} (x : f ⟶ g),
        (linearRepresentationEquiv Φ).1.map₂ x = (Φ.map₂ x).toNatTrans :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end SharedLemmasB.LinearRepresentations
