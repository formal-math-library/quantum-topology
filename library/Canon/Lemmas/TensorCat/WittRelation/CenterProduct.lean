/-
Pairs of objects of two Drinfeld centres in the centre of a Deligne product.
-/
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension
import Canon.Lemmas.TensorCat.WittRelation.PushHalfBraiding
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.ProdBraided

/-!
# Drinfeld centres of the factors of a Deligne product

Let a monoidal functor `T : A × B ⥤ E` exhibit `E` as a Deligne product.  A pair of objects of the
Drinfeld centres of `A` and `B` gives the object `T (x, y)` of `E` with the half-braiding that at
`T (u, v)` is the image of the pair of half-braidings, and is extended to all objects by
naturality.

* `TensorCat.DrinfeldCenter.pairFunctor hT`: the functor `Z(A) × Z(B) ⥤ Z(E)` so defined;
* `TensorCat.DrinfeldCenter.pairFunctorMonoidal hT`: its monoidal structure, that of `T`;
* `TensorCat.DrinfeldCenter.isProdBraided_pairFunctor`: it is braided for the product braiding;
* `TensorCat.DrinfeldCenter.pairFunctor_map_add_left` and its companions: it is bilinear on
  morphisms.
-/

noncomputable section

universe w v u₁ u₂ u₃

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v} B] [MonoidalCategory B]

/-- The componentwise half-braiding of a pair of objects of two centres. -/
def prodHalfBraiding (X : DrinfeldCenter A) (Y : DrinfeldCenter B) :
    HalfBraiding (C := A × B) ((forget A).obj X, (forget B).obj Y) where
  β U := (halfBraiding X U.1).prod (halfBraiding Y U.2)
  monoidal U U' := Prod.ext (halfBraiding_tensor X U.1 U'.1) (halfBraiding_tensor Y U.2 U'.2)
  naturality f := Prod.ext (halfBraiding_naturality X f.1) (halfBraiding_naturality Y f.2)

variable {k : Type w} [Field k] [Preadditive A] [Linear k A] [Preadditive B] [Linear k B]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] {T : A × B ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)

/-- The natural isomorphism `T (x, y) ⊗ - ≅ - ⊗ T (x, y)` of a pair of central objects. -/
def pairBraiding (X : DrinfeldCenter A) (Y : DrinfeldCenter B) :
    tensorLeft (T.obj ((forget A).obj X, (forget B).obj Y)) ≅
      tensorRight (T.obj ((forget A).obj X, (forget B).obj Y)) :=
  IsDeligneProduct.extendIso _ _ hT (pushHalfBraiding T (prodHalfBraiding X Y))
    (fun f => pushHalfBraiding_naturality T (prodHalfBraiding X Y) f)

/-- At an object `T p` the natural isomorphism is the image of the pair of half-braidings. -/
theorem pairBraiding_app_obj (X : DrinfeldCenter A) (Y : DrinfeldCenter B) (p : A × B) :
    (pairBraiding hT X Y).hom.app (T.obj p) =
      (pushHalfBraiding T (prodHalfBraiding X Y) p).hom :=
  IsDeligneProduct.extend_app_obj (tensorLeft (T.obj ((forget A).obj X, (forget B).obj Y)))
    (tensorRight (T.obj ((forget A).obj X, (forget B).obj Y))) (fun p => (pushHalfBraiding T (prodHalfBraiding X Y) p).hom) hT
    (fun f => pushHalfBraiding_naturality T (prodHalfBraiding X Y) f) p

/-- The natural isomorphism is natural. -/
theorem pairBraiding_naturality (X : DrinfeldCenter A) (Y : DrinfeldCenter B) {Z Z' : E}
    (f : Z ⟶ Z') :
    T.obj ((forget A).obj X, (forget B).obj Y) ◁ f ≫ (pairBraiding hT X Y).hom.app Z' =
      (pairBraiding hT X Y).hom.app Z ≫ f ▷ T.obj ((forget A).obj X, (forget B).obj Y) :=
  (pairBraiding hT X Y).hom.naturality f

/-- The natural isomorphism is compatible with tensor products at two objects of the image. -/
theorem pairBraiding_tensor_obj (X : DrinfeldCenter A) (Y : DrinfeldCenter B) (p q : A × B) :
    (pairBraiding hT X Y).hom.app (T.obj p ⊗ T.obj q) =
      (α_ _ _ _).inv ≫ (pairBraiding hT X Y).hom.app (T.obj p) ▷ T.obj q ≫ (α_ _ _ _).hom ≫
        T.obj p ◁ (pairBraiding hT X Y).hom.app (T.obj q) ≫ (α_ _ _ _).inv := by
  rw [pairBraiding_app_obj, pairBraiding_app_obj, ← pushHalfBraiding_monoidal,
    ← pairBraiding_app_obj hT, reassoc_of% (pairBraiding_naturality hT X Y (μ T p q)),
    ← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight]
  exact (Category.comp_id _).symm

omit [Preadditive E] [MonoidalPreadditive E] in
/-- The composite of two values of a natural family `S ⊗ - ⟶ - ⊗ S` is natural in both. -/
theorem hexagonComposite_naturality {S : E} (θ : ∀ Z : E, S ⊗ Z ⟶ Z ⊗ S)
    (hθ : ∀ {Z Z' : E} (f : Z ⟶ Z'), S ◁ f ≫ θ Z' = θ Z ≫ f ▷ S) {Z Z' W W' : E} (f : Z ⟶ Z')
    (g : W ⟶ W') :
    S ◁ (f ⊗ₘ g) ≫ (α_ _ _ _).inv ≫ θ Z' ▷ W' ≫ (α_ _ _ _).hom ≫ Z' ◁ θ W' ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ θ Z ▷ W ≫ (α_ _ _ _).hom ≫ Z ◁ θ W ≫ (α_ _ _ _).inv) ≫
        (f ⊗ₘ g) ▷ S := by
  have h1 : (S ◁ f) ▷ W' ≫ θ Z' ▷ W' = θ Z ▷ W' ≫ f ▷ S ▷ W' := by
    rw [← comp_whiskerRight, hθ, comp_whiskerRight]
  have h2 : Z ◁ (S ◁ g) ≫ Z ◁ θ W' = Z ◁ θ W ≫ Z ◁ (g ▷ S) := by
    rw [← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp]
  rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, reassoc_of% h1,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, reassoc_of% h2,
    associator_inv_naturality_middle_assoc]

/-- The natural isomorphism of a pair is compatible with all tensor products. -/
theorem pairBraiding_tensor (X : DrinfeldCenter A) (Y : DrinfeldCenter B) (Z W : E) :
    (pairBraiding hT X Y).hom.app (Z ⊗ W) =
      (α_ _ _ _).inv ≫ (pairBraiding hT X Y).hom.app Z ▷ W ≫ (α_ _ _ _).hom ≫
        Z ◁ (pairBraiding hT X Y).hom.app W ≫ (α_ _ _ _).inv := by
  obtain ⟨n, U, V, p, i, h⟩ := hT.exists_sum_comp_eq_id Z
  obtain ⟨m, U', V', p', i', h'⟩ := hT.exists_sum_comp_eq_id W
  let S := T.obj ((forget A).obj X, (forget B).obj Y)
  have hid : 𝟙 (S ⊗ Z ⊗ W) = ∑ a, ∑ b, S ◁ (p a ⊗ₘ p' b) ≫ S ◁ (i a ⊗ₘ i' b) := by
    rw [← MonoidalCategory.whiskerLeft_id, ← id_tensorHom_id, ← h, ← h', sum_tensor]
    simp only [tensor_sum, whiskerLeft_sum, tensorHom_comp_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp]
  have key : ∀ f g : S ⊗ Z ⊗ W ⟶ (Z ⊗ W) ⊗ S,
      (∀ a b, S ◁ (i a ⊗ₘ i' b) ≫ f = S ◁ (i a ⊗ₘ i' b) ≫ g) → f = g := by
    intro f g hfg
    rw [← Category.id_comp f, ← Category.id_comp g, hid]
    simp only [Preadditive.sum_comp, Category.assoc, hfg]
  refine key _ _ fun a b => ?_
  rw [pairBraiding_naturality, pairBraiding_tensor_obj,
    hexagonComposite_naturality _ (pairBraiding_naturality hT X Y)]

/-- An object of the centre of a Deligne product from a pair of central objects. -/
def pairObj (X : DrinfeldCenter A) (Y : DrinfeldCenter B) : DrinfeldCenter E :=
  mk (T.obj ((forget A).obj X, (forget B).obj Y))
    { β := fun Z => (pairBraiding hT X Y).app Z
      monoidal := pairBraiding_tensor hT X Y
      naturality := pairBraiding_naturality hT X Y }

/-- The half-braiding of a pair at an object `T p`. -/
theorem halfBraiding_pairObj_obj (X : DrinfeldCenter A) (Y : DrinfeldCenter B) (p : A × B) :
    (halfBraiding (pairObj hT X Y) (T.obj p)).hom =
      (pushHalfBraiding T (prodHalfBraiding X Y) p).hom :=
  pairBraiding_app_obj hT X Y p

omit [MonoidalCategory A] [MonoidalCategory B] [T.Monoidal] in
include hT in
/-- A morphism of `E` commutes with two half-braidings as soon as it does so at the objects
`T p`. -/
theorem comm_of_forall_obj {Z Z' : DrinfeldCenter E}
    {f : (forget E).obj Z ⟶ (forget E).obj Z'}
    (h : ∀ p : A × B, f ▷ T.obj p ≫ (halfBraiding Z' (T.obj p)).hom =
      (halfBraiding Z (T.obj p)).hom ≫ T.obj p ◁ f) (U : E) :
    f ▷ U ≫ (halfBraiding Z' U).hom = (halfBraiding Z U).hom ≫ U ◁ f := by
  let θ : tensorLeft ((forget E).obj Z) ⟶ tensorRight ((forget E).obj Z') :=
    { app := fun U => f ▷ U ≫ (halfBraiding Z' U).hom
      naturality := fun U V g => by
        change (forget E).obj Z ◁ g ≫ f ▷ V ≫ _ = (f ▷ U ≫ _) ≫ g ▷ (forget E).obj Z'
        rw [whisker_exchange_assoc, halfBraiding_naturality, Category.assoc] }
  let θ' : tensorLeft ((forget E).obj Z) ⟶ tensorRight ((forget E).obj Z') :=
    { app := fun U => (halfBraiding Z U).hom ≫ U ◁ f
      naturality := fun U V g => by
        change (forget E).obj Z ◁ g ≫ _ ≫ V ◁ f = (_ ≫ U ◁ f) ≫ g ▷ (forget E).obj Z'
        rw [halfBraiding_naturality_assoc, ← whisker_exchange, Category.assoc] }
  exact congrArg (fun t : _ ⟶ _ => NatTrans.app t U)
    (hT.app_ext _ _ (θ := θ) (θ' := θ') h)

/-- Pairs of objects of the two centres in the centre of a Deligne product. -/
def pairFunctor : DrinfeldCenter A × DrinfeldCenter B ⥤ DrinfeldCenter E where
  obj p := pairObj hT p.1 p.2
  map {p q} f := homMk (T.map (Prod.mkHom ((forget A).map f.1) ((forget B).map f.2)))
    (comm_of_forall_obj hT (Z := pairObj hT p.1 p.2) (Z' := pairObj hT q.1 q.2) fun U => by
      rw [halfBraiding_pairObj_obj, halfBraiding_pairObj_obj]
      exact pushHalfBraiding_comm T _ _
        (Prod.ext (halfBraiding_comm f.1 U.1) (halfBraiding_comm f.2 U.2)))
  map_id p := hom_ext (T.map_id _)
  map_comp {p q r} f g := hom_ext (T.map_comp (Prod.mkHom ((forget A).map f.1) ((forget B).map f.2))
    (Prod.mkHom ((forget A).map g.1) ((forget B).map g.2)))

/-- The morphism `ε T` commutes with the half-braidings of the unit and of the unit pair. -/
def pairUnitHom : 𝟙_ (DrinfeldCenter E) ⟶ (pairFunctor hT).obj (𝟙_ _) :=
  homMk (ε T) (comm_of_forall_obj hT (Z := 𝟙_ (DrinfeldCenter E))
    (Z' := pairObj hT (𝟙_ (DrinfeldCenter A)) (𝟙_ (DrinfeldCenter B))) fun U => by
      rw [halfBraiding_pairObj_obj, halfBraiding_unit]
      exact pushHalfBraiding_unit T
        (prodHalfBraiding (𝟙_ (DrinfeldCenter A)) (𝟙_ (DrinfeldCenter B))) U rfl)

/-- The tensorator of `T` commutes with the half-braidings. -/
def pairTensorHom (p q : DrinfeldCenter A × DrinfeldCenter B) :
    (pairFunctor hT).obj p ⊗ (pairFunctor hT).obj q ⟶ (pairFunctor hT).obj (p ⊗ q) :=
  homMk (μ T ((forget A).obj p.1, (forget B).obj p.2) ((forget A).obj q.1, (forget B).obj q.2))
    (comm_of_forall_obj hT (Z := pairObj hT p.1 p.2 ⊗ pairObj hT q.1 q.2)
      (Z' := pairObj hT (p.1 ⊗ q.1) (p.2 ⊗ q.2)) fun U => by
      rw [halfBraiding_pairObj_obj, halfBraiding_tensorObj, halfBraiding_pairObj_obj,
        halfBraiding_pairObj_obj]
      exact pushHalfBraiding_tensor T (prodHalfBraiding p.1 p.2) (prodHalfBraiding q.1 q.2)
        (prodHalfBraiding (p.1 ⊗ q.1) (p.2 ⊗ q.2)) U rfl)

instance : IsIso (pairUnitHom hT) :=
  haveI : IsIso ((forget E).map (pairUnitHom hT)) := inferInstanceAs (IsIso (ε T))
  isIso_of_reflects_iso _ (forget E)

instance (p q : DrinfeldCenter A × DrinfeldCenter B) : IsIso (pairTensorHom hT p q) :=
  haveI : IsIso ((forget E).map (pairTensorHom hT p q)) :=
    inferInstanceAs (IsIso (μ T ((forget A).obj p.1, (forget B).obj p.2)
      ((forget A).obj q.1, (forget B).obj q.2)))
  isIso_of_reflects_iso _ (forget E)

/-- The monoidal structure of the pair functor: that of `T`. -/
def pairFunctorCore : (pairFunctor hT).CoreMonoidal where
  εIso := asIso (pairUnitHom hT)
  μIso p q := asIso (pairTensorHom hT p q)
  μIso_hom_natural_left f q := hom_ext (μ_natural_left T
    (Prod.mkHom ((forget A).map f.1) ((forget B).map f.2))
    ((forget A).obj q.1, (forget B).obj q.2))
  μIso_hom_natural_right q f := hom_ext (μ_natural_right T
    ((forget A).obj q.1, (forget B).obj q.2)
    (Prod.mkHom ((forget A).map f.1) ((forget B).map f.2)))
  associativity p q r := hom_ext (Functor.LaxMonoidal.associativity T
    ((forget A).obj p.1, (forget B).obj p.2) ((forget A).obj q.1, (forget B).obj q.2)
    ((forget A).obj r.1, (forget B).obj r.2))
  left_unitality p := hom_ext (Functor.LaxMonoidal.left_unitality T
    ((forget A).obj p.1, (forget B).obj p.2))
  right_unitality p := hom_ext (Functor.LaxMonoidal.right_unitality T
    ((forget A).obj p.1, (forget B).obj p.2))

/-- The pair functor is monoidal. -/
instance pairFunctorMonoidal : (pairFunctor hT).Monoidal :=
  (pairFunctorCore hT).toMonoidal

/-- The pair functor is braided for the product braiding. -/
theorem isProdBraided_pairFunctor : IsProdBraided (pairFunctor hT) := fun X X' Y Y' => hom_ext <| by
  change μ T ((forget A).obj X, (forget B).obj Y) ((forget A).obj X', (forget B).obj Y') ≫
      T.map (Prod.mkHom (halfBraiding X ((forget A).obj X')).hom
        (halfBraiding Y ((forget B).obj Y')).hom) =
    (halfBraiding (pairObj hT X Y) (T.obj ((forget A).obj X', (forget B).obj Y'))).hom ≫
      μ T ((forget A).obj X', (forget B).obj Y') ((forget A).obj X, (forget B).obj Y)
  rw [halfBraiding_pairObj_obj]
  exact (pushHalfBraiding_comp_μ T (prodHalfBraiding X Y) _).symm

section Bilinear

variable [MonoidalPreadditive A] [MonoidalPreadditive B]

omit [MonoidalPreadditive B] in
/-- The pair functor is additive in the first variable. -/
theorem pairFunctor_map_add_left {X X' : DrinfeldCenter A} {Y Y' : DrinfeldCenter B}
    (f f' : X ⟶ X') (g : Y ⟶ Y') :
    (pairFunctor hT).map (Prod.mkHom (f + f') g) =
      (pairFunctor hT).map (Prod.mkHom f g) + (pairFunctor hT).map (Prod.mkHom f' g) :=
  hom_ext (by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((forget A).obj X) ((forget A).obj X') ((forget B).obj Y)
      ((forget B).obj Y')
    exact map_add_left_of_tmul e.toLinearMap he ((forget A).map f) ((forget A).map f') ((forget B).map g))

omit [MonoidalPreadditive A] in
/-- The pair functor is additive in the second variable. -/
theorem pairFunctor_map_add_right {X X' : DrinfeldCenter A} {Y Y' : DrinfeldCenter B}
    (f : X ⟶ X') (g g' : Y ⟶ Y') :
    (pairFunctor hT).map (Prod.mkHom f (g + g')) =
      (pairFunctor hT).map (Prod.mkHom f g) + (pairFunctor hT).map (Prod.mkHom f g') :=
  hom_ext (by
    obtain ⟨e, he⟩ := hT.exists_homEquiv ((forget A).obj X) ((forget A).obj X') ((forget B).obj Y)
      ((forget B).obj Y')
    exact map_add_right_of_tmul e.toLinearMap he ((forget A).map f) ((forget B).map g) ((forget B).map g'))

end Bilinear

end DrinfeldCenter

end TensorCat
