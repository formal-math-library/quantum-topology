/-
A choice of universal pairings and the tensor product of module functors.
-/
import Canon.Lemmas.TensorCat.Suspension.Points

/-!
# Chosen products of module categories

For a braided `A` a choice of a universal pairing `(x, y) ↦ x ⊠ y` for every two module categories
gives, by universality, the product of two module functors and of two module transformations.

## Main definitions

* `TensorCat.Suspension.Products`: a choice of universal pairings, `Products.pure` the values.
* `TensorCat.Suspension.Products.tensorHom`, `TensorCat.Suspension.Products.tensorHom₂`: the
  products of module functors and of module transformations.
* `TensorCat.Suspension.Products.boxMap`: `(F ⊠ G) (x ⊠ y) ≅ F x ⊠ G y`.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

set_option linter.checkUnivs false in
variable (k A) in
/-- A choice of a universal pairing for every two module categories. -/
structure Products where
  /-- The products. -/
  obj (X Y : SemisimpleModuleCat.{v, u} k A) : SemisimpleModuleCat.{v, u} k A
  /-- The pairings into them. -/
  pairing (X Y : SemisimpleModuleCat.{v, u} k A) : Pairing X Y (obj X Y)
  isUniversal (X Y : SemisimpleModuleCat.{v, u} k A) : (pairing X Y).IsUniversal

namespace Products

variable (P : Products.{w, v, u} k A) {X X' X'' Y Y' Y'' T : SemisimpleModuleCat.{v, u} k A}

/-- The object `x ⊠ y`. -/
def pure (x : X.carrier) (y : Y.carrier) : (P.obj X Y).carrier :=
  (P.pairing X Y).functor.obj (x, y)

/-- The morphism `f ⊠ g`. -/
def pureHom {x x' : X.carrier} {y y' : Y.carrier} (f : x ⟶ x') (g : y ⟶ y') :
    P.pure x y ⟶ P.pure x' y' :=
  (P.pairing X Y).functor.map (X := (x, y)) (Y := (x', y')) (f, g)

@[simp]
theorem pureHom_id (x : X.carrier) (y : Y.carrier) : P.pureHom (𝟙 x) (𝟙 y) = 𝟙 (P.pure x y) :=
  (P.pairing X Y).functor.map_id (x, y)

@[simp, reassoc]
theorem pureHom_comp {x x' x'' : X.carrier} {y y' y'' : Y.carrier} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g : y ⟶ y') (g' : y' ⟶ y'') :
    P.pureHom f g ≫ P.pureHom f' g' = P.pureHom (f ≫ f') (g ≫ g') :=
  ((P.pairing X Y).functor.map_comp (X := (x, y)) (Y := (x', y')) (Z := (x'', y''))
    (f, g) (f', g')).symm

/-- The isomorphism `f ⊠ g`. -/
@[simps]
def pureIso {x x' : X.carrier} {y y' : Y.carrier} (f : x ≅ x') (g : y ≅ y') :
    P.pure x y ≅ P.pure x' y' where
  hom := P.pureHom f.hom g.hom
  inv := P.pureHom f.inv g.inv

/-- The pairing into `X' ⊠ Y'` composed with two module functors. -/
abbrev tensorTarget (F : X ⟶ X') (G : Y ⟶ Y') : Pairing X Y (P.obj X' Y') :=
  (P.pairing X' Y').reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G))

theorem exists_tensorHom (F : X ⟶ X') (G : Y ⟶ Y') :
    (P.pairing X Y).Lifts (P.tensorTarget F G) :=
  (P.isUniversal X Y).lifts _ ((P.isUniversal X' Y').crossed.reindex _ _)

/-- The product `F ⊠ G` of two module functors. -/
def tensorHom (F : X ⟶ X') (G : Y ⟶ Y') : P.obj X Y ⟶ P.obj X' Y' :=
  (P.exists_tensorHom F G).choose

/-- The product of module functors on the pairing. -/
def tensorHomIso (F : X ⟶ X') (G : Y ⟶ Y') :
    Multi.pushObj (P.tensorHom F G) (P.pairing X Y) ≅ P.tensorTarget F G :=
  (P.exists_tensorHom F G).choose_spec.some

/-- The isomorphism `(F ⊠ G) (x ⊠ y) ≅ F x ⊠ G y`. -/
def boxMap (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier) :
    (P.tensorHom F G).functor.obj (P.pure x y) ≅ P.pure (F.functor.obj x) (G.functor.obj y) :=
  Multi.appIso (P.tensorHomIso F G) (x, y)

@[reassoc]
theorem boxMap_natural (F : X ⟶ X') (G : Y ⟶ Y') {x x' : X.carrier} {y y' : Y.carrier}
    (f : x ⟶ x') (g : y ⟶ y') :
    (P.tensorHom F G).functor.map (P.pureHom f g) ≫ (P.boxMap F G x' y').hom =
      (P.boxMap F G x y).hom ≫ P.pureHom (F.functor.map f) (G.functor.map g) :=
  (P.tensorHomIso F G).hom.nat.naturality (X := (x, y)) (Y := (x', y')) (f, g)

/-- A product of module functors sends `x ⊠ y` to the product of the values. -/
instance mapsTensorHom (F : X ⟶ X') (G : Y ⟶ Y') (x : X.carrier) (y : Y.carrier)
    (x' : X'.carrier) (y' : Y'.carrier) [f : Maps F x x'] [g : Maps G y y'] :
    Maps (P.tensorHom F G) (P.pure x y) (P.pure x' y') :=
  ⟨P.boxMap F G x y ≪≫ P.pureIso f.iso g.iso⟩

/-- Two transformations out of a product agree once they agree on all `x ⊠ y`. -/
theorem ext₂ {F G : P.obj X Y ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x y, η.1.app (P.pure x y) = θ.1.app (P.pure x y)) : η = θ :=
  (P.isUniversal X Y).dense.hom_ext fun i => h i.1 i.2

variable {F F' F'' : X ⟶ X'} {G G' G'' : Y ⟶ Y'}

/-- The product of two module transformations. -/
def tensorHom₂ (η : F ⟶ F') (θ : G ⟶ G') : P.tensorHom F G ⟶ P.tensorHom F' G' :=
  (P.isUniversal X Y).dense.lift
    ((P.tensorHomIso F G).hom ≫ Multi.reindexMap _ η θ ≫ (P.tensorHomIso F' G').inv)

@[reassoc]
theorem tensorHom₂_app (η : F ⟶ F') (θ : G ⟶ G') (x : X.carrier) (y : Y.carrier) :
    (P.tensorHom₂ η θ).1.app (P.pure x y) ≫ (P.boxMap F' G' x y).hom =
      (P.boxMap F G x y).hom ≫ P.pureHom (η.1.app x) (θ.1.app y) := by
  have h : (P.tensorHom₂ η θ).1.app (P.pure x y) =
      (P.boxMap F G x y).hom ≫ P.pureHom (η.1.app x) (θ.1.app y) ≫ (P.boxMap F' G' x y).inv :=
    (P.isUniversal X Y).dense.lift_app _ (x, y)
  simp [h]

/-- A product of carried transformations is carried. -/
theorem _root_.TensorCat.Suspension.Carried.tensorHom₂ {x : X.carrier} {y : Y.carrier}
    {x' : X'.carrier} {y' : Y'.carrier} [f : Maps F x x'] [f' : Maps F' x x'] [g : Maps G y y']
    [g' : Maps G' y y'] {η : F ⟶ F'} {θ : G ⟶ G'} (hη : Carried x η) (hθ : Carried y θ) :
    Carried (P.pure x y) (P.tensorHom₂ η θ) := by
  change (P.tensorHom₂ η θ).1.app (P.pure x y) ≫ (P.boxMap F' G' x y).hom ≫
      P.pureHom f'.iso.hom g'.iso.hom = (P.boxMap F G x y).hom ≫ P.pureHom f.iso.hom g.iso.hom
  rw [tensorHom₂_app_assoc, pureHom_comp, hη, hθ]

theorem tensorHom₂_id : P.tensorHom₂ (𝟙 F) (𝟙 G) = 𝟙 (P.tensorHom F G) :=
  P.ext₂ fun x y => by
    rw [← cancel_mono (P.boxMap F G x y).hom, tensorHom₂_app]
    exact ((congrArg (_ ≫ ·) (P.pureHom_id _ _)).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm

theorem tensorHom₂_comp (η : F ⟶ F') (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    P.tensorHom₂ (η ≫ η') (θ ≫ θ') = P.tensorHom₂ η θ ≫ P.tensorHom₂ η' θ' :=
  P.ext₂ fun x y => by
    change _ = (P.tensorHom₂ η θ).1.app _ ≫ (P.tensorHom₂ η' θ').1.app _
    rw [← cancel_mono (P.boxMap F'' G'' x y).hom, tensorHom₂_app, Category.assoc,
      tensorHom₂_app, tensorHom₂_app_assoc, pureHom_comp]
    rfl

end Products

end TensorCat.Suspension

end
