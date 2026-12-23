/-
Values of module functors and transformations at given objects.
-/
import Canon.Lemmas.TensorCat.Suspension.Substitution

/-!
# The calculus of transformations at given objects

`Maps F x y` records an isomorphism `F x ≅ y`, found by instance search from the shape of `F` and
of `x`. A transformation is carried at `x` when its component there is the identity under these
isomorphisms; such transformations compose and whisker, and two of them agree at `x`.

## Main definitions

* `TensorCat.Suspension.Maps`: where a module functor sends an object.
* `TensorCat.Suspension.Carried`: transformations that are identities at an object.
* `TensorCat.Suspension.Multi.appIso`: the components of an isomorphism of multilinear functors.
-/

universe w v u v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {X Y Z W : SemisimpleModuleCat.{v, u} k A}

/-- The components of an isomorphism of multilinear functors. -/
@[simps]
def Multi.appIso {Sh : ActionShape.{w, v, u} k A} {Φ Φ' : Multi Sh X} (e : Φ ≅ Φ') (i : Sh.I) :
    Φ.functor.obj i ≅ Φ'.functor.obj i where
  hom := e.hom.nat.app i
  inv := e.inv.nat.app i
  hom_inv_id := Multi.hom_inv_app e i
  inv_hom_id := Multi.inv_hom_app e i

/-- An isomorphism of the value of a module functor at `x` with `y`. -/
class Maps (F : X ⟶ Y) (x : X.carrier) (y : outParam Y.carrier) where
  /-- The isomorphism. -/
  iso : F.functor.obj x ≅ y

/-- Where nothing else is known a module functor sends `x` to its value. -/
instance (priority := 10) mapsValue (F : X ⟶ Y) (x : X.carrier) : Maps F x (F.functor.obj x) :=
  ⟨Iso.refl _⟩

/-- An identity sends `x` to itself. -/
instance mapsId (x : X.carrier) : Maps (𝟙 X) x x :=
  ⟨Iso.refl x⟩

/-- A composite sends `x` where the factors send it. -/
instance mapsComp (F : X ⟶ Y) (G : Y ⟶ Z) (x : X.carrier) (y : Y.carrier) (z : Z.carrier)
    [f : Maps F x y] [g : Maps G y z] : Maps (F ≫ G) x z :=
  ⟨G.functor.mapIso f.iso ≪≫ g.iso⟩

/-- The component at `x` of a transformation is the identity, read through the given values. -/
def Carried (x : X.carrier) {y : Y.carrier} {F G : X ⟶ Y} (η : F ⟶ G) [f : Maps F x y]
    [g : Maps G x y] : Prop :=
  η.1.app x ≫ g.iso.hom = f.iso.hom

variable {x : X.carrier} {y : Y.carrier}

/-- Two carried transformations agree. -/
theorem Carried.eq {F G : X ⟶ Y} [Maps F x y] [Maps G x y] {η θ : F ⟶ G}
    (hη : Carried x η) (hθ : Carried x θ) : η.1.app x = θ.1.app x :=
  (cancel_mono (Maps.iso (F := G) (x := x) (y := y)).hom).1 (hη.trans hθ.symm)

theorem carried_id (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] : Carried x (𝟙 F) :=
  Category.id_comp _

theorem carried_refl (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    Carried x (Iso.refl F).hom :=
  Category.id_comp _

theorem Carried.comp {F G H : X ⟶ Y} [Maps F x y] [g : Maps G x y] [Maps H x y]
    {η : F ⟶ G} {θ : G ⟶ H} (hη : Carried x η) (hθ : Carried x θ) : Carried x (η ≫ θ) :=
  (Category.assoc _ _ _).trans ((congrArg (η.1.app x ≫ ·) hθ).trans hη)

theorem Carried.trans {F G H : X ⟶ Y} [Maps F x y] [g : Maps G x y] [Maps H x y]
    {e : F ≅ G} {e' : G ≅ H} (h : Carried x e.hom) (h' : Carried x e'.hom) :
    Carried x (e ≪≫ e').hom :=
  h.comp h'

theorem Carried.inv {F G : X ⟶ Y} [f : Maps F x y] [g : Maps G x y] {e : F ≅ G}
    (h : Carried x e.hom) : Carried x e.inv := by
  unfold Carried at h ⊢
  rw [← h, ← Category.assoc]
  exact (congrArg (· ≫ _) (congrArg (fun t : G ⟶ G => t.1.app x) e.inv_hom_id)).trans
    (Category.id_comp _)

theorem Carried.symm {F G : X ⟶ Y} [f : Maps F x y] [g : Maps G x y] {e : F ≅ G}
    (h : Carried x e.hom) : Carried x e.symm.hom :=
  h.inv

variable {z : Z.carrier}

theorem Carried.whiskerLeft {K : X ⟶ Y} [f : Maps K x y] {F G : Y ⟶ Z} [Maps F y z]
    [g : Maps G y z] {η : F ⟶ G} (h : Carried y η) : Carried x (K ◁ η) := by
  change η.1.app (K.functor.obj x) ≫ G.functor.map f.iso.hom ≫ g.iso.hom =
    F.functor.map f.iso.hom ≫ _
  rw [← h, ← Category.assoc, ← η.1.naturality, Category.assoc]

theorem Carried.whiskerLeftIso {K : X ⟶ Y} [f : Maps K x y] {F G : Y ⟶ Z} [Maps F y z]
    [g : Maps G y z] {e : F ≅ G} (h : Carried y e.hom) :
    Carried x (Bicategory.whiskerLeftIso K e).hom :=
  h.whiskerLeft

theorem Carried.whiskerRight {F G : X ⟶ Y} [f : Maps F x y] [g : Maps G x y] {η : F ⟶ G}
    (h : Carried x η) (K : Y ⟶ Z) [Maps K y z] : Carried x (η ▷ K) := by
  change K.functor.map (η.1.app x) ≫ K.functor.map g.iso.hom ≫ _ =
    K.functor.map f.iso.hom ≫ _
  rw [← Functor.map_comp_assoc, h]

theorem Carried.whiskerRightIso {F G : X ⟶ Y} [f : Maps F x y] [g : Maps G x y] {e : F ≅ G}
    (h : Carried x e.hom) (K : Y ⟶ Z) [Maps K y z] :
    Carried x (Bicategory.whiskerRightIso e K).hom :=
  h.whiskerRight K

theorem carried_associator (x : X.carrier) {y : Y.carrier} {z : Z.carrier} {t : W.carrier}
    (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ W) [f : Maps F x y] [g : Maps G y z] [h : Maps H z t] :
    Carried x (α_ F G H).hom := by
  change 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj x))) ≫
      H.functor.map (G.functor.map f.iso.hom) ≫ H.functor.map g.iso.hom ≫ h.iso.hom =
    H.functor.map (G.functor.map f.iso.hom ≫ g.iso.hom) ≫ h.iso.hom
  simp

theorem carried_associator_inv (x : X.carrier) {y : Y.carrier} {z : Z.carrier} {t : W.carrier}
    (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ W) [Maps F x y] [Maps G y z] [Maps H z t] :
    Carried x (α_ F G H).inv :=
  (carried_associator x F G H).inv

theorem carried_leftUnitor (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [f : Maps F x y] :
    Carried x (λ_ F).hom := by
  change 𝟙 (F.functor.obj x) ≫ f.iso.hom = F.functor.map (𝟙 x) ≫ f.iso.hom
  simp

theorem carried_leftUnitor_inv (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    Carried x (λ_ F).inv :=
  (carried_leftUnitor x F).inv

theorem carried_rightUnitor (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [f : Maps F x y] :
    Carried x (ρ_ F).hom := by
  change 𝟙 (F.functor.obj x) ≫ f.iso.hom = f.iso.hom ≫ 𝟙 y
  simp

theorem carried_rightUnitor_inv (x : X.carrier) {y : Y.carrier} (F : X ⟶ Y) [Maps F x y] :
    Carried x (ρ_ F).inv :=
  (carried_rightUnitor x F).inv

end TensorCat.Suspension

end
