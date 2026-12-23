/-
Group actions on the skeletal pointed category, as monoidal functors from the discrete
monoidal category of the group to the lax monoidal endofunctors.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.Lemmas.TensorCat.PointedSkelBraided
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# The relabelling action as a monoidal functor from the discrete category of the group

Let `A` be a monoid, `G` a group and `Φ : G →* MulAut A`. The functors
`TensorCat.PointedSkel.actionFunctor Φ g` that relabel the objects of the skeletal pointed
category `PointedSkel k A` by `Φ g` compose as the elements of `G` multiply, up to isomorphisms of
scalar `1`. Here they are packaged as one monoidal functor from the discrete monoidal category
of `G` to the monoidal category of lax monoidal endofunctors of `PointedSkel k A` (composition as
tensor product, `F ⊗ F' = F ∘ F'`):

* `TensorCat.PointedSkel.actionLax Φ g`: the lax monoidal endofunctor of `g`;
* `TensorCat.PointedSkel.actionDiscrete Φ`: the functor `g ↦ actionLax Φ g`, which is monoidal
  with structure isomorphisms of scalar `1` (`actionDiscrete_μ_app_val`,
  `actionDiscrete_ε_app_val` and their inverses);
* `TensorCat.PointedSkel.isStrong_actionLax`, `TensorCat.PointedSkel.isLinear_actionLax`: each
  functor `actionLax Φ g` is strong monoidal and `k`-linear;
* `TensorCat.PointedSkel.actionLaxIsoUnit`: the functor of an element that `Φ` sends to the
  identity is isomorphic to the identity functor;
* `TensorCat.PointedSkel.toricBraided`: the braiding of the toric code as a definition that can
  be made a local instance.
-/

namespace CategoryTheory.LaxMonoidalFunctor

open MonoidalCategory Functor.LaxMonoidal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section EndValues

variable (F F' : LaxMonoidalFunctor C C)

/-- The tensor product of lax monoidal endofunctors is their composite, on objects. -/
@[simp] theorem endTensor_obj (X : C) : (F ⊗ F').obj X = F.obj (F'.obj X) := rfl

/-- The tensor product of lax monoidal endofunctors is their composite, on morphisms. -/
@[simp] theorem endTensor_map {X Y : C} (f : X ⟶ Y) : (F ⊗ F').map f = F.map (F'.map f) := rfl

/-- The unit morphism of the composite of two lax monoidal endofunctors. -/
@[simp] theorem endTensor_ε :
    ε (F ⊗ F').toFunctor = ε F.toFunctor ≫ F.map (ε F'.toFunctor) := rfl

/-- The tensor structure of the composite of two lax monoidal endofunctors. -/
@[simp] theorem endTensor_μ (X Y : C) :
    μ (F ⊗ F').toFunctor X Y = μ F.toFunctor _ _ ≫ F.map (μ F'.toFunctor X Y) := rfl

/-- The unit of the lax monoidal endofunctors is the identity functor, on objects. -/
@[simp] theorem endUnit_obj (X : C) : (𝟙_ (LaxMonoidalFunctor C C)).obj X = X := rfl

/-- The unit of the lax monoidal endofunctors is the identity functor, on morphisms. -/
@[simp] theorem endUnit_map {X Y : C} (f : X ⟶ Y) :
    (𝟙_ (LaxMonoidalFunctor C C)).map f = f := rfl

/-- The unit morphism of the identity functor is an identity. -/
@[simp] theorem endUnit_ε : ε (𝟙_ (LaxMonoidalFunctor C C)).toFunctor = 𝟙 _ := rfl

/-- The tensor structure of the identity functor consists of identities. -/
@[simp] theorem endUnit_μ (X Y : C) :
    μ (𝟙_ (LaxMonoidalFunctor C C)).toFunctor X Y = 𝟙 _ := rfl

end EndValues

section EndMorphisms

variable {F F' : LaxMonoidalFunctor C C} (H : LaxMonoidalFunctor C C) (a : F ⟶ F') (X : C)

/-- Whiskering a monoidal transformation on the right by an endofunctor evaluates it on the
image of that endofunctor. -/
@[simp] theorem endWhiskerRight_hom_app : (a ▷ H).hom.app X = a.hom.app (H.obj X) := rfl

/-- Whiskering a monoidal transformation on the left by an endofunctor applies the endofunctor
to its components. -/
@[simp] theorem endWhiskerLeft_hom_app : (H ◁ a).hom.app X = H.map (a.hom.app X) := rfl

/-- The associator of the lax monoidal endofunctors has identity components. -/
@[simp] theorem endAssociator_hom_hom_app (F₁ F₂ F₃ : LaxMonoidalFunctor C C) :
    (α_ F₁ F₂ F₃).hom.hom.app X = 𝟙 _ := rfl

/-- The left unitor of the lax monoidal endofunctors has identity components. -/
@[simp] theorem endLeftUnitor_hom_hom_app (F₁ : LaxMonoidalFunctor C C) :
    (λ_ F₁).hom.hom.app X = 𝟙 _ := rfl

/-- The right unitor of the lax monoidal endofunctors has identity components. -/
@[simp] theorem endRightUnitor_hom_hom_app (F₁ : LaxMonoidalFunctor C C) :
    (ρ_ F₁).hom.hom.app X = 𝟙 _ := rfl

end EndMorphisms

end CategoryTheory.LaxMonoidalFunctor

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

universe w w' u

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]
  (Φ : G →* MulAut A)

/-- The lax monoidal endofunctor of the skeletal pointed category of `A` by which `g` acts
through `Φ : G →* MulAut A`: relabelling by `Φ g`. -/
def actionLax (g : G) : LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A) :=
  LaxMonoidalFunctor.of (actionFunctor Φ g)

/-- The functor of `g` sends the object of an element `a` of `A` to the object of `Φ g a`. -/
@[simp] theorem actionLax_obj_as (g : G) (X : PointedSkel k A) :
    ((actionLax Φ g).obj X).as = Φ g X.as := rfl

/-- The functor of `g` keeps the scalar of a morphism. -/
@[simp] theorem actionLax_map_val (g : G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((actionLax Φ g).map f).1 = f.1 := rfl

/-- The unit constraint `ε` of the lax monoidal functor of `g` has scalar `1`. -/
@[simp] theorem actionLax_ε_val (g : G) :
    (Functor.LaxMonoidal.ε (actionLax (k := k) Φ g).toFunctor).1 = 1 := rfl

/-- The tensor constraint `μ` of the lax monoidal functor of `g` has scalar `1`. -/
@[simp] theorem actionLax_μ_val (g : G) (X Y : PointedSkel k A) :
    (Functor.LaxMonoidal.μ (actionLax Φ g).toFunctor X Y).1 = 1 := rfl

/-- The functor of `g` is strong monoidal: its unit morphism and its tensor structure are
isomorphisms. -/
theorem isStrong_actionLax (g : G) :
    LaxMonoidalFunctor.isStrong (PointedSkel k A) (actionLax Φ g) :=
  ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (actionFunctor (k := k) Φ g))),
    fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (actionFunctor Φ g) X Y))⟩

/-- The functor of `g` is additive and `k`-linear. -/
theorem isLinear_actionLax (g : G) :
    LaxMonoidalFunctor.isLinear k (PointedSkel k A) (actionLax Φ g) :=
  ⟨inferInstanceAs (mapFunctor k (Φ g)).Additive,
    inferInstanceAs ((mapFunctor k (Φ g)).Linear k)⟩

omit [Monoid A] in
/-- The scalars of an isomorphism and of its inverse multiply to `1`. -/
theorem inv_val_mul_val {X Y : PointedSkel k A} (f : X ⟶ Y) [IsIso f] :
    (inv f).1 * f.1 = 1 :=
  congrArg Subtype.val (IsIso.inv_hom_id f)

omit [Monoid A] in
/-- The inverse of an isomorphism of scalar `1` has scalar `1`. -/
theorem inv_val_of_val_eq_one {X Y : PointedSkel k A} (f : X ⟶ Y) [IsIso f] (h : f.1 = 1) :
    (inv f).1 = 1 := by
  have h1 := inv_val_mul_val f
  rwa [h, mul_one] at h1

/-- When `Φ g` is the identity automorphism, the functor of `g` and the identity functor send an
object to objects of the same element of `A`. -/
theorem actionLax_unit_as (g : G) (hg : Φ g = 1) (X : PointedSkel k A) :
    ((actionLax Φ g).obj X).as =
      ((𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A))).obj X).as := by
  change Φ g X.as = X.as
  rw [hg, MulAut.one_apply]

/-- When `Φ g` is the identity automorphism, the functor of `g` is isomorphic to the identity
functor as a lax monoidal functor, with components of scalar `1`. -/
def actionLaxIsoUnit (g : G) (hg : Φ g = 1) :
    actionLax (k := k) Φ g ≅ 𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A)) :=
  LaxMonoidalFunctor.isoOfComponents (fun X => scalarIso (actionLax_unit_as Φ g hg X) 1)
    (fun f => hom_ext (by simp)) (hom_ext (by simp)) (fun X Y => hom_ext (by simp))

/-- The composite of the functors of `g` and of `h` and the functor of `g * h` send an object to
objects of the same element of `A`. -/
theorem actionLax_mul_as (g h : G) (X : PointedSkel k A) :
    ((actionLax Φ g ⊗ actionLax Φ h).obj X).as = ((actionLax Φ (g * h)).obj X).as := by
  change Φ g (Φ h X.as) = Φ (g * h) X.as
  rw [map_mul, MulAut.mul_apply]

/-- The identity functor and the functor of `1` send an object to objects of the same element of
`A`. -/
theorem actionLax_one_as (X : PointedSkel k A) :
    ((𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A))).obj X).as =
      ((actionLax Φ 1).obj X).as := by
  change X.as = Φ 1 X.as
  rw [map_one, MulAut.one_apply]

/-- The isomorphism from the composite of the functors of `g` and of `h` to the functor of
`g * h`, an isomorphism of lax monoidal functors with components of scalar `1`. -/
def actionLaxMul (g h : G) : actionLax (k := k) Φ g ⊗ actionLax Φ h ≅ actionLax Φ (g * h) :=
  LaxMonoidalFunctor.isoOfComponents (fun X => scalarIso (actionLax_mul_as Φ g h X) 1)
    (fun f => hom_ext (by simp)) (hom_ext (by simp)) (fun X Y => hom_ext (by simp))

/-- The isomorphism from the identity functor to the functor of `1`, an isomorphism of lax
monoidal functors with components of scalar `1`. -/
def actionLaxOne :
    𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A)) ≅ actionLax Φ 1 :=
  LaxMonoidalFunctor.isoOfComponents (fun X => scalarIso (actionLax_one_as Φ X) 1)
    (fun f => hom_ext (by simp)) (hom_ext (by simp)) (fun X Y => hom_ext (by simp))

/-- The components of the isomorphism `actionLaxMul Φ g h` have scalar `1`. -/
@[simp] theorem actionLaxMul_hom_app_val (g h : G) (X : PointedSkel k A) :
    ((actionLaxMul Φ g h).hom.hom.app X).1 = 1 := rfl

/-- The components of the inverse of the isomorphism `actionLaxMul Φ g h` have scalar `1`. -/
@[simp] theorem actionLaxMul_inv_app_val (g h : G) (X : PointedSkel k A) :
    ((actionLaxMul Φ g h).inv.hom.app X).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

/-- The components of the isomorphism `actionLaxOne Φ` have scalar `1`. -/
@[simp] theorem actionLaxOne_hom_app_val (X : PointedSkel k A) :
    ((actionLaxOne Φ).hom.hom.app X).1 = 1 := rfl

/-- The components of the inverse of the isomorphism `actionLaxOne Φ` have scalar `1`. -/
@[simp] theorem actionLaxOne_inv_app_val (X : PointedSkel k A) :
    ((actionLaxOne Φ).inv.hom.app X).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

/-- The functor from the discrete category of `G` to the lax monoidal endofunctors of the
skeletal pointed category of `A` that sends `g` to the relabelling by `Φ g`. -/
def actionDiscrete : Discrete G ⥤ LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A) :=
  Discrete.functor (actionLax Φ)

/-- The functor `actionDiscrete Φ` sends `g` to the lax monoidal functor `actionLax Φ g`. -/
theorem actionDiscrete_obj (g : Discrete G) :
    (actionDiscrete (k := k) Φ).obj g = actionLax Φ g.as := rfl

/-- The functor of `g` under `actionDiscrete Φ` sends the object of an element `a` of `A` to the
object of `Φ g a`. -/
@[simp] theorem actionDiscrete_obj_obj_as (g : Discrete G) (X : PointedSkel k A) :
    (((actionDiscrete Φ).obj g).obj X).as = Φ g.as X.as := rfl

/-- The functor of `g` under `actionDiscrete Φ` keeps the scalar of a morphism. -/
@[simp] theorem actionDiscrete_obj_map_val (g : Discrete G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    (((actionDiscrete Φ).obj g).map f).1 = f.1 := rfl

/-- The functor `actionDiscrete Φ` sends every morphism of the discrete category of `G` to a
transformation with components of scalar `1`. -/
@[simp] theorem actionDiscrete_map_app_val {g h : Discrete G} (f : g ⟶ h) (X : PointedSkel k A) :
    (((actionDiscrete Φ).map f).hom.app X).1 = 1 := by
  obtain rfl : g = h := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 g := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The functor `g ↦ actionLax Φ g` is monoidal: the functors of `g` and of `h` compose to the
functor of `g * h` and the functor of `1` is the identity, up to isomorphisms of scalar `1`. -/
instance actionDiscreteMonoidal : (actionDiscrete (k := k) Φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := actionLaxOne Φ
      μIso := fun g h => actionLaxMul Φ g.as h.as
      μIso_hom_natural_left := fun f h => by
        ext X
        exact hom_ext (by simp)
      μIso_hom_natural_right := fun g f => by
        ext X
        exact hom_ext (by simp)
      associativity := fun g h l => by
        ext X
        exact hom_ext (by simp)
      left_unitality := fun g => by
        ext X
        exact hom_ext (by simp)
      right_unitality := fun g => by
        ext X
        exact hom_ext (by simp) }

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The components of the constraint `μ` of the monoidal functor `actionDiscrete Φ` have scalar `1`.
-/
@[simp] theorem actionDiscrete_μ_app_val (g h : Discrete G) (X : PointedSkel k A) :
    ((μ (actionDiscrete Φ) g h).hom.app X).1 = 1 := rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The components of the constraint `δ` of the monoidal functor `actionDiscrete Φ` have scalar `1`.
-/
@[simp] theorem actionDiscrete_δ_app_val (g h : Discrete G) (X : PointedSkel k A) :
    ((δ (actionDiscrete Φ) g h).hom.app X).1 = 1 :=
  actionLaxMul_inv_app_val Φ g.as h.as X

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The components of the constraint `ε` of the monoidal functor `actionDiscrete Φ` have scalar `1`.
-/
@[simp] theorem actionDiscrete_ε_app_val (X : PointedSkel k A) :
    ((ε (actionDiscrete Φ)).hom.app X).1 = 1 := rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The components of the constraint `η` of the monoidal functor `actionDiscrete Φ` have scalar `1`.
-/
@[simp] theorem actionDiscrete_η_app_val (X : PointedSkel k A) :
    ((η (actionDiscrete Φ)).hom.app X).1 = 1 :=
  actionLaxOne_inv_app_val Φ X

/-- The braiding of the toric code on the skeletal pointed category of the product of two
groups with two elements: the braiding of the bimultiplicative map `toricBichar`. -/
@[instance_reducible]
def toricBraided (k : Type w) [Field k] : BraidedCategory (PointedSkel k (ℤˣ × ℤˣ)) :=
  braidedOfBichar (toricBichar k) (toricBichar_mul_right k) (toricBichar_mul_left k)

end PointedSkel

end TensorCat
