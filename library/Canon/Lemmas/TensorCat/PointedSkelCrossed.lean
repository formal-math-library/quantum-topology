/-
Gradings, group actions and crossed braidings on the skeletal pointed category of a monoid.
-/
import Canon.TensorCat.Graded
import Canon.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Gradings, actions and crossed braidings on the skeletal pointed category

Let `A` be a monoid and `G` a group. On the skeletal pointed category `PointedSkel k A`:

* `TensorCat.PointedSkel.grading k d`: the grading by a homomorphism `d : A →* G`, the object
  of label `a` having degree `d a`;
* `TensorCat.PointedSkel.action k Φ`: the action of `G` through `Φ : G →* MulAut A`, by
  relabelling, with structure isomorphisms of scalar `1`;
* `TensorCat.PointedSkel.braidIso d Φ hP c`: the isomorphisms `X ⊗ Y ≅ T_g(Y) ⊗ X` of scalars
  `c a b`, which exist when `Φ (d a) b * a = a * b`.

The lemmas `braidIso_naturality_left`, `braidIso_naturality_right`, `braidIso_hexagon_forward`,
`braidIso_hexagon_reverse` and `braidIso_action` reduce the diagrams that a crossed braiding has
to satisfy to identities between the scalars `c a b`. Every value is computed by `simp` through
the lemmas `action_*_val` and `braidIso_*_val`.

A second family of actions keeps every object and morphism and changes the tensor structures
of the functors:

* `TensorCat.PointedSkel.twistAction k m`: the action of `G` by identity functors, the functor
  of `g` having the tensor structure of scalars `m g a b`, for bimultiplicative maps `m g`
  that are multiplicative in `g`;
* `TensorCat.PointedSkel.twistBraidIso m`: the isomorphisms `X ⊗ Y ≅ T_g(Y) ⊗ X` of scalar `1`
  for such an action, a commutative monoid of labels and the grading concentrated in degree
  `1`; the lemmas `twistBraidIso_*` are the diagrams of a crossed braiding;
* `TensorCat.PointedSkel.signTwist k`: the family on the group with two elements, acting on
  itself, whose only non-trivial value is `-1`.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' u

section Equivalence

variable {k : Type w} [CommRing k] {A B : Type u}

/-- Relabelling along a bijection is an equivalence of categories. -/
theorem mapFunctor_isEquivalence (φ : A → B) (hφ : Function.Bijective φ) :
    (mapFunctor k φ).IsEquivalence where
  faithful := ⟨fun {X Y} {f g} h => hom_ext
    (show ((mapFunctor k φ).map f).1 = ((mapFunctor k φ).map g).1 from congrArg Subtype.val h)⟩
  full := ⟨fun {X Y} f => ⟨⟨f.1, fun h => f.2 (fun e => h (hφ.1 e))⟩, rfl⟩⟩
  essSurj := ⟨fun Y => by
    obtain ⟨a, ha⟩ := hφ.2 Y.as
    exact ⟨⟨a⟩, ⟨scalarIso ha 1⟩⟩⟩

end Equivalence

variable (k : Type w) [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- The grading of the skeletal pointed category of `A` by a homomorphism `∂ : A →* G`: the
object with label `a` is homogeneous of degree `∂ a`. -/
def grading (d : A →* G) : Grading G (PointedSkel k A) :=
  Grading.ofTensorAdditive
    (component := fun g => fun X => d X.as = g)
    (tensor_mem := by
      intro g h X Y hX hY
      change d (X.as * Y.as) = g * h
      rw [map_mul, hX, hY])
    (eq_zero_of_ne := by
      intro g h hgh X Y hX hY f
      exact hom_ext (val_eq_zero f (fun e => hgh (by rw [← hX, ← hY, e]))))
    (exists_decomposition := fun X =>
      ⟨1, fun _ => d X.as, fun _ => X, (Limits.limitBiconeOfUnique _).bicone, fun _ => rfl,
        ⟨(Limits.limitBiconeOfUnique _).isBilimit⟩, ⟨Iso.refl _⟩⟩)
    (biproduct_mem := fun g n Y b hb hY => by
      obtain ⟨i, hi⟩ := exists_as_eq_of_isBilimit b hb
      exact (congrArg d hi).symm.trans (hY i))

@[simp] theorem grading_component (d : A →* G) (g : G) (X : PointedSkel k A) :
    (grading k d).component g X ↔ d X.as = g := Iff.rfl

section Action

variable {k}

/-- The functor by which `g` acts on the skeletal pointed category of `A`, for a homomorphism
`Φ : G →* MulAut A`: relabelling by `Φ g`. -/
def actionFunctor (Φ : G →* MulAut A) (g : G) : PointedSkel k A ⥤ PointedSkel k A :=
  mapFunctor k (Φ g)

instance actionFunctorMonoidal (Φ : G →* MulAut A) (g : G) :
    (actionFunctor (k := k) Φ g).Monoidal :=
  mapFunctorMonoidal (Φ g).toMonoidHom

@[simp] theorem actionFunctor_obj_as (Φ : G →* MulAut A) (g : G) (X : PointedSkel k A) :
    ((actionFunctor Φ g).obj X).as = Φ g X.as := rfl

@[simp] theorem actionFunctor_map_val (Φ : G →* MulAut A) (g : G) {X Y : PointedSkel k A}
    (f : X ⟶ Y) : ((actionFunctor Φ g).map f).1 = f.1 := rfl

@[simp] theorem actionFunctor_ε_val (Φ : G →* MulAut A) (g : G) :
    (ε (actionFunctor (k := k) Φ g)).1 = 1 := rfl

@[simp] theorem actionFunctor_μ_val (Φ : G →* MulAut A) (g : G) (X Y : PointedSkel k A) :
    (μ (actionFunctor Φ g) X Y).1 = 1 := rfl

@[simp] theorem actionFunctor_η_val (Φ : G →* MulAut A) (g : G) :
    (η (actionFunctor (k := k) Φ g)).1 = 1 :=
  mapFunctor_η_val (Φ g).toMonoidHom

@[simp] theorem actionFunctor_δ_val (Φ : G →* MulAut A) (g : G) (X Y : PointedSkel k A) :
    (δ (actionFunctor Φ g) X Y).1 = 1 :=
  mapFunctor_δ_val (Φ g).toMonoidHom X Y

theorem actionFunctor_comp_as (Φ : G →* MulAut A) (g h : G) (X : PointedSkel k A) :
    ((actionFunctor Φ h ⋙ actionFunctor Φ g).obj X).as =
      ((actionFunctor Φ (g * h)).obj X).as := by
  change Φ g (Φ h X.as) = Φ (g * h) X.as
  rw [map_mul, MulAut.mul_apply]

/-- The isomorphism from acting by `h` and then by `g` to acting by `g * h`, of scalar `1`. -/
def actionIso (Φ : G →* MulAut A) (g h : G) :
    actionFunctor (k := k) Φ h ⋙ actionFunctor Φ g ≅ actionFunctor Φ (g * h) :=
  natIsoOfScalars (actionFunctor_comp_as Φ g h) (fun _ => 1) (fun f => by simp)

@[simp] theorem actionIso_hom_app_val (Φ : G →* MulAut A) (g h : G) (X : PointedSkel k A) :
    ((actionIso Φ g h).hom.app X).1 = 1 := rfl

@[simp] theorem actionIso_inv_app_val (Φ : G →* MulAut A) (g h : G) (X : PointedSkel k A) :
    ((actionIso Φ g h).inv.app X).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

variable (k)

/-- The action of `G` on the skeletal pointed category of `A` through a homomorphism
`Φ : G →* MulAut A`: the element `g` relabels the objects by `Φ g`, and all structure
isomorphisms have scalar `1`. -/
def action (Φ : G →* MulAut A) : GroupAction G (PointedSkel k A) where
  F g := actionFunctor Φ g
  monoidal g := inferInstance
  isEquivalence g := mapFunctor_isEquivalence _ (Φ g).bijective
  γ g h := actionIso Φ g h
  γ_monoidal g h :=
    { unit := hom_ext (by simp)
      tensor := fun X Y => hom_ext (by simp) }
  assoc g h k X := hom_ext (by simp)

variable {k}

@[simp] theorem action_F_obj_as (Φ : G →* MulAut A) (g : G) (X : PointedSkel k A) :
    (((action k Φ).F g).obj X).as = Φ g X.as := rfl

@[simp] theorem action_F_map_val (Φ : G →* MulAut A) (g : G) {X Y : PointedSkel k A}
    (f : X ⟶ Y) : (((action k Φ).F g).map f).1 = f.1 := rfl

@[simp] theorem action_ε_val (Φ : G →* MulAut A) (g : G) :
    (ε ((action k Φ).F g)).1 = 1 := rfl

@[simp] theorem action_μ_val (Φ : G →* MulAut A) (g : G) (X Y : PointedSkel k A) :
    (μ ((action k Φ).F g) X Y).1 = 1 := rfl

@[simp] theorem action_η_val (Φ : G →* MulAut A) (g : G) :
    (η ((action k Φ).F g)).1 = 1 :=
  actionFunctor_η_val Φ g

@[simp] theorem action_δ_val (Φ : G →* MulAut A) (g : G) (X Y : PointedSkel k A) :
    (δ ((action k Φ).F g) X Y).1 = 1 :=
  actionFunctor_δ_val Φ g X Y

@[simp] theorem action_γ_hom_app_val (Φ : G →* MulAut A) (g h : G) (X : PointedSkel k A) :
    (((action k Φ).γ g h).hom.app X).1 = 1 := rfl

@[simp] theorem action_γ_inv_app_val (Φ : G →* MulAut A) (g h : G) (X : PointedSkel k A) :
    (((action k Φ).γ g h).inv.app X).1 = 1 :=
  actionIso_inv_app_val Φ g h X

theorem action_map_add (Φ : G →* MulAut A) (g : G) {X Y : PointedSkel k A} (f f' : X ⟶ Y) :
    ((action k Φ).F g).map (f + f') = ((action k Φ).F g).map f + ((action k Φ).F g).map f' :=
  hom_ext rfl

theorem action_map_smul (Φ : G →* MulAut A) (g : G) (a : k) {X Y : PointedSkel k A}
    (f : X ⟶ Y) : ((action k Φ).F g).map (a • f) = a • ((action k Φ).F g).map f :=
  hom_ext rfl

/-- When `d (Φ g a) = g * d a * g⁻¹`, the functor of `g` sends objects of degree `h` to objects
of degree `g * h * g⁻¹`. -/
theorem action_map_component (d : A →* G) (Φ : G →* MulAut A)
    (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹) (g h : G) (X : PointedSkel k A)
    (hX : (grading k d).component h X) :
    (grading k d).component (g * h * g⁻¹) (((action k Φ).F g).obj X) := by
  obtain rfl : d X.as = h := hX
  exact hd g X.as

end Action

section Braiding

variable {k} (d : A →* G) (Φ : G →* MulAut A)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b) (c : A → A → kˣ)

include hP in
theorem braid_as (g : G) (X : PointedSkel k A) (hX : (grading k d).component g X)
    (Y : PointedSkel k A) : (X ⊗ Y).as = (((action k Φ).F g).obj Y ⊗ X).as := by
  obtain rfl : d X.as = g := hX
  exact (hP X.as Y.as).symm

/-- The isomorphism `X ⊗ Y ≅ T_g(Y) ⊗ X` of scalar `c a b`, for `X` of label `a` and degree
`g` and `Y` of label `b`. The two sides have the same label when `Φ (d a) b * a = a * b`. -/
def braidIso (g : G) (X : PointedSkel k A) (hX : (grading k d).component g X)
    (Y : PointedSkel k A) : X ⊗ Y ≅ ((action k Φ).F g).obj Y ⊗ X :=
  scalarIso (braid_as d Φ hP g X hX Y) (c X.as Y.as)

@[simp] theorem braidIso_hom_val (g : G) (X : PointedSkel k A)
    (hX : (grading k d).component g X) (Y : PointedSkel k A) :
    (braidIso d Φ hP c g X hX Y).hom.1 = c X.as Y.as := rfl

@[simp] theorem braidIso_inv_val (g : G) (X : PointedSkel k A)
    (hX : (grading k d).component g X) (Y : PointedSkel k A) :
    (braidIso d Φ hP c g X hX Y).inv.1 = ((c X.as Y.as)⁻¹ : kˣ) := rfl

theorem braidIso_naturality_left (g : G) {X X' : PointedSkel k A}
    (hX : (grading k d).component g X) (hX' : (grading k d).component g X') (f : X ⟶ X')
    (Y : PointedSkel k A) :
    f ▷ Y ≫ (braidIso d Φ hP c g X' hX' Y).hom =
      (braidIso d Φ hP c g X hX Y).hom ≫ ((action k Φ).F g).obj Y ◁ f := by
  apply hom_ext
  by_cases h : X.as = X'.as
  · simp [h, mul_comm]
  · simp [val_eq_zero f h]

theorem braidIso_naturality_right (g : G) (X : PointedSkel k A)
    (hX : (grading k d).component g X) {Y Y' : PointedSkel k A} (f : Y ⟶ Y') :
    X ◁ f ≫ (braidIso d Φ hP c g X hX Y').hom =
      (braidIso d Φ hP c g X hX Y).hom ≫ ((action k Φ).F g).map f ▷ X := by
  apply hom_ext
  by_cases h : Y.as = Y'.as
  · simp [h, mul_comm]
  · simp [val_eq_zero f h]

/-- The first hexagon for `braidIso` holds when `c` is multiplicative in its second
argument. -/
theorem braidIso_hexagon_forward (hc : ∀ a b b' : A, c a (b * b') = c a b * c a b') (g : G)
    (X : PointedSkel k A) (hX : (grading k d).component g X) (Y Z : PointedSkel k A) :
    (α_ X Y Z).hom ≫ (braidIso d Φ hP c g X hX (Y ⊗ Z)).hom ≫
        δ ((action k Φ).F g) Y Z ▷ X ≫
        (α_ (((action k Φ).F g).obj Y) (((action k Φ).F g).obj Z) X).hom =
      (braidIso d Φ hP c g X hX Y).hom ▷ Z ≫ (α_ (((action k Φ).F g).obj Y) X Z).hom ≫
        ((action k Φ).F g).obj Y ◁ (braidIso d Φ hP c g X hX Z).hom :=
  hom_ext (by simp [hc])

/-- The second hexagon for `braidIso` holds when `c (a * a') b = c a (Φ (d a') b) * c a' b`. -/
theorem braidIso_hexagon_reverse
    (hc : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b) (g h : G)
    (X Y : PointedSkel k A) (hX : (grading k d).component g X)
    (hY : (grading k d).component h Y) (Z : PointedSkel k A) :
    (α_ X Y Z).inv ≫
        (braidIso d Φ hP c (g * h) (X ⊗ Y) ((grading k d).tensor_mem hX hY) Z).hom ≫
        ((action k Φ).γ g h).inv.app Z ▷ (X ⊗ Y) ≫
        (α_ (((action k Φ).F g).obj (((action k Φ).F h).obj Z)) X Y).inv =
      X ◁ (braidIso d Φ hP c h Y hY Z).hom ≫ (α_ X (((action k Φ).F h).obj Z) Y).inv ≫
        (braidIso d Φ hP c g X hX (((action k Φ).F h).obj Z)).hom ▷ Y := by
  have hh : d Y.as = h := hY
  exact hom_ext (by simp [hc, hh, mul_comm])

/-- The compatibility of `braidIso` with the action holds when `c (Φ g a) (Φ g b) = c a b`. -/
theorem braidIso_action (hc : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (g h : G)
    (X : PointedSkel k A) (hX : (grading k d).component h X)
    (hX' : (grading k d).component (g * h * g⁻¹) (((action k Φ).F g).obj X))
    (Y : PointedSkel k A) :
    ((action k Φ).F g).map (braidIso d Φ hP c h X hX Y).hom ≫
        δ ((action k Φ).F g) (((action k Φ).F h).obj Y) X ≫
        ((action k Φ).γ g h).hom.app Y ▷ ((action k Φ).F g).obj X =
      δ ((action k Φ).F g) X Y ≫
        (braidIso d Φ hP c (g * h * g⁻¹) (((action k Φ).F g).obj X) hX'
          (((action k Φ).F g).obj Y)).hom ≫
        (((action k Φ).γ (g * h * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun m => ((action k Φ).F m).obj Y)
            (inv_mul_cancel_right (g * h) g))) ▷ ((action k Φ).F g).obj X :=
  hom_ext (by simp [hc])

end Braiding

section Twisted

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- The identity of the skeletal pointed category, as a functor that is to carry other tensor
structures than the trivial one. -/
def twistFunctor (k : Type w) [Field k] (A : Type u) : PointedSkel k A ⥤ PointedSkel k A where
  obj X := X
  map f := f

omit [Monoid A] in
theorem twistFunctor_isEquivalence : (twistFunctor k A).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩

theorem bichar_one_left (m : A → A → kˣ) (hm₂ : ∀ a a' b, m (a * a') b = m a b * m a' b)
    (a : A) : m 1 a = 1 := by
  have h := hm₂ 1 1 a
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

theorem bichar_one_right (m : A → A → kˣ) (hm₁ : ∀ a b b', m a (b * b') = m a b * m a b')
    (a : A) : m a 1 = 1 := by
  have h := hm₁ a 1 1
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

/-- The tensor structure on the identity functor of the skeletal pointed category given by a
bimultiplicative map `m`: the isomorphism `X ⊗ Y ≅ X ⊗ Y` has scalar `m a b` on the objects of
labels `a` and `b`. -/
@[instance_reducible]
def twistMonoidal (m : A → A → kˣ) (hm₁ : ∀ a b b', m a (b * b') = m a b * m a b')
    (hm₂ : ∀ a a' b, m (a * a') b = m a b * m a' b) : (twistFunctor k A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := scalarIso rfl 1
      μIso := fun X Y => scalarIso rfl (m X.as Y.as)
      μIso_hom_natural_left := fun {X Y} f X' => hom_ext (by
        by_cases h : X.as = Y.as
        · change f.1 * (m Y.as X'.as : k) = (m X.as X'.as : k) * f.1
          rw [h, mul_comm]
        · change f.1 * (m Y.as X'.as : k) = (m X.as X'.as : k) * f.1
          rw [val_eq_zero f h, zero_mul, mul_zero])
      μIso_hom_natural_right := fun {X Y} X' f => hom_ext (by
        by_cases h : X.as = Y.as
        · change f.1 * (m X'.as Y.as : k) = (m X'.as X.as : k) * f.1
          rw [h, mul_comm]
        · change f.1 * (m X'.as Y.as : k) = (m X'.as X.as : k) * f.1
          rw [val_eq_zero f h, zero_mul, mul_zero])
      associativity := fun X Y Z => hom_ext (by
        change (m X.as Y.as : k) * ((m (X.as * Y.as) Z.as : k) * 1) =
          1 * ((m Y.as Z.as : k) * (m X.as (Y.as * Z.as) : k))
        rw [hm₂, hm₁, Units.val_mul, Units.val_mul, mul_one, one_mul]
        ac_rfl)
      left_unitality := fun X => hom_ext (by
        change (1 : k) = 1 * ((m 1 X.as : k) * 1)
        rw [bichar_one_left m hm₂]
        simp)
      right_unitality := fun X => hom_ext (by
        change (1 : k) = 1 * ((m X.as 1 : k) * 1)
        rw [bichar_one_right m hm₁]
        simp) }

/-- The isomorphism from the identity composed with itself to the identity, of scalar `1`. -/
def twistIso (k : Type w) [Field k] (A : Type u) :
    twistFunctor k A ⋙ twistFunctor k A ≅ twistFunctor k A :=
  natIsoOfScalars (fun _ => rfl) (fun _ => 1) (fun f => by
    change f.1 * ((1 : kˣ) : k) = ((1 : kˣ) : k) * f.1
    rw [Units.val_one, mul_one, one_mul])

omit [Monoid A] in
@[simp] theorem twistFunctor_map_val {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((twistFunctor k A).map f).1 = f.1 := rfl

omit [Monoid A] in
@[simp] theorem twistIso_hom_app_val (X : PointedSkel k A) :
    ((twistIso k A).hom.app X).1 = 1 := rfl

omit [Monoid A] in
@[simp] theorem twistIso_inv_app_val (X : PointedSkel k A) :
    ((twistIso k A).inv.app X).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

variable (k) in
/-- The action of `G` on the skeletal pointed category of `A` by identity functors with the
tensor structures given by a family `m g` of bimultiplicative maps, multiplicative in `g`:
the tensor structure of `T_g` has scalar `m g a b` on the objects of labels `a` and `b`, and
the isomorphisms `T_g T_h ≅ T_{gh}` have scalar `1`. -/
def twistAction (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b) : GroupAction G (PointedSkel k A) where
  F _ := twistFunctor k A
  monoidal g := twistMonoidal (m g) (hm₁ g) (hm₂ g)
  isEquivalence _ := twistFunctor_isEquivalence
  γ _ _ := twistIso k A
  γ_monoidal g h := by
    apply (config := { synthAssignedInstances := false }) NatTrans.IsMonoidal.mk
    · exact hom_ext (by
        change ((1 : k) * 1) * 1 = 1
        simp)
    · intro X Y
      exact hom_ext (by
        change ((m g X.as Y.as : k) * (m h X.as Y.as : k)) * 1 =
          (1 * 1) * (m (g * h) X.as Y.as : k)
        rw [hm₃, Units.val_mul, mul_one, one_mul, one_mul])
  assoc g h k X := hom_ext (by
    rw [comp_val, comp_val, comp_val, eqToHom_val]
    simp only [twistIso_hom_app_val, twistFunctor_map_val, mul_one])

variable (m : G → A → A → kˣ)
  (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
  (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
  (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)

@[simp] theorem twistAction_F_obj_as (g : G) (X : PointedSkel k A) :
    (((twistAction k m hm₁ hm₂ hm₃).F g).obj X).as = X.as := rfl

@[simp] theorem twistAction_F_map_val (g : G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    (((twistAction k m hm₁ hm₂ hm₃).F g).map f).1 = f.1 := rfl

@[simp] theorem twistAction_ε_val (g : G) :
    (ε ((twistAction k m hm₁ hm₂ hm₃).F g)).1 = 1 := rfl

@[simp] theorem twistAction_μ_val (g : G) (X Y : PointedSkel k A) :
    (μ ((twistAction k m hm₁ hm₂ hm₃).F g) X Y).1 = m g X.as Y.as := rfl

@[simp] theorem twistAction_η_val (g : G) :
    (η ((twistAction k m hm₁ hm₂ hm₃).F g)).1 = 1 := by
  change ((1⁻¹ : kˣ) : k) = 1; simp

@[simp] theorem twistAction_δ_val (g : G) (X Y : PointedSkel k A) :
    (δ ((twistAction k m hm₁ hm₂ hm₃).F g) X Y).1 = ((m g X.as Y.as)⁻¹ : kˣ) := rfl

@[simp] theorem twistAction_γ_hom_app_val (g h : G) (X : PointedSkel k A) :
    (((twistAction k m hm₁ hm₂ hm₃).γ g h).hom.app X).1 = 1 := rfl

@[simp] theorem twistAction_γ_inv_app_val (g h : G) (X : PointedSkel k A) :
    (((twistAction k m hm₁ hm₂ hm₃).γ g h).inv.app X).1 = 1 :=
  twistIso_inv_app_val X

theorem twistAction_map_add (g : G) {X Y : PointedSkel k A} (f f' : X ⟶ Y) :
    ((twistAction k m hm₁ hm₂ hm₃).F g).map (f + f') =
      ((twistAction k m hm₁ hm₂ hm₃).F g).map f + ((twistAction k m hm₁ hm₂ hm₃).F g).map f' :=
  rfl

theorem twistAction_map_smul (g : G) (a : k) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((twistAction k m hm₁ hm₂ hm₃).F g).map (a • f) =
      a • ((twistAction k m hm₁ hm₂ hm₃).F g).map f :=
  rfl

omit [Monoid A] in
include hm₃ in
/-- The bimultiplicative map of the unit element is trivial. -/
theorem twist_one_eq (a b : A) : m 1 a b = 1 := by
  have h := hm₃ 1 1 a b
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

/-- For the grading concentrated in degree `1`, the functors of a twisted action keep the
degree. -/
theorem twistAction_map_component (g h : G) (X : PointedSkel k A)
    (hX : (grading k (1 : A →* G)).component h X) :
    (grading k (1 : A →* G)).component (g * h * g⁻¹)
      (((twistAction k m hm₁ hm₂ hm₃).F g).obj X) := by
  obtain rfl : (1 : G) = h := hX
  change (1 : G) = g * 1 * g⁻¹
  rw [mul_one, mul_inv_cancel]

end Twisted

section TwistedBraiding

variable {k : Type w} [Field k] {A : Type u} [CommMonoid A] {G : Type w'} [Group G]
  (m : G → A → A → kˣ)
  (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
  (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
  (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)

/-- The isomorphism `X ⊗ Y ≅ T_g(Y) ⊗ X` of scalar `1`, for a twisted action on the skeletal
pointed category of a commutative monoid and the grading concentrated in degree `1`. -/
def twistBraidIso (g : G) (X : PointedSkel k A) (_ : (grading k (1 : A →* G)).component g X)
    (Y : PointedSkel k A) : X ⊗ Y ≅ ((twistAction k m hm₁ hm₂ hm₃).F g).obj Y ⊗ X :=
  scalarIso (mul_comm X.as Y.as) 1

@[simp] theorem twistBraidIso_hom_val (g : G) (X : PointedSkel k A)
    (hX : (grading k (1 : A →* G)).component g X) (Y : PointedSkel k A) :
    (twistBraidIso m hm₁ hm₂ hm₃ g X hX Y).hom.1 = 1 := rfl

theorem twistBraidIso_naturality_left (g : G) {X X' : PointedSkel k A}
    (hX : (grading k (1 : A →* G)).component g X)
    (hX' : (grading k (1 : A →* G)).component g X') (f : X ⟶ X') (Y : PointedSkel k A) :
    f ▷ Y ≫ (twistBraidIso m hm₁ hm₂ hm₃ g X' hX' Y).hom =
      (twistBraidIso m hm₁ hm₂ hm₃ g X hX Y).hom ≫
        ((twistAction k m hm₁ hm₂ hm₃).F g).obj Y ◁ f :=
  hom_ext (by simp)

theorem twistBraidIso_naturality_right (g : G) (X : PointedSkel k A)
    (hX : (grading k (1 : A →* G)).component g X) {Y Y' : PointedSkel k A} (f : Y ⟶ Y') :
    X ◁ f ≫ (twistBraidIso m hm₁ hm₂ hm₃ g X hX Y').hom =
      (twistBraidIso m hm₁ hm₂ hm₃ g X hX Y).hom ≫
        ((twistAction k m hm₁ hm₂ hm₃).F g).map f ▷ X :=
  hom_ext (by simp)

theorem twistBraidIso_hexagon_forward (g : G) (X : PointedSkel k A)
    (hX : (grading k (1 : A →* G)).component g X) (Y Z : PointedSkel k A) :
    (α_ X Y Z).hom ≫ (twistBraidIso m hm₁ hm₂ hm₃ g X hX (Y ⊗ Z)).hom ≫
        δ ((twistAction k m hm₁ hm₂ hm₃).F g) Y Z ▷ X ≫
        (α_ (((twistAction k m hm₁ hm₂ hm₃).F g).obj Y)
          (((twistAction k m hm₁ hm₂ hm₃).F g).obj Z) X).hom =
      (twistBraidIso m hm₁ hm₂ hm₃ g X hX Y).hom ▷ Z ≫
        (α_ (((twistAction k m hm₁ hm₂ hm₃).F g).obj Y) X Z).hom ≫
        ((twistAction k m hm₁ hm₂ hm₃).F g).obj Y ◁ (twistBraidIso m hm₁ hm₂ hm₃ g X hX Z).hom := by
  have hm : ∀ a b, m g a b = 1 := by
    obtain rfl : (1 : G) = g := hX
    exact twist_one_eq m hm₃
  exact hom_ext (by simp [hm])

theorem twistBraidIso_hexagon_reverse (g h : G) (X Y : PointedSkel k A)
    (hX : (grading k (1 : A →* G)).component g X)
    (hY : (grading k (1 : A →* G)).component h Y) (Z : PointedSkel k A) :
    (α_ X Y Z).inv ≫
        (twistBraidIso m hm₁ hm₂ hm₃ (g * h) (X ⊗ Y)
          ((grading k (1 : A →* G)).tensor_mem hX hY) Z).hom ≫
        ((twistAction k m hm₁ hm₂ hm₃).γ g h).inv.app Z ▷ (X ⊗ Y) ≫
        (α_ (((twistAction k m hm₁ hm₂ hm₃).F g).obj
          (((twistAction k m hm₁ hm₂ hm₃).F h).obj Z)) X Y).inv =
      X ◁ (twistBraidIso m hm₁ hm₂ hm₃ h Y hY Z).hom ≫
        (α_ X (((twistAction k m hm₁ hm₂ hm₃).F h).obj Z) Y).inv ≫
        (twistBraidIso m hm₁ hm₂ hm₃ g X hX
          (((twistAction k m hm₁ hm₂ hm₃).F h).obj Z)).hom ▷ Y :=
  hom_ext (by simp)

/-- The compatibility of `twistBraidIso` with the action holds when the bimultiplicative maps
are symmetric. -/
theorem twistBraidIso_action (hm₄ : ∀ g a b, m g a b = m g b a) (g h : G)
    (X : PointedSkel k A) (hX : (grading k (1 : A →* G)).component h X)
    (hX' : (grading k (1 : A →* G)).component (g * h * g⁻¹)
      (((twistAction k m hm₁ hm₂ hm₃).F g).obj X))
    (Y : PointedSkel k A) :
    ((twistAction k m hm₁ hm₂ hm₃).F g).map (twistBraidIso m hm₁ hm₂ hm₃ h X hX Y).hom ≫
        δ ((twistAction k m hm₁ hm₂ hm₃).F g) (((twistAction k m hm₁ hm₂ hm₃).F h).obj Y) X ≫
        ((twistAction k m hm₁ hm₂ hm₃).γ g h).hom.app Y ▷
          ((twistAction k m hm₁ hm₂ hm₃).F g).obj X =
      δ ((twistAction k m hm₁ hm₂ hm₃).F g) X Y ≫
        (twistBraidIso m hm₁ hm₂ hm₃ (g * h * g⁻¹) (((twistAction k m hm₁ hm₂ hm₃).F g).obj X)
          hX' (((twistAction k m hm₁ hm₂ hm₃).F g).obj Y)).hom ≫
        (((twistAction k m hm₁ hm₂ hm₃).γ (g * h * g⁻¹) g).hom.app Y ≫
          eqToHom (congrArg (fun n => ((twistAction k m hm₁ hm₂ hm₃).F n).obj Y)
            (inv_mul_cancel_right (g * h) g))) ▷ ((twistAction k m hm₁ hm₂ hm₃).F g).obj X :=
  hom_ext (by simp [hm₄ g X.as Y.as])

end TwistedBraiding

section SignTwist

/-- The sign `-1` when the three units of `ℤ` are all `-1`, and `1` otherwise. -/
def signTwistInt (g a b : ℤˣ) : ℤˣ :=
  if g = -1 ∧ a = -1 ∧ b = -1 then -1 else 1

theorem signTwistInt_mul_right :
    ∀ g a b b' : ℤˣ, signTwistInt g a (b * b') = signTwistInt g a b * signTwistInt g a b' := by
  decide

theorem signTwistInt_mul_left :
    ∀ g a a' b : ℤˣ, signTwistInt g (a * a') b = signTwistInt g a b * signTwistInt g a' b := by
  decide

theorem signTwistInt_mul_group :
    ∀ g h a b : ℤˣ, signTwistInt (g * h) a b = signTwistInt g a b * signTwistInt h a b := by
  decide

theorem signTwistInt_symm : ∀ g a b : ℤˣ, signTwistInt g a b = signTwistInt g b a := by
  decide

/-- The sign `-1` of a field when the three units of `ℤ` are all `-1`, and `1` otherwise: a
family, multiplicative in the first unit, of symmetric bimultiplicative maps on the group with
two elements. -/
def signTwist (k : Type w) [Field k] (g a b : ℤˣ) : kˣ :=
  Units.map (Int.castRingHom k : ℤ →* k) (signTwistInt g a b)

variable (k : Type w) [Field k]

theorem signTwist_mul_right (g a b b' : ℤˣ) :
    signTwist k g a (b * b') = signTwist k g a b * signTwist k g a b' := by
  rw [signTwist, signTwistInt_mul_right, map_mul]
  rfl

theorem signTwist_mul_left (g a a' b : ℤˣ) :
    signTwist k g (a * a') b = signTwist k g a b * signTwist k g a' b := by
  rw [signTwist, signTwistInt_mul_left, map_mul]
  rfl

theorem signTwist_mul_group (g h a b : ℤˣ) :
    signTwist k (g * h) a b = signTwist k g a b * signTwist k h a b := by
  rw [signTwist, signTwistInt_mul_group, map_mul]
  rfl

theorem signTwist_symm (g a b : ℤˣ) : signTwist k g a b = signTwist k g b a := by
  rw [signTwist, signTwistInt_symm]
  rfl

theorem signTwist_neg_one : ((signTwist k (-1) (-1) (-1) : kˣ) : k) = -1 := by
  have h : signTwistInt (-1) (-1) (-1) = -1 := by decide
  rw [signTwist, h]
  simp

end SignTwist

end PointedSkel

end TensorCat
