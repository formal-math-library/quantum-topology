/-
Group actions on the one-object monoidal category of a commutative monoid.
-/
import Canon.TensorCat.GroupAction
import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Mathlib.Algebra.Ring.Aut
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.SingleObj

/-!
# Actions by automorphisms on the one-object category of a commutative monoid

For a commutative monoid `M` the category `SingleObj M`, with one object whose endomorphisms
are the elements of `M`, is monoidal: the tensor product of morphisms is their product
(`CategoryTheory.SingleObj.commMonoidalCategory`). A multiplicative automorphism of `M` is a
monoidal autoequivalence of this category, so that a group acting on `M` by automorphisms acts
on the category (`TensorCat.GroupAction.ofMulAutSingleObj`).

For a commutative ring `K` the category `SingleObj K` is preadditive and `K`-linear, with the
unit object as its only object. The ring automorphisms of `K` act on it by additive functors;
the functor of an automorphism `σ` sends `a • f` to `σ a • σ f`, so that it is `K`-linear only
if `σ` is the identity (`TensorCat.GroupAction.ofRingAut_map_smul`).
-/

universe w u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.SingleObj

variable (M : Type u) [CommMonoid M]

/-- The one-object category of a commutative monoid is monoidal: the tensor product of two
morphisms is their product, and the associator and the unitors are identities. A definition, to
be made a local instance where it is used. -/
abbrev commMonoidalCategory : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (show M from f) * (show M from g)
  tensorUnit := SingleObj.star M
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := mul_comm (show M from f) (show M from g)
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    mul_mul_mul_comm (show M from g₁) (show M from g₂) (show M from f₁) (show M from f₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    simp only [Iso.refl_hom, id_as_one, comp_as_mul, one_mul, mul_one]
    exact mul_assoc (show M from f₁) (show M from f₂) (show M from f₃)
  leftUnitor_naturality f := by
    simp only [Iso.refl_hom, id_as_one, comp_as_mul, one_mul, mul_one]
  rightUnitor_naturality f := by
    simp only [Iso.refl_hom, id_as_one, comp_as_mul, one_mul, mul_one]
  pentagon _ _ _ _ := by
    simp only [Iso.refl_hom, id_as_one, comp_as_mul, one_mul]
  triangle _ _ := by
    simp only [Iso.refl_hom, id_as_one, comp_as_mul, one_mul]

end CategoryTheory.SingleObj

namespace TensorCat

namespace GroupAction

section Monoid

variable {G : Type w} [Group G] {M : Type u} [CommMonoid M]

attribute [local instance] SingleObj.commMonoidalCategory

/-- The functor of a multiplicative automorphism of a commutative monoid on the one-object
category is monoidal, with identities as structure isomorphisms. -/
@[instance_reducible]
def singleObjMonoidal (e : M ≃* M) : e.toMonoidHom.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        rfl
      μIso_hom_natural_right := fun _ f => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        rfl
      associativity := fun _ _ _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
        change e (1 : M) * (1 : M) = (1 : M) * (1 : M)
        rw [map_one]
      left_unitality := fun _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one]
        change (1 : M) = e (1 : M) * (1 : M)
        rw [map_one, mul_one]
      right_unitality := fun _ => by
        simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, mul_one]
        change (1 : M) = e (1 : M) * (1 : M)
        rw [map_one, mul_one] }

/-- A group `G` acting on a commutative monoid `M` by automorphisms, through
`φ : G →* MulAut M`, acts on the one-object monoidal category of `M`: the element `g` acts by
the functor that sends the morphism `m` to `φ g m`, and the isomorphisms `γ g h` are
identities. -/
def ofMulAutSingleObj (φ : G →* MulAut M) : GroupAction G (SingleObj M) where
  F g := (φ g).toMonoidHom.toFunctor
  monoidal g := singleObjMonoidal (φ g)
  isEquivalence g := (MulEquiv.toSingleObjEquiv (φ g)).isEquivalence_functor
  γ g h := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp only [Iso.refl_hom, SingleObj.id_as_one, SingleObj.comp_as_mul, one_mul, mul_one]
    change φ g (φ h (show M from f)) = φ (g * h) (show M from f)
    rw [map_mul, MulAut.mul_apply])
  γ_monoidal g h :=
    letI := singleObjMonoidal (φ g)
    letI := singleObjMonoidal (φ h)
    letI := singleObjMonoidal (φ (g * h))
    { unit := by
        simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, SingleObj.id_as_one,
          SingleObj.comp_as_mul, one_mul]
        change φ g (1 : M) * (1 : M) = (1 : M)
        rw [map_one, mul_one]
      tensor := fun _ _ => by
        simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, SingleObj.id_as_one,
          SingleObj.comp_as_mul, one_mul]
        change φ g (1 : M) * (1 : M) = (1 : M) * ((1 : M) * (1 : M))
        simp only [map_one, mul_one] }
  assoc g h k _ := by
    simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, SingleObj.id_as_one,
      SingleObj.comp_as_mul, mul_one]
    change (1 : M) = (1 : M) * φ g (1 : M)
    rw [map_one, mul_one]

/-- In the action on the one-object category the element `g` sends the morphism `m` to
`φ g m`. -/
theorem ofMulAutSingleObj_map (φ : G →* MulAut M) (g : G) (m : M) :
    ((ofMulAutSingleObj φ).F g).map (X := SingleObj.star M) (Y := SingleObj.star M) m = φ g m :=
  rfl

end Monoid

section Ring

variable (K : Type u) [CommRing K]

attribute [local instance] SingleObj.commMonoidalCategory

/-- The action of the ring automorphisms of a commutative ring `K` on the one-object monoidal
category of `K`. -/
def ofRingAut : GroupAction (RingAut K) (SingleObj K) :=
  ofMulAutSingleObj (RingAut.toMulAut K)

/-- The functor of a ring automorphism `σ` applies `σ` to the morphisms. -/
theorem ofRingAut_map (σ : RingAut K) (a : K) :
    ((ofRingAut K).F σ).map (X := SingleObj.star K) (Y := SingleObj.star K) a = σ a :=
  rfl

/-- The functors of the ring automorphisms are additive. -/
instance ofRingAut_additive (σ : RingAut K) : ((ofRingAut K).F σ).Additive where
  map_add {_ _ f g} := map_add σ (show K from f) (show K from g)

attribute [local instance] SingleObj.linearOfAlgebra

/-- The functor of a ring automorphism `σ` is semilinear over `σ`: it sends `a • f` to
`σ a • σ f`. -/
theorem ofRingAut_map_smul (σ : RingAut K) (a f : K) :
    ((ofRingAut K).F σ).map (X := SingleObj.star K) (Y := SingleObj.star K) (a • f) =
      (σ a • σ f : K) :=
  map_mul σ a f

end Ring

end GroupAction

end TensorCat
