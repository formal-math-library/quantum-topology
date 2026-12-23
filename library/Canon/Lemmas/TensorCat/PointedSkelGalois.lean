/-
Field automorphisms acting on the skeletal pointed category: monoidal functors that are not
linear.
-/
import Canon.Lemmas.TensorCat.PointedSkelDiscrete

/-!
# The Galois twist of the skeletal pointed category

An automorphism `τ` of the field `k` gives a functor of the skeletal pointed category
`PointedSkel k A` that keeps the objects and applies `τ` to the scalar of every morphism. It is
strong monoidal, with structure isomorphisms of scalar `1`, and additive, but it is `k`-linear
only when `τ` is the identity: on the unit object it sends the endomorphism of scalar `z` to the
one of scalar `τ z`. For a homomorphism `σ : G →* RingAut k` these functors compose as the
elements of `G` multiply:

* `TensorCat.PointedSkel.galoisFunctor τ`: the functor of the automorphism `τ`;
* `TensorCat.PointedSkel.galoisLax σ g`: the lax monoidal endofunctor of `g`, which is strong
  monoidal (`isStrong_galoisLax`);
* `TensorCat.PointedSkel.galoisDiscrete σ`: the functor `g ↦ galoisLax σ g` from the discrete
  monoidal category of `G`, monoidal with structure isomorphisms of scalar `1`.

Complex conjugation is the example to keep in mind: it is a symmetry of the complex line category
by monoidal autoequivalences that is antilinear.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

universe w w' u

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- The functor of the skeletal pointed category that keeps the objects and applies the ring
automorphism `τ` of `k` to the scalar of every morphism. -/
def galoisFunctor (τ : k ≃+* k) : PointedSkel k A ⥤ PointedSkel k A where
  obj X := X
  map {X Y} f := ⟨τ f.1, fun h => by rw [f.2 h, map_zero]⟩
  map_id X := hom_ext (map_one τ)
  map_comp f g := hom_ext (map_mul τ f.1 g.1)

omit [Monoid A] in
/-- The functor `galoisFunctor τ` keeps the objects. -/
@[simp] theorem galoisFunctor_obj_as (τ : k ≃+* k) (X : PointedSkel k A) :
    ((galoisFunctor τ).obj X).as = X.as := rfl

omit [Monoid A] in
/-- The functor `galoisFunctor τ` applies `τ` to the scalar of a morphism. -/
@[simp] theorem galoisFunctor_map_val (τ : k ≃+* k) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((galoisFunctor τ).map f).1 = τ f.1 := rfl

/-- The functor `galoisFunctor τ` keeps the unit object. -/
theorem galoisFunctor_unit_as (τ : k ≃+* k) :
    (𝟙_ (PointedSkel k A)).as = ((galoisFunctor τ).obj (𝟙_ (PointedSkel k A))).as := rfl

/-- On objects, the functor `galoisFunctor τ` commutes with the tensor product. -/
theorem galoisFunctor_tensor_as (τ : k ≃+* k) (X Y : PointedSkel k A) :
    ((galoisFunctor τ).obj X ⊗ (galoisFunctor τ).obj Y).as = ((galoisFunctor τ).obj (X ⊗ Y)).as :=
  rfl

/-- The twist by a ring automorphism is a monoidal functor, with structure isomorphisms of
scalar `1`. -/
instance galoisFunctorMonoidal (τ : k ≃+* k) : (galoisFunctor (A := A) τ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := scalarIso (galoisFunctor_unit_as τ) 1
      μIso := fun X Y => scalarIso (galoisFunctor_tensor_as τ X Y) 1
      μIso_hom_natural_left := fun f X' => hom_ext (by simp)
      μIso_hom_natural_right := fun X' f => hom_ext (by simp)
      associativity := fun X Y Z => hom_ext (by simp)
      left_unitality := fun X => hom_ext (by simp)
      right_unitality := fun X => hom_ext (by simp) }

variable (σ : G →* RingAut k)

/-- The lax monoidal endofunctor of the skeletal pointed category by which `g` acts through
`σ : G →* RingAut k`: the twist of the scalars by `σ g`. -/
def galoisLax (g : G) : LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A) :=
  LaxMonoidalFunctor.of (galoisFunctor (σ g))

/-- The functor `galoisLax σ g` keeps the objects. -/
@[simp] theorem galoisLax_obj_as (g : G) (X : PointedSkel k A) :
    ((galoisLax σ g).obj X).as = X.as := rfl

/-- The functor `galoisLax σ g` applies `σ g` to the scalar of a morphism. -/
@[simp] theorem galoisLax_map_val (g : G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    ((galoisLax σ g).map f).1 = σ g f.1 := rfl

/-- The unit map of the lax monoidal functor `galoisLax σ g` has the scalar `1`. -/
@[simp] theorem galoisLax_ε_val (g : G) :
    (Functor.LaxMonoidal.ε (galoisLax (A := A) σ g).toFunctor).1 = 1 := rfl

/-- The tensor maps of the lax monoidal functor `galoisLax σ g` have the scalar `1`. -/
@[simp] theorem galoisLax_μ_val (g : G) (X Y : PointedSkel k A) :
    (Functor.LaxMonoidal.μ (galoisLax σ g).toFunctor X Y).1 = 1 := rfl

/-- The functor of `g` is strong monoidal: its unit morphism and its tensor structure are
isomorphisms. -/
theorem isStrong_galoisLax (g : G) :
    LaxMonoidalFunctor.isStrong (PointedSkel k A) (galoisLax σ g) :=
  ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (galoisFunctor (A := A) (σ g)))),
    fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (galoisFunctor (σ g)) X Y))⟩

/-- On objects, the product of the functors of `g` and of `h` agrees with the functor of `g * h`. -/
theorem galoisLax_mul_as (g h : G) (X : PointedSkel k A) :
    ((galoisLax σ g ⊗ galoisLax σ h).obj X).as = ((galoisLax σ (g * h)).obj X).as := rfl

/-- On objects, the unit of the lax monoidal endofunctors agrees with the functor of `1`. -/
theorem galoisLax_one_as (X : PointedSkel k A) :
    ((𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A))).obj X).as =
      ((galoisLax σ 1).obj X).as := rfl

/-- The isomorphism from the composite of the functors of `g` and of `h` to the functor of
`g * h`, an isomorphism of lax monoidal functors with components of scalar `1`. -/
def galoisLaxMul (g h : G) : galoisLax (A := A) σ g ⊗ galoisLax σ h ≅ galoisLax σ (g * h) :=
  LaxMonoidalFunctor.isoOfComponents (fun X => scalarIso (galoisLax_mul_as σ g h X) 1)
    (fun f => hom_ext (by simp [map_mul σ g h, RingAut.mul_apply])) (hom_ext (by simp))
    (fun X Y => hom_ext (by simp))

/-- The isomorphism from the identity functor to the functor of `1`, an isomorphism of lax
monoidal functors with components of scalar `1`. -/
def galoisLaxOne :
    𝟙_ (LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A)) ≅ galoisLax σ 1 :=
  LaxMonoidalFunctor.isoOfComponents (fun X => scalarIso (galoisLax_one_as σ X) 1)
    (fun f => hom_ext (by simp [map_one σ, RingAut.one_apply])) (hom_ext (by simp))
    (fun X Y => hom_ext (by simp))

/-- The components of the isomorphism `galoisLaxMul σ g h` have the scalar `1`. -/
@[simp] theorem galoisLaxMul_hom_app_val (g h : G) (X : PointedSkel k A) :
    ((galoisLaxMul σ g h).hom.hom.app X).1 = 1 := rfl

/-- The components of the isomorphism `galoisLaxOne σ` have the scalar `1`. -/
@[simp] theorem galoisLaxOne_hom_app_val (X : PointedSkel k A) :
    ((galoisLaxOne σ).hom.hom.app X).1 = 1 := rfl

/-- The functor from the discrete category of `G` to the lax monoidal endofunctors of the
skeletal pointed category that sends `g` to the twist of the scalars by `σ g`. -/
def galoisDiscrete : Discrete G ⥤ LaxMonoidalFunctor (PointedSkel k A) (PointedSkel k A) :=
  Discrete.functor (galoisLax σ)

/-- The functor `galoisDiscrete σ` sends `g` to `galoisLax σ g.as`. -/
theorem galoisDiscrete_obj (g : Discrete G) :
    (galoisDiscrete (A := A) σ).obj g = galoisLax σ g.as := rfl

/-- The functors in the image of `galoisDiscrete σ` keep the objects. -/
@[simp] theorem galoisDiscrete_obj_obj_as (g : Discrete G) (X : PointedSkel k A) :
    (((galoisDiscrete σ).obj g).obj X).as = X.as := rfl

/-- The functor of `g` in the image of `galoisDiscrete σ` applies `σ g.as` to the scalar of a
morphism. -/
@[simp] theorem galoisDiscrete_obj_map_val (g : Discrete G) {X Y : PointedSkel k A} (f : X ⟶ Y) :
    (((galoisDiscrete σ).obj g).map f).1 = σ g.as f.1 := rfl

/-- The functor `galoisDiscrete σ` sends every morphism of the discrete category of `G` to a
transformation with components of scalar `1`. -/
@[simp] theorem galoisDiscrete_map_app_val {g h : Discrete G} (f : g ⟶ h) (X : PointedSkel k A) :
    (((galoisDiscrete σ).map f).hom.app X).1 = 1 := by
  obtain rfl : g = h := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl : f = 𝟙 g := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The functor `g ↦ galoisLax σ g` is monoidal: the functors of `g` and of `h` compose to the
functor of `g * h` and the functor of `1` is the identity, up to isomorphisms of scalar `1`. -/
instance galoisDiscreteMonoidal : (galoisDiscrete (A := A) σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := galoisLaxOne σ
      μIso := fun g h => galoisLaxMul σ g.as h.as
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

end PointedSkel

end TensorCat
