/-
Functors of two variables to the centre of a pointed category that lie over the unit object.
-/
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.ProdBraided

/-!
# Characters as functors to the centre of a pointed category

Let `G` and `H` be abelian groups and `R` a commutative ring.  A pairing `c : G × H → Rˣ` that is
multiplicative in each variable gives a functor from two copies of the pointed category of `G`
with trivial braiding to the Drinfeld centre of that of `H`: a pair `(x, y)` goes to the unit
object with the half-braiding `c(y, u)` at the object of degree `u`, and a pair of morphisms to
the product of their scalars.  All these functors have the same underlying functor; they serve
as models of monoidal bimodules.

* `TensorCat.Pointed.trivialBichar`: the trivial bicharacter.
* `TensorCat.Pointed.changeScalars`: the functor of a multiplicative map of the scalars between
  trivially braided pointed categories, a monoidal functor.
* `TensorCat.UnitTwist.Pairing`, `TensorCat.UnitTwist.functor`: pairings and their functors.
* `TensorCat.UnitTwist.monoidal`, `TensorCat.UnitTwist.isProdBraided_reverse`: the functor is
  monoidal, and braided for the reversed trivial braiding on the first factor.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w

/-- The trivial bicharacter. -/
def Pointed.trivialBichar (G R : Type w) [AddCommGroup G] [CommRing R] : Bicharacter G R where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

/-- The functor between trivially braided pointed categories given by the identity on degrees
and a map of scalars preserving products, `1` and `0`. -/
def Pointed.changeScalars {G R R' : Type w} [AddCommGroup G] [CommRing R] [CommRing R']
    (χ : R →*₀ R') :
    Pointed (Pointed.trivialBichar G R) ⥤ Pointed (Pointed.trivialBichar G R') where
  obj x := ⟨x.deg⟩
  map f := ⟨χ (Pointed.scalar f), fun h => by rw [Pointed.scalar_eq_zero f h, map_zero]⟩
  map_id x := Pointed.hom_ext (map_one χ)
  map_comp f g := Pointed.hom_ext (map_mul χ _ _)

/-- The functor of a map of scalars is monoidal, with identities as structure morphisms. -/
@[instance_reducible]
def Pointed.changeScalarsMonoidal {G R R' : Type w} [AddCommGroup G] [CommRing R] [CommRing R']
    (χ : R →*₀ R') : (Pointed.changeScalars (G := G) χ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f z => Pointed.hom_ext (by
        change χ (Pointed.scalar f) * 1 = 1 * χ (Pointed.scalar f)
        rw [mul_one, one_mul])
      μIso_hom_natural_right := fun z f => Pointed.hom_ext (by
        change χ (Pointed.scalar f) * 1 = 1 * χ (Pointed.scalar f)
        rw [mul_one, one_mul])
      associativity := fun x y z => Pointed.hom_ext (by
        change 1 * (1 * χ 1) = 1 * (1 * 1)
        rw [map_one])
      left_unitality := fun x => Pointed.hom_ext (by
        change (1 : R') = 1 * (1 * χ 1)
        rw [map_one, one_mul, one_mul])
      right_unitality := fun x => Pointed.hom_ext (by
        change (1 : R') = 1 * (1 * χ 1)
        rw [map_one, one_mul, one_mul]) }

namespace UnitTwist

/-- A pairing of two abelian groups with values in the units of a commutative ring,
multiplicative in each variable. -/
structure Pairing (G H R : Type w) [AddCommGroup G] [AddCommGroup H] [CommRing R] where
  /-- The value at a pair. -/
  toFun : G → H → Rˣ
  /-- Multiplicativity in the first variable. -/
  map_add_left : ∀ x y u, toFun (x + y) u = toFun x u * toFun y u
  /-- Multiplicativity in the second variable. -/
  map_add_right : ∀ x u v, toFun x (u + v) = toFun x u * toFun x v

/-- The trivial pairing. -/
def Pairing.one (G H R : Type w) [AddCommGroup G] [AddCommGroup H] [CommRing R] :
    Pairing G H R where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

variable {G H R : Type w} [AddCommGroup G] [AddCommGroup H] [CommRing R] (c : Pairing G H R)

/-- A pairing takes the value `1` when its first argument is `0`. -/
theorem Pairing.zero_left (u : H) : c.toFun 0 u = 1 := by
  have h := c.map_add_left 0 0 u
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- A pairing takes the value `1` when its second argument is `0`. -/
theorem Pairing.zero_right (x : G) : c.toFun x 0 = 1 := by
  have h := c.map_add_right x 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- The unit object with the half-braiding `c(x, u)` at the object of degree `u`. -/
def obj (x : G) : DrinfeldCenter (Pointed (Pointed.trivialBichar H R)) :=
  DrinfeldCenter.mk (𝟙_ (Pointed (Pointed.trivialBichar H R)))
    { β := fun U => Pointed.isoOfUnit (c.toFun x U.deg) (by simp [add_comm])
      monoidal := fun U U' => Pointed.hom_ext (by simp [c.map_add_right])
      naturality := fun {U U'} f => Pointed.hom_ext (by
        by_cases h : U.deg = U'.deg
        · simp [h, mul_comm]
        · simp [Pointed.scalar_eq_zero f h]) }

/-- The half-braiding of the object of `x` is the pairing with the degree. -/
@[simp] theorem scalar_halfBraiding_obj (x : G)
    (U : Pointed (Pointed.trivialBichar H R)) :
    Pointed.scalar (DrinfeldCenter.halfBraiding (obj c x) U).hom = (c.toFun x U.deg : R) :=
  rfl

/-- The morphism of a scalar between two of these objects, when the scalar is zero unless the
two characters agree. -/
def homOfScalar {x y : G} (r : R) (h : ∀ u : H, r * c.toFun y u = c.toFun x u * r) :
    obj c x ⟶ obj c y :=
  DrinfeldCenter.homMk (X := obj c x) (Y := obj c y)
    (Pointed.ofScalar r rfl) (fun U => Pointed.hom_ext (by
      simp only [Pointed.scalar_comp, Pointed.scalar_whiskerRight, scalar_halfBraiding_obj,
        Pointed.scalar_whiskerLeft]
      exact h U.deg))

/-- The morphism of a scalar has this scalar underneath. -/
@[simp] theorem scalar_forget_homOfScalar {x y : G} (r : R)
    (h : ∀ u : H, r * c.toFun y u = c.toFun x u * r) :
    Pointed.scalar ((DrinfeldCenter.forget _).map (homOfScalar c r h)) = r :=
  rfl

/-- Two morphisms between these objects are equal when their scalars are. -/
theorem hom_ext {X Y : DrinfeldCenter (Pointed (Pointed.trivialBichar H R))} {f g : X ⟶ Y}
    (h : Pointed.scalar ((DrinfeldCenter.forget _).map f) =
      Pointed.scalar ((DrinfeldCenter.forget _).map g)) : f = g :=
  DrinfeldCenter.hom_ext (Pointed.hom_ext h)

section Scalars

variable {K : Type w} [AddCommGroup K] {b : Bicharacter K R}

/-- The scalar of the half-braiding of a tensor product is the product of the scalars. -/
theorem scalar_halfBraiding_tensor (X Y : DrinfeldCenter (Pointed b)) (U : Pointed b) :
    Pointed.scalar (DrinfeldCenter.halfBraiding (X ⊗ Y) U).hom =
      Pointed.scalar (DrinfeldCenter.halfBraiding X U).hom *
        Pointed.scalar (DrinfeldCenter.halfBraiding Y U).hom := by
  rw [DrinfeldCenter.halfBraiding_tensorObj]
  simp [mul_comm]

end Scalars

/-- The functor of two variables of a pairing: `(x, y)` goes to the unit object with the
half-braiding `c(y, -)`, and a pair of morphisms to the product of their scalars. -/
def functor : Pointed (Pointed.trivialBichar G R) × Pointed (Pointed.trivialBichar G R) ⥤
    DrinfeldCenter (Pointed (Pointed.trivialBichar H R)) where
  obj x := obj c x.2.deg
  map {x y} f := homOfScalar c (Pointed.scalar f.1 * Pointed.scalar f.2) (fun u => by
    by_cases h : x.2.deg = y.2.deg
    · rw [h, mul_comm]
    · rw [Pointed.scalar_eq_zero f.2 h, mul_zero, zero_mul, mul_zero])
  map_id x := hom_ext (by
    change (1 : R) * 1 = 1
    exact one_mul 1)
  map_comp f g := hom_ext (by
    rw [scalar_forget_homOfScalar, Functor.map_comp, Pointed.scalar_comp,
      scalar_forget_homOfScalar, scalar_forget_homOfScalar]
    change Pointed.scalar f.1 * Pointed.scalar g.1 * (Pointed.scalar f.2 * Pointed.scalar g.2) = _
    ring)

/-- The isomorphism from the unit object of the centre to the value at the unit. -/
def unitIso : 𝟙_ (DrinfeldCenter (Pointed (Pointed.trivialBichar H R))) ≅
    (functor c).obj (𝟙_ _) where
  hom := DrinfeldCenter.homMk (X := 𝟙_ _) (Y := obj c 0) (Pointed.ofScalar 1 rfl)
    (fun U => Pointed.hom_ext (by
      simp [DrinfeldCenter.halfBraiding_unit, c.zero_left]))
  inv := DrinfeldCenter.homMk (X := obj c 0) (Y := 𝟙_ _) (Pointed.ofScalar 1 rfl)
    (fun U => Pointed.hom_ext (by
      simp [DrinfeldCenter.halfBraiding_unit, c.zero_left]))
  hom_inv_id := hom_ext (one_mul 1)
  inv_hom_id := hom_ext (one_mul 1)

/-- The tensorator commutes with the half-braidings. -/
theorem comm_tensorIso (x y : G) (U : Pointed (Pointed.trivialBichar H R)) :
    (Pointed.ofScalar 1 (add_zero 0) :
        (DrinfeldCenter.forget _).obj (obj c x ⊗ obj c y) ⟶
          (DrinfeldCenter.forget _).obj (obj c (x + y))) ▷ U ≫
        (DrinfeldCenter.halfBraiding (obj c (x + y)) U).hom =
      (DrinfeldCenter.halfBraiding (obj c x ⊗ obj c y) U).hom ≫
        U ◁ Pointed.ofScalar 1 (add_zero 0) := by
  apply Pointed.hom_ext
  change 1 * (c.toFun (x + y) U.deg : R) =
    Pointed.scalar (DrinfeldCenter.halfBraiding (obj c x ⊗ obj c y) U).hom * 1
  rw [scalar_halfBraiding_tensor, scalar_halfBraiding_obj, scalar_halfBraiding_obj,
    c.map_add_left, Units.val_mul]
  ring

/-- The inverse tensorator commutes with the half-braidings. -/
theorem comm_tensorIso_inv (x y : G) (U : Pointed (Pointed.trivialBichar H R)) :
    (Pointed.ofScalar 1 (add_zero 0).symm :
        (DrinfeldCenter.forget _).obj (obj c (x + y)) ⟶
          (DrinfeldCenter.forget _).obj (obj c x ⊗ obj c y)) ▷ U ≫
        (DrinfeldCenter.halfBraiding (obj c x ⊗ obj c y) U).hom =
      (DrinfeldCenter.halfBraiding (obj c (x + y)) U).hom ≫
        U ◁ Pointed.ofScalar 1 (add_zero 0).symm := by
  apply Pointed.hom_ext
  change 1 * Pointed.scalar (DrinfeldCenter.halfBraiding (obj c x ⊗ obj c y) U).hom =
    (c.toFun (x + y) U.deg : R) * 1
  rw [scalar_halfBraiding_tensor, scalar_halfBraiding_obj, scalar_halfBraiding_obj,
    c.map_add_left, Units.val_mul]
  ring

/-- The isomorphism from the tensor product of two values to the value at the tensor product. -/
def tensorIso (x y : Pointed (Pointed.trivialBichar G R) × Pointed (Pointed.trivialBichar G R)) :
    (functor c).obj x ⊗ (functor c).obj y ≅ (functor c).obj (x ⊗ y) where
  hom := DrinfeldCenter.homMk (X := obj c x.2.deg ⊗ obj c y.2.deg)
    (Y := obj c (x.2.deg + y.2.deg)) (Pointed.ofScalar 1 (add_zero 0))
    (fun U => comm_tensorIso c x.2.deg y.2.deg U)
  inv := DrinfeldCenter.homMk (X := obj c (x.2.deg + y.2.deg))
    (Y := obj c x.2.deg ⊗ obj c y.2.deg) (Pointed.ofScalar 1 (add_zero 0).symm)
    (fun U => comm_tensorIso_inv c x.2.deg y.2.deg U)
  hom_inv_id := hom_ext (one_mul 1)
  inv_hom_id := hom_ext (one_mul 1)

/-- The monoidal structure of the functor of a pairing: all structure scalars are one. -/
@[instance_reducible]
def monoidal : (functor c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso c
      μIso := tensorIso c
      μIso_hom_natural_left := fun {x y} f z => hom_ext (by
        change (Pointed.scalar f.1 * Pointed.scalar f.2) * 1 =
          1 * (Pointed.scalar f.1 * Pointed.scalar f.2)
        ring)
      μIso_hom_natural_right := fun z {x y} f => hom_ext (by
        change (Pointed.scalar f.1 * Pointed.scalar f.2) * 1 =
          1 * (Pointed.scalar f.1 * Pointed.scalar f.2)
        ring)
      associativity := fun x y z => hom_ext (by
        change (1 : R) * (1 * (1 * 1)) = 1 * (1 * 1)
        ring)
      left_unitality := fun x => hom_ext (by
        change (1 : R) = 1 * (1 * (1 * 1))
        ring)
      right_unitality := fun x => hom_ext (by
        change (1 : R) = 1 * (1 * (1 * 1))
        ring) }

/-- The functor of a pairing is braided for the reversed trivial braiding on the first factor
and the trivial braiding on the second. -/
theorem isProdBraided_reverse :
    @IsProdBraided (Pointed (Pointed.trivialBichar G R)) _ _ (reverseBraiding _)
      (Pointed (Pointed.trivialBichar G R)) _ _ _
      (DrinfeldCenter (Pointed (Pointed.trivialBichar H R))) _ _ _ (functor c) (monoidal c) :=
  fun X X' Y Y' => hom_ext (by
    change (1 : R) * ((((1 : Rˣ)⁻¹ : Rˣ) : R) * ((1 : Rˣ) : R)) = (c.toFun Y.deg 0 : R) * 1
    simp [c.zero_right])

/-- The functor of a pairing is additive in the first variable. -/
theorem additive_left (y : Pointed (Pointed.trivialBichar G R)) :
    (Prod.sectL _ y ⋙ functor c).Additive :=
  ⟨fun {_ _ f g} => hom_ext (by
    change (Pointed.scalar f + Pointed.scalar g) * 1 =
      Pointed.scalar f * 1 + Pointed.scalar g * 1
    ring)⟩

/-- The functor of a pairing is additive in the second variable. -/
theorem additive_right (x : Pointed (Pointed.trivialBichar G R)) :
    (Prod.sectR x _ ⋙ functor c).Additive :=
  ⟨fun {_ _ f g} => hom_ext (by
    change 1 * (Pointed.scalar f + Pointed.scalar g) =
      1 * Pointed.scalar f + 1 * Pointed.scalar g
    ring)⟩

/-- The functor of a pairing is linear in the first variable. -/
theorem linear_left (y : Pointed (Pointed.trivialBichar G R)) :
    (Prod.sectL _ y ⋙ functor c).Linear R :=
  { map_smul := fun f r => hom_ext (by
      change (r * Pointed.scalar f) * 1 = r * (Pointed.scalar f * 1)
      ring) }

/-- The functor of a pairing is linear in the second variable. -/
theorem linear_right (x : Pointed (Pointed.trivialBichar G R)) :
    (Prod.sectR x _ ⋙ functor c).Linear R :=
  { map_smul := fun f r => hom_ext (by
      change 1 * (r * Pointed.scalar f) = r * (1 * Pointed.scalar f)
      ring) }

end UnitTwist

end TensorCat
