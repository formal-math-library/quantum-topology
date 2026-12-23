/-
Change of bicharacter for the pointed category of a bicharacter: a linear monoidal
equivalence that need not be braided.
-/
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Change of bicharacter for the pointed category

The pointed categories `TensorCat.Pointed b` and `TensorCat.Pointed b'` of two bicharacters
on the same group have the same objects, morphisms and tensor product, and differ only in
their braidings. The functor `TensorCat.Pointed.relabel b b'` that keeps degrees and scalars
is therefore a linear monoidal equivalence, with identity structure morphisms; it is braided
only when the two bicharacters agree.

For the group `ZMod 2` the file provides the bicharacter `(x, y) ↦ (-1) ^ (x y)`, whose
pointed category is the category of simple objects of super vector spaces, and the trivial
bicharacter. When `-1 ≠ 1` in the ring of scalars there is no faithful braided functor from
the first pointed category to the second: the braiding of the odd object with itself is `-1`
on one side and `1` on the other.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section Relabel

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b b' : Bicharacter G R)

/-- The functor between the pointed categories of two bicharacters on the same group that
keeps the degree of objects and the scalar of morphisms. -/
def relabel : Pointed b ⥤ Pointed b' where
  obj x := ⟨x.deg⟩
  map {_ _} f := ⟨scalar f, fun h => scalar_eq_zero f h⟩

@[simp] theorem deg_relabel_obj (x : Pointed b) : ((relabel b b').obj x).deg = x.deg := rfl

@[simp] theorem scalar_relabel_map {x y : Pointed b} (f : x ⟶ y) :
    scalar ((relabel b b').map f) = scalar f := rfl

instance relabel_additive : (relabel b b').Additive where
  map_add := hom_ext rfl

instance relabel_linear : (relabel b b').Linear R where
  map_smul _ _ := hom_ext rfl

instance relabel_faithful : (relabel b b').Faithful where
  map_injective h := hom_ext (congrArg scalar h)

instance relabel_full : (relabel b b').Full where
  map_surjective {_ _} f := ⟨⟨scalar f, fun h => scalar_eq_zero f h⟩, hom_ext rfl⟩

instance relabel_essSurj : (relabel b b').EssSurj where
  mem_essImage y := ⟨⟨y.deg⟩, ⟨Iso.refl _⟩⟩

/-- The change of bicharacter is an equivalence of categories. -/
instance relabel_isEquivalence : (relabel b b').IsEquivalence where

/-- The change of bicharacter is a monoidal functor: its structure morphisms have scalar
`1`. -/
@[instance_reducible]
def relabelMonoidal : (relabel b b').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfUnit 1 rfl
      μIso := fun _ _ => isoOfUnit 1 rfl
      μIso_hom_natural_left := fun f _ => hom_ext (by
        change scalar f * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar f
        simp)
      μIso_hom_natural_right := fun _ f => hom_ext (by
        change scalar f * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar f
        simp)
      associativity := fun _ _ _ => hom_ext (by
        change ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R)) =
          ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        rfl)
      left_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp)
      right_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp) }

end Relabel

section Parity

variable (R : Type v) [CommRing R]

/-- The sign `(-1) ^ (x y)` of two elements of `ZMod 2`, as an integer unit. -/
def paritySign (x y : ZMod 2) : ℤˣ := if x = 1 ∧ y = 1 then -1 else 1

theorem paritySign_add_left (x y z : ZMod 2) :
    paritySign (x + y) z = paritySign x z * paritySign y z := by
  revert x y z
  decide

theorem paritySign_add_right (x y z : ZMod 2) :
    paritySign x (y + z) = paritySign x y * paritySign x z := by
  revert x y z
  decide

/-- The bicharacter `(x, y) ↦ (-1) ^ (x y)` on `ZMod 2` with values in the units of `R`. -/
def parityBicharacter : Bicharacter (ZMod 2) R where
  toFun x y := Units.map (Int.castRingHom R : ℤ →* R) (paritySign x y)
  map_add_left x y z := by rw [paritySign_add_left, map_mul]
  map_add_right x y z := by rw [paritySign_add_right, map_mul]

/-- The parity bicharacter takes the value `-1` on the pair `(1, 1)`. -/
theorem parityBicharacter_one_one :
    (((parityBicharacter R).toFun 1 1 : Rˣ) : R) = -1 := by
  simp [parityBicharacter, paritySign]

/-- The trivial bicharacter on a group, with constant value `1`. -/
def trivialBicharacter (G : Type u) [AddCommGroup G] : Bicharacter G R where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

/-- In the pointed category of the trivial bicharacter every braiding of an object with
itself is the identity. -/
theorem braiding_trivialBicharacter_self {G : Type u} [AddCommGroup G]
    (y : Pointed (trivialBicharacter R G)) : (β_ y y).hom = 𝟙 (y ⊗ y) :=
  hom_ext (by rw [scalar_braiding_hom, scalar_id]; rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- When `-1 ≠ 1` in `R`, no faithful braided functor goes from the pointed category of the
parity bicharacter to the pointed category of the trivial bicharacter on `ZMod 2`. -/
theorem no_faithful_braided_parity_trivial (h : (-1 : R) ≠ 1)
    (F : Pointed (parityBicharacter R) ⥤ Pointed (trivialBicharacter R (ZMod 2)))
    [F.Braided] [F.Faithful] : False := by
  have h1 := F.map_braiding ⟨1⟩ ⟨1⟩
  rw [braiding_trivialBicharacter_self, Category.id_comp, Functor.Monoidal.δ_μ,
    ← F.map_id] at h1
  have h2 := congrArg scalar (F.map_injective h1)
  rw [scalar_braiding_hom, scalar_id, parityBicharacter_one_one] at h2
  exact h h2

end Parity

end Pointed

end TensorCat
