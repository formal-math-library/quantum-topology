import Canon.Lemmas.TensorCat.Pointed
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The constant functor at the unit object between pointed categories

For bicharacters `b` on `G` and `b'` on `H` with values in the units of one ring,
`TensorCat.Pointed.toUnit b b'` sends every object of the pointed category of `b` to the unit
object of the pointed category of `b'` and every morphism to its identity.  It is a braided
monoidal functor, with structure morphisms of scalar `1`, and it is not faithful: it forgets
the scalars of morphisms.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

variable {G H : Type u} {R : Type v} [AddCommGroup G] [AddCommGroup H] [CommRing R]
  (b : Bicharacter G R) (b' : Bicharacter H R)

/-- The constant functor at the unit object between the pointed categories of two bicharacters:
every object goes to the object of degree `0` and every morphism to its identity. -/
def toUnit : Pointed b ⥤ Pointed b' where
  obj _ := ⟨0⟩
  map _ := 𝟙 _

@[simp] theorem deg_toUnit_obj (x : Pointed b) : ((toUnit b b').obj x).deg = 0 := rfl

@[simp] theorem scalar_toUnit_map {x y : Pointed b} (f : x ⟶ y) :
    scalar ((toUnit b b').map f) = 1 := rfl

/-- The constant functor at the unit object is monoidal: its structure morphisms have scalar
`1`. -/
@[instance_reducible]
def toUnitMonoidal : (toUnit b b').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfUnit 1 rfl
      μIso := fun _ _ => isoOfUnit 1 (add_zero (0 : H))
      μIso_hom_natural_left := fun _ _ => hom_ext (by
        change (1 : R) * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (1 : R)
        rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext (by
        change (1 : R) * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (1 : R)
        rfl)
      associativity := fun _ _ _ => hom_ext (by
        change ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * (1 : R)) =
          (1 : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp)
      left_unitality := fun _ => hom_ext (by
        change (1 : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * (1 : R))
        simp)
      right_unitality := fun _ => hom_ext (by
        change (1 : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * (1 : R))
        simp) }

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The constant functor at the unit object is braided, for all bicharacters: the braiding of
the unit object with itself is the identity. -/
instance toUnitBraided : (toUnit b b').Braided :=
  letI := toUnitMonoidal b b'
  { braided := fun _ _ => hom_ext (by
      change ((1 : Rˣ) : R) * (1 : R) = ((b'.toFun 0 0 : Rˣ) : R) * ((1 : Rˣ) : R)
      rw [Bicharacter.zero_left]
      simp) }

end Pointed

end TensorCat
