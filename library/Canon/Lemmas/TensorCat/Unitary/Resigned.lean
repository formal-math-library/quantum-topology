import Canon.Lemmas.TensorCat.Unitary.Resign

/-!
# A category with its dagger re-signed

For a `ℂ`-linear category `C` with a dagger and signs `s X = ±1` of its objects,
`TensorCat.Resigned C s` is a copy of `C`: the same objects, morphisms, linear structure and
tensor product, with the dagger of `C` re-signed by `s` (`TensorCat.DaggerCategory.resign`), for
which the adjoint of `f : X ⟶ Y` is `(s X * s Y) • f†`. The copy lets one speak of `C` with two
daggers at once.

## Main definitions

* `TensorCat.Resigned C s`: the category `C` with its dagger re-signed by `s`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A copy of the category `C` that carries the dagger of `C` re-signed by the signs `s` of the
objects: the adjoint of `f : X ⟶ Y` is `(s X * s Y) • f†`. Its objects, morphisms, linear
structure and tensor product are those of `C`. -/
def Resigned (C : Type u) (_s : C → ℤˣ) : Type u :=
  C

namespace Resigned

variable {C : Type u} [Category.{v} C] (s : C → ℤˣ)

/-- The category structure of `Resigned C s` is that of `C`. -/
instance : Category.{v} (Resigned C s) :=
  inferInstanceAs (Category.{v} C)

/-- The additive structure of `Resigned C s` is that of `C`. -/
instance [Preadditive C] : Preadditive (Resigned C s) :=
  inferInstanceAs (Preadditive C)

/-- The `ℂ`-linear structure of `Resigned C s` is that of `C`. -/
instance [Preadditive C] [Linear ℂ C] : Linear ℂ (Resigned C s) :=
  inferInstanceAs (Linear ℂ C)

/-- The tensor product of `Resigned C s` is that of `C`. -/
instance [MonoidalCategory C] : MonoidalCategory (Resigned C s) :=
  inferInstanceAs (MonoidalCategory C)

variable [Preadditive C] [Linear ℂ C] [d : DaggerCategory C]

/-- The dagger of `Resigned C s` is the dagger of `C` re-signed by `s`. -/
instance : DaggerCategory (Resigned C s) :=
  d.resign s

/-- The adjoint of `f : X ⟶ Y` in `Resigned C s` is `(s X * s Y) • f†`. -/
theorem dagger_eq {X Y : C} (f : X ⟶ Y) :
    DaggerCategory.dagger (C := Resigned C s) f = (((s X * s Y : ℤˣ) : ℤ) : ℂ) • d.dagger f :=
  rfl

end Resigned

end TensorCat
