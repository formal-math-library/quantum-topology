/-
Double braidings in the pointed category of a pairing of signs.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedMonodromy
import Canon.TensorCat.Centralizer

/-!
# Double braidings in the pointed category of a pairing of signs

For a pairing of signs `s` on a group, multiplicative in each variable, and a commutative ring
`R` of characteristic zero, the double braiding of the objects of degrees `x` and `a` of the
pointed category of the bicharacter `TensorCat.Bicharacter.ofSign R s` is the sign
`s x a * s a x`.

* `TensorCat.Bicharacter.ofSign_mul_eq_one_iff`: the product of two values of the bicharacter is
  `1` exactly when the product of the signs is.
* `TensorCat.Pointed.centralize_ofSign_iff`: two objects centralize each other exactly when
  `s x a * s a x = 1`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {G : Type u} [AddCommGroup G] (R : Type v) [CommRing R] [CharZero R]

/-- Over a ring of characteristic zero, the product of the values at `(x, a)` and `(a, x)` of
the bicharacter of a pairing of signs is `1` exactly when the product of the two signs is. -/
theorem Bicharacter.ofSign_mul_eq_one_iff (s : G → G → ℤˣ)
    (h₁ : ∀ x y z, s (x + y) z = s x z * s y z) (h₂ : ∀ x y z, s x (y + z) = s x y * s x z)
    (x a : G) :
    (Bicharacter.ofSign R s h₁ h₂).toFun x a * (Bicharacter.ofSign R s h₁ h₂).toFun a x = 1 ↔
      s x a * s a x = 1 := by
  have hinj : Function.Injective (Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R)) :=
    Units.map_injective Int.cast_injective
  show Units.map _ (s x a) * Units.map _ (s a x) = 1 ↔ _
  rw [← map_mul, ← map_one (Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R))]
  exact hinj.eq_iff

/-- Over a ring of characteristic zero, two objects of the pointed category of a pairing of
signs centralize each other exactly when the product of the two signs of their degrees
is `1`. -/
theorem Pointed.centralize_ofSign_iff (s : G → G → ℤˣ)
    (h₁ : ∀ x y z, s (x + y) z = s x z * s y z) (h₂ : ∀ x y z, s x (y + z) = s x y * s x z)
    (x a : Pointed (Bicharacter.ofSign R s h₁ h₂)) :
    Centralize x a ↔ s x.deg a.deg * s a.deg x.deg = 1 :=
  (Pointed.doubleBraiding_eq_id_iff x a).trans
    (Bicharacter.ofSign_mul_eq_one_iff R s h₁ h₂ x.deg a.deg)

end TensorCat
