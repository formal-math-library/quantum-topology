/-
Common multiples in free algebras and quaternion rings.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Quaternion

/-!
# Common multiples

Facts about common left and right multiples of two elements of a ring, stated without any
packaged Ore predicate, so that tests and counter-proofs for `IsOreDomain` can share them.
The Noetherian case (Goodearl–Warfield, Corollary 6.7) is in
`Canon.Lemmas.RingTheory.NoetherianOre`.

* `FreeAlgebra.eq_zero_of_ι_mul_eq_ι_mul`, `FreeAlgebra.eq_zero_of_mul_ι_eq_mul_ι`: two distinct
  generators of a free algebra have no nonzero common multiple, on either side.
* `Quaternion.mul_star_mul_eq_mul_mul_star`, `Quaternion.star_mul_mul_eq_mul_star_mul`: explicit
  common multiples in a quaternion ring, coming from the central norm.
-/

namespace MonoidAlgebra

/-- In the monoid algebra of a free monoid, a left multiple of one letter which is also a left
multiple of another letter has zero cofactor: words beginning with `x` and with `y` differ. -/
theorem eq_zero_of_single_of_mul_eq_single_of_mul {R X : Type*} [Semiring R]
    {x y : X} (hxy : x ≠ y) {c d : MonoidAlgebra R (FreeMonoid X)}
    (h : single (FreeMonoid.of x) (1 : R) * c = single (FreeMonoid.of y) (1 : R) * d) :
    c = 0 := by
  ext w
  have h1 : (single (FreeMonoid.of x) (1 : R) * c).coeff (FreeMonoid.of x * w) = 1 * c.coeff w :=
    coeff_single_mul_eq_mul_coeff w (fun m' _ => mul_right_inj _)
  have h2 : (single (FreeMonoid.of y) (1 : R) * d).coeff (FreeMonoid.of x * w) = 0 := by
    apply coeff_single_mul_of_forall_mul_ne
    intro u hu
    have := congrArg (fun l => (FreeMonoid.toList l).head?) hu
    simp at this
    exact hxy this.symm
  rw [h, h2, one_mul] at h1
  simpa using h1.symm

/-- In the monoid algebra of a free monoid, a right multiple of one letter which is also a right
multiple of another letter has zero cofactor: words ending with `x` and with `y` differ. -/
theorem eq_zero_of_mul_single_of_eq_mul_single_of {R X : Type*} [Semiring R]
    {x y : X} (hxy : x ≠ y) {c d : MonoidAlgebra R (FreeMonoid X)}
    (h : c * single (FreeMonoid.of x) (1 : R) = d * single (FreeMonoid.of y) (1 : R)) :
    c = 0 := by
  ext w
  have h1 : (c * single (FreeMonoid.of x) (1 : R)).coeff (w * FreeMonoid.of x) = c.coeff w * 1 :=
    coeff_mul_single_eq_coeff_mul w (fun m' _ => mul_left_inj _)
  have h2 : (d * single (FreeMonoid.of y) (1 : R)).coeff (w * FreeMonoid.of x) = 0 := by
    apply coeff_mul_single_of_forall_mul_ne
    intro u hu
    have := congrArg (fun l => (FreeMonoid.toList l).getLast?) hu
    simp at this
    exact hxy this.symm
  rw [h, h2, mul_one] at h1
  simpa using h1.symm

end MonoidAlgebra

namespace FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- The identification of the free algebra with the monoid algebra of the free monoid sends a
generator to the corresponding one-letter word. -/
theorem equivMonoidAlgebraFreeMonoid_ι (x : X) :
    equivMonoidAlgebraFreeMonoid (ι R x) = MonoidAlgebra.single (FreeMonoid.of x) (1 : R) :=
  lift_ι_apply _ _

/-- Two distinct generators `x ≠ y` of a free algebra have no common right multiple other
than zero: `ι x * c = ι y * d` forces `c = 0` and `d = 0`. -/
theorem eq_zero_of_ι_mul_eq_ι_mul {x y : X} (hxy : x ≠ y) {c d : FreeAlgebra R X}
    (h : ι R x * c = ι R y * d) : c = 0 ∧ d = 0 := by
  have key : ∀ {x y : X}, x ≠ y → ∀ {c d : FreeAlgebra R X}, ι R x * c = ι R y * d → c = 0 := by
    intro x y hxy c d h
    have h' := congrArg (equivMonoidAlgebraFreeMonoid (R := R) (X := X)) h
    rw [map_mul, map_mul, equivMonoidAlgebraFreeMonoid_ι, equivMonoidAlgebraFreeMonoid_ι] at h'
    have := MonoidAlgebra.eq_zero_of_single_of_mul_eq_single_of_mul hxy h'
    exact (map_eq_zero_iff _ (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).injective).mp this
  exact ⟨key hxy h, key hxy.symm h.symm⟩

/-- Two distinct generators `x ≠ y` of a free algebra have no common left multiple other
than zero: `c * ι x = d * ι y` forces `c = 0` and `d = 0`. -/
theorem eq_zero_of_mul_ι_eq_mul_ι {x y : X} (hxy : x ≠ y) {c d : FreeAlgebra R X}
    (h : c * ι R x = d * ι R y) : c = 0 ∧ d = 0 := by
  have key : ∀ {x y : X}, x ≠ y → ∀ {c d : FreeAlgebra R X}, c * ι R x = d * ι R y → c = 0 := by
    intro x y hxy c d h
    have h' := congrArg (equivMonoidAlgebraFreeMonoid (R := R) (X := X)) h
    rw [map_mul, map_mul, equivMonoidAlgebraFreeMonoid_ι, equivMonoidAlgebraFreeMonoid_ι] at h'
    have := MonoidAlgebra.eq_zero_of_mul_single_of_eq_mul_single_of hxy h'
    exact (map_eq_zero_iff _ (equivMonoidAlgebraFreeMonoid (R := R) (X := X)).injective).mp this
  exact ⟨key hxy h, key hxy.symm h.symm⟩

end FreeAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

/-- An explicit common right multiple of two quaternions: `a * (star a * b) = b * (a * star a)`,
because the norm `a * star a` is central. -/
theorem mul_star_mul_eq_mul_mul_star (a b : ℍ[R]) : a * (star a * b) = b * (a * star a) := by
  rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.coe_commutes]

/-- An explicit common left multiple of two quaternions: `(b * star a) * a = (star a * a) * b`,
because the norm `star a * a` is central. -/
theorem star_mul_mul_eq_mul_star_mul (a b : ℍ[R]) : (b * star a) * a = (star a * a) * b := by
  rw [mul_assoc, Quaternion.star_mul_self, Quaternion.coe_commutes]

end Quaternion
