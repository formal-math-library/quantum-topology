/-
Polynomial identities that are not monic multilinear identities of least size.
-/
import Canon.Lemmas.RingTheory.OverCenter
import Mathlib.Data.ZMod.Basic

/-!
# Polynomial identities off the definition of the PI degree

The PI degree of a ring is half the least number of variables of a monic multilinear polynomial
identity with integer coefficients.  This file records identities that show what each of the
three conditions is for.

* `FreeAlgebra.isPolynomialIdentity_of_forall_lift_eq_zero`: a polynomial is an identity of a ring
  once all its values on the ring vanish.
* `FreeAlgebra.IsPolynomialIdentity.quotient`: an identity of a ring is one of each of its
  quotients.
* `FreeAlgebra.ofNat_two_ne_zero`, `FreeAlgebra.isPolynomialIdentity_ofNat_two`: the constant `2`
  is a nonzero polynomial, not monic, and an identity of every ring in which `2 = 0`.
* `FreeAlgebra.monic_idempotentPoly`, `FreeAlgebra.isPolynomialIdentity_idempotentPoly`:
  `x₀² - x₀` is monic, not multilinear, and an identity of every ring of idempotents.
* `FreeAlgebra.isMultilinear_commutatorTail`, `FreeAlgebra.monic_commutatorTail`,
  `FreeAlgebra.isPolynomialIdentity_commutatorTail`: `(x₀x₁ - x₁x₀)x₂x₃` is a monic multilinear
  identity of every commutative ring, in four variables where two suffice.
-/

namespace FreeAlgebra

/-- A polynomial all of whose values on a ring vanish is a polynomial identity of the ring. -/
theorem isPolynomialIdentity_of_forall_lift_eq_zero {X R : Type*} [Ring R] {f : FreeAlgebra ℤ X}
    (h : ∀ r : X → R, lift ℤ r f = 0) : IsPolynomialIdentity R f := by
  show evalSet R f = {0}
  ext x
  simp only [evalSet, Set.mem_range, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨r, rfl⟩; exact h r, by rintro rfl; exact ⟨fun _ => 0, h _⟩⟩

/-- All values of a polynomial identity of a ring vanish. -/
theorem IsPolynomialIdentity.lift_eq_zero {X R : Type*} [Ring R] {f : FreeAlgebra ℤ X}
    (h : IsPolynomialIdentity R f) (r : X → R) : lift ℤ r f = 0 := by
  have hmem : lift ℤ r f ∈ evalSet R f := ⟨r, rfl⟩
  have h' : evalSet R f = {0} := h
  rw [h'] at hmem
  exact hmem

/-- A polynomial identity of a ring is a polynomial identity of each of its quotients. -/
theorem IsPolynomialIdentity.quotient {X R : Type*} [Ring R] {f : FreeAlgebra ℤ X}
    (h : IsPolynomialIdentity R f) (I : TwoSidedIdeal R) :
    IsPolynomialIdentity I.ringCon.Quotient f := by
  refine isPolynomialIdentity_of_forall_lift_eq_zero fun r => ?_
  choose a ha using fun x => I.ringCon.mk'_surjective (r x)
  have hcomp : lift ℤ r = (I.ringCon.mk'.toIntAlgHom).comp (lift ℤ a) := by
    ext x
    show lift ℤ r (ι ℤ x) = I.ringCon.mk' (lift ℤ a (ι ℤ x))
    rw [lift_ι_apply, lift_ι_apply, ha]
  refine (AlgHom.congr_fun hcomp f).trans ?_
  show I.ringCon.mk' (lift ℤ a f) = 0
  rw [h.lift_eq_zero a, map_zero]

/-- The constant polynomial `2` is not the zero polynomial. -/
theorem ofNat_two_ne_zero (X : Type*) : (2 : FreeAlgebra ℤ X) ≠ 0 := by
  intro h
  have h2 := congrArg (algebraMapInv (R := ℤ) (X := X)) h
  rw [map_ofNat, map_zero] at h2
  exact two_ne_zero h2

/-- The constant polynomial `2` is an identity of every ring in which `2 = 0`. -/
theorem isPolynomialIdentity_ofNat_two {X R : Type*} [Ring R] (h2 : (2 : R) = 0) :
    IsPolynomialIdentity R (2 : FreeAlgebra ℤ X) :=
  isPolynomialIdentity_of_forall_lift_eq_zero fun r => by rw [map_ofNat, h2]

/-- The polynomial `x₀² - x₀` in `ℤ⟨x₀⟩`. -/
noncomputable def idempotentPoly : FreeAlgebra ℤ (Fin 1) :=
  ι ℤ 0 * ι ℤ 0 - ι ℤ 0

/-- The coefficients of `x₀² - x₀` are `1` on the word `x₀x₀` and `-1` on the word `x₀`. -/
theorem coeff_idempotentPoly :
    (equivMonoidAlgebraFreeMonoid idempotentPoly).coeff =
      Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 0 : FreeMonoid (Fin 1)) 1 -
        Finsupp.single (FreeMonoid.of 0) 1 := by
  simp only [idempotentPoly, map_sub, map_mul, equivMonoidAlgebraFreeMonoid_ι_int,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_sub,
    MonoidAlgebra.coeff_single]

/-- `x₀² - x₀` is monic: the word `x₀x₀` has coefficient `1` and no monomial is longer. -/
theorem monic_idempotentPoly : Monic idempotentPoly := by
  refine ⟨FreeMonoid.of 0 * FreeMonoid.of 0, ?_, fun v hv => ?_⟩
  · rw [coeff_idempotentPoly]
    simp
  · rw [coeff_idempotentPoly, Finsupp.mem_support_iff] at hv
    have hv' : v = FreeMonoid.of 0 * FreeMonoid.of 0 ∨ v = FreeMonoid.of 0 := by
      by_contra hno
      push Not at hno
      exact hv (by simp [hno.1.symm, hno.2.symm])
    rcases hv' with rfl | rfl <;> simp

/-- `x₀² - x₀` is an identity of every ring all of whose elements are idempotent. -/
theorem isPolynomialIdentity_idempotentPoly {R : Type*} [Ring R] (h : ∀ a : R, a * a = a) :
    IsPolynomialIdentity R idempotentPoly :=
  isPolynomialIdentity_of_forall_lift_eq_zero fun r => by
    simp only [idempotentPoly, map_sub, map_mul, lift_ι_apply]
    rw [h, sub_self]

/-- The polynomial `(x₀x₁ - x₁x₀)x₂x₃` in `ℤ⟨x₀, x₁, x₂, x₃⟩`. -/
noncomputable def commutatorTail : FreeAlgebra ℤ (Fin 4) :=
  (ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0) * ι ℤ 2 * ι ℤ 3

/-- The coefficients of `(x₀x₁ - x₁x₀)x₂x₃` are `1` on the word `x₀x₁x₂x₃` and `-1` on the word
`x₁x₀x₂x₃`. -/
theorem coeff_commutatorTail :
    (equivMonoidAlgebraFreeMonoid commutatorTail).coeff =
      Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 * FreeMonoid.of 3 :
          FreeMonoid (Fin 4)) 1 -
        Finsupp.single (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.of 3)
          1 := by
  simp only [commutatorTail, map_sub, map_mul, equivMonoidAlgebraFreeMonoid_ι_int,
    MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one, sub_mul,
    MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]

/-- The monomials of `(x₀x₁ - x₁x₀)x₂x₃` are the words `x₀x₁x₂x₃` and `x₁x₀x₂x₃`. -/
theorem mem_support_commutatorTail {v : FreeMonoid (Fin 4)}
    (hv : v ∈ (equivMonoidAlgebraFreeMonoid commutatorTail).coeff.support) :
    v = FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 * FreeMonoid.of 3 ∨
      v = FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.of 3 := by
  rw [coeff_commutatorTail, Finsupp.mem_support_iff] at hv
  by_contra hno
  push Not at hno
  exact hv (by simp [hno.1.symm, hno.2.symm])

/-- `(x₀x₁ - x₁x₀)x₂x₃` is multilinear. -/
theorem isMultilinear_commutatorTail : IsMultilinear commutatorTail := by
  intro i v hv
  rcases mem_support_commutatorTail hv with rfl | rfl <;> fin_cases i <;> decide

/-- `(x₀x₁ - x₁x₀)x₂x₃` is monic: the word `x₀x₁x₂x₃` has coefficient `1` and both monomials
have length four. -/
theorem monic_commutatorTail : Monic commutatorTail := by
  have hne : (FreeMonoid.of 1 * FreeMonoid.of 0 * FreeMonoid.of 2 * FreeMonoid.of 3 :
      FreeMonoid (Fin 4)) ≠
        FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 * FreeMonoid.of 3 := by
    intro h
    have := congrArg FreeMonoid.toList h
    simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at this
  refine ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2 * FreeMonoid.of 3, ?_, fun v hv => ?_⟩
  · rw [coeff_commutatorTail]
    simp [hne]
  · rcases mem_support_commutatorTail hv with rfl | rfl <;> decide

/-- `(x₀x₁ - x₁x₀)x₂x₃` is an identity of every ring in which all elements commute. -/
theorem isPolynomialIdentity_commutatorTail {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) :
    IsPolynomialIdentity R commutatorTail :=
  isPolynomialIdentity_of_forall_lift_eq_zero fun r => by
    simp only [commutatorTail, map_sub, map_mul, lift_ι_apply]
    rw [hc (r 0) (r 1), sub_self, zero_mul, zero_mul]

end FreeAlgebra
