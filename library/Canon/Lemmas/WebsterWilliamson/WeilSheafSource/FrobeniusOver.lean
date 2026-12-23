import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Frobenius morphism is linear

The Frobenius morphism of a scheme over a field with `q` elements raises functions to the power `q`.
It is a morphism over the field, where this power is the identity.

## Main results

* `WebsterWilliamson.frobeniusOver_appTop`
* `WebsterWilliamson.frobeniusOver_comp_self`
-/

open CategoryTheory AlgebraicGeometry

namespace WebsterWilliamson

variable (p : ℕ) [Fact p.Prime]

theorem iterateFrobenius_appTop (X : Scheme.{0}) (h : (p : Γ(X, ⊤)) = 0) (n : ℕ) (a : Γ(X, ⊤)) :
    (X.iterateFrobenius p h n).appTop.hom a = a ^ p ^ n := by
  induction n generalizing a with
  | zero =>
    have h' : X.iterateFrobenius p h 0 = 𝟙 X := pow_zero (End.of (X.absoluteFrobenius p h))
    rw [h', Scheme.Hom.id_appTop, pow_zero, pow_one]
    rfl
  | succ n ih =>
    have h' : X.iterateFrobenius p h (n + 1) = X.absoluteFrobenius p h ≫ X.iterateFrobenius p h n :=
      pow_succ (End.of (X.absoluteFrobenius p h)) n
    rw [h', Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ih, map_pow,
      pow_succ, mul_comm, pow_mul]
    rfl

variable {k : Type} [Field k] [Fintype k] [CharP k p] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))

/-- The Frobenius morphism raises functions to the power `q`. -/
theorem frobeniusOver_appTop (a : Γ(X, ⊤)) :
    (Scheme.frobeniusOver p s).appTop.hom a = a ^ Fintype.card k := by
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  rw [Scheme.frobeniusOver, iterateFrobenius_appTop, hn, Nat.log_pow (Fact.out : p.Prime).one_lt]

/-- The Frobenius morphism of a scheme over a finite field is a morphism over the field. -/
theorem frobeniusOver_comp_self : Scheme.frobeniusOver p s ≫ s = s := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
  have h : a ^ Fintype.card k = a := by
    rw [← (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).hom).injective.eq_iff,
      map_pow]
    exact FiniteField.pow_card _
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, frobeniusOver_appTop,
    ← map_pow, h]

end WebsterWilliamson
