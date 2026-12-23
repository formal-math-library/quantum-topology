/-
The Leibniz rule on a commutative algebra.
-/
import Canon.Algebra.PDG.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of a commutative algebra

The derivations in the definition of a p-DG algebra are linear maps of an algebra that need not be
commutative.  On a commutative algebra they are the derivations of Mathlib.

This file contains a lemma only.
-/

namespace PDG

/-- On a commutative algebra, a linear map obeys the Leibniz rule if and only if it is the map of a
derivation in the sense of Mathlib, of exactly one. -/
theorem isLeibniz_iff_existsUnique_derivation {k B : Type*} [CommRing k] [CommRing B]
    [Algebra k B] (D : B →ₗ[k] B) :
    IsLeibniz D ↔ ∃! E : Derivation k B B, ∀ b, E b = D b := by
  constructor
  · intro h
    have hD (a b : B) : D (a * b) = a • D b + b • D a := by
      rw [h a b, smul_eq_mul, smul_eq_mul, mul_comm (D a), add_comm]
    exact ⟨.mk' D hD, fun _ => rfl, fun _ hE => Derivation.ext hE⟩
  · rintro ⟨E, hE, -⟩ a b
    rw [← hE, ← hE, ← hE, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

end PDG
