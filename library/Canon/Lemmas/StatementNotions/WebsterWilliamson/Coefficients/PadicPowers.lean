import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.PadicExtension
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Powers of `ℓ`-adic integers

The integers of the field of `ℓ`-adic numbers, as the smallest field between it and its algebraic
closure, are the `ℓ`-adic integers.

## Main results

* `StatementNotions.WebsterWilliamson.exists_algebraMap_eq`: the integers of the smallest field.
* `StatementNotions.WebsterWilliamson.pow_ne_intCast`: numbers that are no powers.
-/

namespace StatementNotions.WebsterWilliamson

/-- The ring of `ℓ`-adic integers is integrally closed. -/
theorem exists_algebraMap_eq {ℓ : ℕ} [Fact ℓ.Prime]
    (x : integralClosure ℤ_[ℓ] (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) :
    ∃ z : ℤ_[ℓ], algebraMap ℤ_[ℓ] _ z = x := by
  obtain ⟨⟨x, hx⟩, hx'⟩ := x
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((isIntegral_algebraMap_iff
    (algebraMap ℚ_[ℓ] (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))).injective).1 hx')
  exact ⟨z, rfl⟩

/-- A number is no power of an `ℓ`-adic integer, if it is none modulo `ℓ`. -/
theorem pow_ne_intCast {ℓ : ℕ} [Fact ℓ.Prime] {c : ℤ} {n : ℕ} (h : ∀ a : ZMod ℓ, a ^ n ≠ c)
    (x : integralClosure ℤ_[ℓ] (⊥ : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))) :
    x ^ n ≠ c := fun hx ↦ by
  obtain ⟨y, rfl⟩ := exists_algebraMap_eq x
  let B : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) := ⊥
  have hB : Function.Injective (algebraMap ℤ_[ℓ] (integralClosure ℤ_[ℓ] B)) :=
    .of_comp (f := Subtype.val) ((algebraMap ℚ_[ℓ] B).injective.comp Subtype.val_injective)
  have hy : y ^ n = c := hB (by rw [map_pow, hx, map_intCast])
  exact h (PadicInt.toZMod y) (by rw [← map_pow, hy, map_intCast])

end StatementNotions.WebsterWilliamson
