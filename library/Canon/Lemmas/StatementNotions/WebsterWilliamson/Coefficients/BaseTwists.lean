import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.FrobeniusAction

/-!
# Square roots of the number of elements of a finite field

Some finite extension of the field of `ℓ`-adic numbers has a square root of the number of elements
of a finite field. The powers of a square root are different.

## Main results

* `WebsterWilliamson.exists_squareRoot`: there is a square root in a finite extension of the field
  of `ℓ`-adic numbers.
* `WebsterWilliamson.squareRoot_zpow_injective`: its powers are different.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open QuotientStack

variable (k : Type) [Field k] [Fintype k]

/-- Some finite extension of the field of `ℓ`-adic numbers has a square root of the number of
elements of a finite field. -/
theorem exists_squareRoot (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E),
      Nonempty (SquareRoot E k) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card k : AlgebraicClosure ℚ_[ℓ]) two_pos
  let E := IntermediateField.adjoin ℚ_[ℓ] {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] x⟩
  have hy : y ^ 2 = Nat.card k := Subtype.ext hx
  have h : IsIntegral ℤ_[ℓ] (y ^ 2) :=
    hy ▸ map_natCast (algebraMap ℤ_[ℓ] E) (Nat.card k) ▸ isIntegral_algebraMap
  let z : IntegerRing E := ⟨y, h.of_pow two_pos⟩
  have hz : z ^ 2 = Nat.card k := Subtype.ext hy
  have h' : IsUnit (z ^ 2) := by
    rw [hz, ← map_natCast (algebraMap ℤ_[ℓ] (IntegerRing E))]
    exact (isUnit_natCard k ℓ).map _
  exact ⟨E, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    ⟨((isUnit_pow_iff two_ne_zero).1 h').unit, hz⟩⟩

variable {k} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The powers of a square root of the number of elements of a finite field are different. -/
theorem squareRoot_zpow_injective {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    (r : SquareRoot E k) : Function.Injective fun d : ℤ ↦ r.1 ^ d := by
  refine injective_zpow_iff_not_isOfFinOrder.2 fun h ↦ ?_
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (h.pow (n := 2))
  have h' : ((Nat.card k ^ n : ℕ) : IntegerRing E) = (1 : ℕ) := by
    rw [Nat.cast_pow, ← r.2, Nat.cast_one]
    exact congrArg Units.val h
  rw [Nat.cast_inj, Nat.pow_eq_one] at h'
  exact h'.elim Finite.one_lt_card.ne' hn.ne'

end WebsterWilliamson
