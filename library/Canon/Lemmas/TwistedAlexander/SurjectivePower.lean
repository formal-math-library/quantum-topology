/-
Non-trivial classes as multiples of classes onto the integers.
-/
import Canon.Lemmas.TwistedAlexander.IntegerHom

/-!
# Classes as multiples of classes onto the integers

* `TwistedAlexanderB.exists_surjective_pow_eq`
-/

namespace TwistedAlexanderB

/-- A non-trivial class is a positive multiple of a class onto the integers. -/
theorem exists_surjective_pow_eq {H : Type*} [Group H] {φ : H →* Multiplicative ℤ} (hφ : φ ≠ 1) :
    ∃ (d : ℕ) (ψ : H →* Multiplicative ℤ), d ≠ 0 ∧ Function.Surjective ψ ∧ φ = ψ ^ d := by
  have hdvd := (forall_dvd_intVal_iff hφ (sSup (rootSet φ))).2 dvd_rfl
  refine ⟨_, divHom φ _ hdvd, (sSup_rootSet_pos hφ).ne', fun z => ?_,
    (divHom_pow φ _ hdvd).symm⟩
  obtain ⟨x, hx⟩ := exists_intVal_eq_sSup_rootSet hφ
  refine ⟨x ^ z.toAdd, Multiplicative.toAdd.injective ?_⟩
  show intVal (divHom φ _ hdvd) (x ^ z.toAdd) = z.toAdd
  rw [intVal_zpow, intVal_divHom, hx,
    Int.ediv_self (Int.natCast_ne_zero.2 (sSup_rootSet_pos hφ).ne'), mul_one]

end TwistedAlexanderB
