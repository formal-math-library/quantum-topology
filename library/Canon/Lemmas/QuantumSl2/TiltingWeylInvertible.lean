/-
The range of highest weights whose quantum integers do not vanish.
-/
import Canon.Lemmas.QuantumSl2.TiltingWeyl

/-!
# Weyl modules with invertible quantum integers

Let `q` be a unit of a field and `n` a natural number such that the quantum integers
`[1], …, [n]` at `q` do not vanish.  Then the Weyl module `V_n` with its divided powers is a
tilting module (`QuantumSl2.isTilting_weyl_of_qInt_ne_zero`).  When `q ^ 2` is a primitive root of
unity of order `ℓ ≥ 2` the hypothesis says `n < ℓ` (`QuantumSl2.qInt_sq_ne_zero_of_lt`,
`QuantumSl2.lt_of_qInt_sq_ne_zero`).
-/

namespace QuantumSl2

universe u

variable {k : Type u} [Field k]

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2` and the quantum integers
`[1], …, [n]` at `q = s ^ 2` do not vanish, then `n < ℓ`. -/
theorem lt_of_qInt_sq_ne_zero {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {n : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) : n < ℓ := by
  by_contra hn
  exact h ℓ (by omega) (by omega)
    ((FundamentalQuotient.qInt_sq_eq_zero_iff_dvd hℓ hs ℓ).mpr dvd_rfl)

end QuantumSl2
