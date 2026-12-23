import Canon.Lemmas.TuraevViro.Complement
import Canon.Published3.QuantumGroup.RacahTerm

/-!
# The terms of the quantum `6j`-symbols of Turaev and Viro

The proofs on the invariants of Turaev and Viro sum the terms of a quantum `6j`-symbol over the
numbers `z` between the half sums over the faces and those over the quadrilaterals. For these
numbers they are the official terms of Racah's sum, and for all others the official terms are `0`.
-/

namespace Published3.Links

/-- The term of a quantum `6j`-symbol with the number `z` is the official term of Racah's sum, for
`z` between the half sums `T a` over the faces and the half sums `Q b` over the quadrilaterals. -/
theorem sixJTerm_eq_racahTerm {K : Type*} [Field K] (v : Kˣ) (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) (z : ℕ)
    (hT : ∀ a, T a ≤ z) (hQ : ∀ b, z ≤ Q b) :
    TuraevViro.sixJTerm v (T 0) (T 1) (T 2) (T 3) (Q 0) (Q 1) (Q 2) z =
      racahTerm v (fun a => T a) (fun b => Q b) z := by
  have h {m n : ℕ} (h : n ≤ m) :
      reciprocalFactorial v ((m : ℤ) - n) = (QuantumGroup.qFactorial v (m - n))⁻¹ := by
    rw [← Nat.cast_sub h, reciprocalFactorial, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    rfl
  rw [racahTerm, Fin.prod_univ_four, Fin.prod_univ_three, h (hT 0), h (hT 1), h (hT 2), h (hT 3),
    h (hQ 0), h (hQ 1), h (hQ 2), TuraevViro.sixJTerm, div_eq_mul_inv]
  simp only [mul_inv, mul_assoc]
  rfl

end Published3.Links
