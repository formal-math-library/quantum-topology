/-
The PI-degree by the dimension over the field of fractions of the centre.
-/
import Canon.Lemmas.Unicity.AlmostAzumaya

/-!
# The PI-degree by a dimension

The PI-degree of a prime ring that is a finite module over its centre is the only natural number
whose square is the dimension of the ring over the field of fractions of its centre.
-/

open scoped TensorProduct

namespace Unicity

/-- **The PI-degree** of a prime ring `A`, a finite module over its centre `Z`, is the number `D`
with `D ^ 2 = dim (A ⊗ Q)` over the field of fractions `Q` of `Z`. -/
theorem piDegree_eq_iff {A : Type*} [Ring A] [Nontrivial A]
    (hp : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) [Module.Finite (Subring.center A) A]
    (D : ℕ) : Ring.piDegreeB A = D ↔ D ^ 2 = Module.finrank (FractionRing (Subring.center A))
      (FractionRing (Subring.center A) ⊗[Subring.center A] A) := by
  obtain ⟨N, -, h⟩ := exists_rankOverCenter_eq_sq hp
  have e : Module.finrank (FractionRing (Subring.center A))
      (FractionRing (Subring.center A) ⊗[Subring.center A] A) = N ^ 2 :=
    (congrArg Cardinal.toNat h).trans (Cardinal.toNat_natCast _)
  rw [piDegree_eq_of_rankOverCenter_eq h, e]
  exact eq_comm.trans (Nat.pow_left_injective (two_ne_zero)).eq_iff.symm

end Unicity
