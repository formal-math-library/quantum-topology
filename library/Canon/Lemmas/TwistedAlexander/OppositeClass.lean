/-
The divisibility of the opposite class.
-/
import Canon.TwistedAlexander.Divisibility

/-!
# The divisibility of the opposite class

The twisted Alexander polynomials of a class `φ` are orders of the homology for `φ⁻¹`.  The
divisibility in the degree formula does not see the difference.

* `TwistedAlexanderB.divisibility_inv_comp`: the classes `φ` and `φ⁻¹` have the same divisibility
  on every group that maps to the fundamental group.
-/

namespace TwistedAlexanderB

/-- A homomorphism to the integers and its opposite have the same divisibility, also after
composition with a homomorphism. -/
theorem divisibility_inv_comp {H π : Type} [Group H] [Group π] (φ : π →* Multiplicative ℤ)
    (f : H →* π) : (φ⁻¹.comp f).divisibility = (φ.comp f).divisibility := by
  have hset : ∀ n : ℕ, (∃ ψ : H →* Multiplicative ℤ, (φ.comp f)⁻¹ = ψ ^ n) ↔
      ∃ ψ : H →* Multiplicative ℤ, φ.comp f = ψ ^ n := fun n =>
    ⟨fun ⟨ψ, h⟩ => ⟨ψ⁻¹, by rw [inv_pow, ← h, inv_inv]⟩,
      fun ⟨ψ, h⟩ => ⟨ψ⁻¹, by rw [inv_pow, h]⟩⟩
  change (φ.comp f)⁻¹.divisibility = _
  simp only [MonoidHom.divisibility, hset]
  classical exact if_congr inv_eq_one rfl rfl

end TwistedAlexanderB
