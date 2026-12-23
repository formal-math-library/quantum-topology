/-
The ratio of the state sums of the boundary of the 4-simplex for two charges.
-/
import Canon.Lemmas.SpineCalculus.Pentachoron.Value

/-!
# The dependence of the state sum on the charge

The charge `movedCharge` of the boundary of the 4-simplex, which keeps the sum around every edge
and the parities, multiplies the state sum by `ζ⁻¹`.

## Main results

* `SpineCalculus.Pentachoron.stateSum_chargedTriangulation`: the ratio of the state sums.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus.Pentachoron

open DoubledSphere (S3)

/-- **The charge enters the state sum**: with the second charge it is `ζ⁻¹` times as large. -/
theorem stateSum_chargedTriangulation (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3)
    (hpos : ∀ t, IsPositive (dTriangulation x₀) μ t ↔ t = (0 : Fin 5) ∨ t = (2 : Fin 5) ∨
      t = (4 : Fin 5)) (N : ℕ) [NeZero N] (hN : Odd N) :
    stateSum (chargedTriangulation x₀) N μ =
      ZMod.stdAddChar (-1 : ZMod N) * stateSum (dTriangulation x₀) N μ := by
  obtain ⟨ξ, -, h⟩ := exists_stateSum_withCharge_eq x₀ μ hpos N hN
  have h0 := h charge isIntegralCharge 0 fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩
  have h2 := h movedCharge isIntegralCharge_movedCharge 2 fun i => by
    fin_cases i <;> exact ⟨rfl, rfl⟩
  rw [show withCharge x₀ charge isIntegralCharge = dTriangulation x₀ from rfl, Int.cast_zero,
    mul_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul] at h0
  rw [Int.cast_ofNat, Dilogarithm.half_mul_two hN, one_mul] at h2
  exact h2.trans (by rw [h0, mul_div_assoc])

end SpineCalculus.Pentachoron

end
