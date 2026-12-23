import Canon.Lemmas.Links3.Proofs.VolumeConjecture.SixOne
import Canon.Published3.WRT.FigureEightPotential
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Rate
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs

/-!
# The potential functions of the surgeries on the figure-eight knot

The proof of the asymptotics writes the potential of the surgery with an integral slope `p` in the
variables `α = y + x` and `β = y - x`, with the rates of two quantum dilogarithms.  Up to the factor
`i` these are the official potential functions `V⁺` and `V⁻` of the slope `p / 1`.

## Main results

* `Published3.Links.FigureEightPotential.potential_eq`: the function `V⁺`.
* `Published3.Links.FigureEightPotential.potential_swap_eq`: the function `V⁻`.
-/

namespace Published3.Links.FigureEightPotential

open Complex WRT.FigureEightAsymptotics
open scoped Real

/-- The rate of a factor in terms of the dilogarithm. -/
theorem I_mul_lob {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < π) :
    I * lob α = Complex.dilog (exp (2 * I * α)) + π ^ 2 / 12 - (α - π / 2) ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hre : (α / π).re = α.re / π := div_ofReal_re α π
  have key := VolumeConjecture.Expansion.two_pi_I_mul_dilog (t := α / π)
    (by rw [hre]; exact div_pos h0 Real.pi_pos) (by rwa [hre, div_lt_one Real.pi_pos])
  have harg : 2 * π * I * (α / π) = 2 * I * α := by field_simp
  rw [harg] at key
  rw [lob, VolumeConjecture.Expansion.dilog_half, ← key]
  linear_combination (-(π : ℂ) ^ 2 / 12 + (α - π / 2) ^ 2) * I_sq

/-- The official potential function in the variables `α = y + x` and `β = y - x`, for a surgery with
an integral slope. -/
theorem figureEightSurgeryPotential_eq (p : ℤ) (ε : ℤˣ) {α β : ℂ} (hα : 0 < α.re ∧ α.re < π)
    (hβ : 0 < β.re ∧ β.re < π) :
    figureEightSurgeryPotential p 1 ε ((α - β) / 2) ((α + β) / 2) =
      I * lob α + I * lob β + ε * π * (α - β) - p * (β - α) ^ 2 / 4 := by
  have hs : slopeInverse p 1 = 0 := by
    have h0 : (((-p : ℤ) : ZMod 1)⁻¹).val = 0 := by
      rw [Subsingleton.elim ((-p : ℤ) : ZMod 1)⁻¹ 0, ZMod.val_zero]
    exact neg_eq_zero.2 (congrArg Nat.cast h0)
  have hinv := VolumeConjecture.Expansion.SixOne.dilog_exp_add_dilog_exp_neg (ℓ := 2 * I * α)
    (by simpa using hα.1) (by simpa using hα.2)
  rw [I_mul_lob hα.1 hα.2, I_mul_lob hβ.1 hβ.2, figureEightSurgeryPotential, hs,
    show (α + β) / 2 + (α - β) / 2 = α by ring, show (α + β) / 2 - (α - β) / 2 = β by ring,
    show -2 * I * α = -(2 * I * α) by ring]
  push_cast
  linear_combination -hinv + (2 * α - π) ^ 2 / 2 * I_sq

/-- **The potential function `V⁺`** of the surgery with the slope `p / 1`. -/
theorem potential_eq (p : ℤ) {α β : ℂ} (hα : 0 < α.re ∧ α.re < π) (hβ : 0 < β.re ∧ β.re < π) :
    I * potential p α β = figureEightSurgeryPotential p 1 1 ((α - β) / 2) ((α + β) / 2) := by
  rw [figureEightSurgeryPotential_eq p 1 hα hβ, potential]
  push_cast
  linear_combination (π * (β - α) + p * (β - α) ^ 2 / 4) * I_sq

/-- **The potential function `V⁻`** of the surgery with the slope `p / 1`. -/
theorem potential_swap_eq (p : ℤ) {α β : ℂ} (hα : 0 < α.re ∧ α.re < π)
    (hβ : 0 < β.re ∧ β.re < π) :
    I * potential p β α = figureEightSurgeryPotential p 1 (-1) ((α - β) / 2) ((α + β) / 2) := by
  rw [figureEightSurgeryPotential_eq p (-1) hα hβ, potential]
  push_cast
  linear_combination (π * (α - β) + p * (β - α) ^ 2 / 4) * I_sq

end Published3.Links.FigureEightPotential
