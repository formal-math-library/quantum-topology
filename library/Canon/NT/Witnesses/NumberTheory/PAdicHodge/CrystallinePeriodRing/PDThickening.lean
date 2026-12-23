import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening
import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening.Sanity
import Mathlib.RingTheory.DividedPowers.Padic

open Ideal

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening

/-- The `2`-adic `ℤ₂`-pd-thickening `(ℤ₂, ℤ₂ → ℤ₂/(2), γ)` of `𝔽₂ = ℤ₂/(2)`, with `γ` the
divided powers `γ_n(x) = xⁿ/n!` of `(2) ⊆ ℤ₂` (Fontaine 2.1.2, `A = D = W(𝔽₂)`, `V = 𝔽₂`).
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
def padicIntTwoPDThickening :
    Algebra.PDThickening.{0, 0, 0} ℤ_[2] (ℤ_[2] ⧸ span {((2 : ℕ) : ℤ_[2])}) ((2 : ℕ) : ℤ_[2])
      (PadicInt.dividedPowers 2) where
  carrier := ℤ_[2]
  θ := Ideal.Quotient.mkₐ ℤ_[2] (span {((2 : ℕ) : ℤ_[2])})
  dpow := quotientDividedPowers _ (PadicInt.dividedPowers 2)
  isPDThickening := isPDThickening_quotient _ (PadicInt.dividedPowers 2)

/-- The thickening is nondegenerate: `θ(1) ≠ 0`, i.e. `V = ℤ₂/(2) ≠ 0` (`2` is not a unit).
Catalogue: nt-def-divided-power-thickening-pd-thickening. -/
theorem padicIntTwoPDThickening_theta_one_ne_zero :
    padicIntTwoPDThickening.θ 1 ≠ 0 := by
  change Ideal.Quotient.mk _ (1 : ℤ_[2]) ≠ 0
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top]
  intro h
  have h1 := PadicInt.isUnit_iff.1 h
  rw [PadicInt.norm_p] at h1
  norm_num at h1

end NT.Witnesses.NumberTheory.PAdicHodge.CrystallinePeriodRing.PDThickening
