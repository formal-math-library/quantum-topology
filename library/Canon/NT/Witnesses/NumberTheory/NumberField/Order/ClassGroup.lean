import Canon.NumberTheory.NumberField.Order.ClassGroup
import Canon.NumberTheory.NumberField.Order.ClassGroup.Sanity
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section

open NumberField

namespace NT.Witnesses.NumberTheory.NumberField.Order.ClassGroup

/-- The Gaussian field `ℚ(i) = ℚ(ζ₄)`, an imaginary quadratic field. -/
abbrev GaussianField : Type := CyclotomicField 4 ℚ

/-- `ℚ(i)` has degree `φ(4) = 2` over `ℚ`. -/
theorem finrank_gaussianField : Module.finrank ℚ GaussianField = 2 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ GaussianField := CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) GaussianField
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
  decide

/-- Model: the ring of integers `ℤ[i]` of the imaginary quadratic field `ℚ(i)` is an order of
`ℚ(i)` — a subring free of rank `2 = [ℚ(i) : ℚ]` over `ℤ`, the maximal order (Milne,
*Modular functions and modular forms*, §12, p. 122).
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem ordGauss :
    IsOrder (integralClosure ℤ GaussianField).toSubring :=
  isOrder_ringOfIntegers

/-- The order `ℤ[i]` of `ℚ(i)` has `ℤ`-rank `2`: the witness is not the rank-one case
`ℤ ⊆ ℚ`. -/
theorem finrank_gaussianIntegers :
    Module.finrank ℤ (integralClosure ℤ GaussianField).toSubring = 2 :=
  ordGauss.finrank_eq.trans finrank_gaussianField

end NT.Witnesses.NumberTheory.NumberField.Order.ClassGroup

