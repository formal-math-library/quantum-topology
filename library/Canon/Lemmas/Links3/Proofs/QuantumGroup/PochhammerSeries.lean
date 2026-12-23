import Canon.Algebra.BigOperators.QPochhammer
import Canon.Bridge.Proofs.QuantumGroup.Formal.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues

/-!
# Products of exponentials and the q-Pochhammer symbol

The proofs on the integral lattice of the formal quantum group use the product of the series
`exp (c j ℏ) - 1` over `j = 1, …, n`. Up to the sign `(-1) ^ n` it is the q-Pochhammer symbol
`(x)_n = (1 - x) (1 - x ^ 2) ⋯ (1 - x ^ n)` of the series `x = exp (c ℏ)`.

## Main result

* `Published3.Links.PochhammerSeries.pochhammerSeries_eq`: the product as a q-Pochhammer symbol.
-/

namespace Published3.Links.PochhammerSeries

variable {k : Type*} [Field k] [Algebra ℚ k]

/-- The product of the series `exp (c j ℏ) - 1` is the q-Pochhammer symbol of `exp (c ℏ)` with the
sign `(-1) ^ n`. -/
theorem pochhammerSeries_eq (c : k) (n : ℕ) :
    Canon.FormalQuantumGroup.pochhammerSeries c n =
      (-1) ^ n * qPochhammerSelf (PowerSeries.rescale c (PowerSeries.exp k)) n := by
  have h : ∀ j : ℕ, (Canon.QuantumGroup.formalExp (c * (j + 1)) : PowerSeries k) =
      PowerSeries.rescale c (PowerSeries.exp k) ^ (1 + j) := fun j => by
    rw [mul_comm, ← Nat.cast_succ, ← Bridge.UhFormal.formalExp_nsmul, add_comm 1 j]
    rfl
  rw [Canon.FormalQuantumGroup.pochhammerSeries, qPochhammerSelf, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [h, ← neg_sub (1 : PowerSeries k), Finset.prod_neg, Finset.card_range]

end Published3.Links.PochhammerSeries
