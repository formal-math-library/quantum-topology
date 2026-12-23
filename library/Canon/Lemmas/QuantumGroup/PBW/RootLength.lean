/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.VermaPBW

/-!
# Quantum factorials of roots

The quantum factorial that belongs to a root `γ` is taken at `q ^ ((γ, γ) / 2)`.  At the root of a
position of a word this is the power by the symmetrizer of the letter at this position
(`QuantumGroup.CartanDatum.rootNorm_wordRoot`).

## Main results

* `QuantumGroup.Uq.dividedMonomial_eq_of_rootNorm`: the ordered monomials in divided powers, and
  `QuantumGroup.UhB.dividedMonomial_eq_of_rootNorm` for the `h`-adic algebra.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I]

namespace Uq

variable [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- **Divided powers of root vectors.**  In the ordered monomials in the divided powers of the root
vectors of a word the quantum factorial at a root `γ` is taken at `q ^ ((γ, γ) / 2)`. -/
theorem dividedMonomial_eq_of_rootNorm (w : List I) {D : Fin w.length → ℤ}
    (hD : ∀ r, C.rootNorm (C.wordRoot w r) = 2 * D r) (n : Fin w.length → ℕ) :
    posDividedMonomial k q C w n = (List.ofFn fun r =>
        dividedPowerB (q ^ D r) (posRootVector k q C w r) (n r)).reverse.prod ∧
      negDividedMonomial k q C w n = (List.ofFn fun r =>
        dividedPowerB (q ^ D r) (negRootVector k q C w r) (n r)).reverse.prod := by
  obtain rfl : D = fun r => (C.d (w.get r) : ℤ) := funext fun r =>
    mul_left_cancel₀ two_ne_zero ((hD r).symm.trans (C.rootNorm_wordRoot w r))
  simp only [zpow_natCast]
  exact ⟨rfl, rfl⟩

end Uq

variable [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- **Divided powers of root vectors in the `h`-adic algebra**: the quantum factorial at a root `γ`
is taken at `v ^ ((γ, γ) / 2)`. -/
theorem UhB.dividedMonomial_eq_of_rootNorm (t : PowerSeries k) (w : List I)
    {D : Fin w.length → ℤ} (hD : ∀ r, C.rootNorm (C.wordRoot w r) = 2 * D r)
    (n : Fin w.length → ℕ) :
    posDividedMonomial k C t w n = (List.ofFn fun r =>
        dividedPowerB (UhB.q k t ^ D r) (posRootVector k C t w r) (n r)).reverse.prod ∧
      negDividedMonomial k C t w n = (List.ofFn fun r =>
        dividedPowerB (UhB.q k t ^ D r) (negRootVector k C t w r) (n r)).reverse.prod := by
  obtain rfl : D = fun r => (C.d (w.get r) : ℤ) := funext fun r =>
    mul_left_cancel₀ two_ne_zero ((hD r).symm.trans (C.rootNorm_wordRoot w r))
  simp only [zpow_natCast]
  exact ⟨rfl, rfl⟩

end QuantumGroup
