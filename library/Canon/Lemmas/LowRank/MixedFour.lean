import Canon.Lemmas.LowRank.Mixed

/-!
# Prime modular data of rank four are not mixed

Prime modular data with four labels cannot have both an invertible label other than the unit
label and a label that is not invertible.  Some invertible label other than the unit label has
trivial charges.  The squares of the Frobenius–Perron dimensions then leave room for two
invertible labels only, and the two other labels would have the same charges, with squares of
dimensions adding up to at most `2`.

* `ModularData.IsCongruenceData.false_of_card_eq_four_of_mixed`
-/

namespace ModularData

open Finset

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- **Prime modular data of rank four are not mixed.**  Prime modular data with four labels do
not have both an invertible label other than the unit label and a label that is not
invertible. -/
theorem false_of_card_eq_four_of_mixed (h : IsCongruenceData N dual one S d θ D γ)
    (hp : IsPrimeData N one S) (hcard : Fintype.card I = 4) {g x : I}
    (hg : IsInvertibleLabel N dual one g) (hg1 : g ≠ one)
    (hx : ¬ IsInvertibleLabel N dual one x) : False := by
  classical
  obtain ⟨g₀, hg₀, hg₀1, hc⟩ := h.exists_isInvertibleLabel_charge_eq_one hp hg hg1 hx
  have hc' : h.chargeHom g₀ = 1 := (h.chargeHom_eq_one_iff g₀).mpr hc
  have hcnt := h.natCard_inv_add_card
  have hle := h.natCard_inv_le_two_mul hg₀1 hc'
  have h2 := h.two_le_natCard_inv hg₀ hg₀1
  have ha : Nat.card h.Inv = 2 := by omega
  exact h.card_ne_two_of_prime_natCard (ha ▸ Nat.prime_two) hg₀ hg₀1 hc' (by omega)

end IsCongruenceData

end ModularData
