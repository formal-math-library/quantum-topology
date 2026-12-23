import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.ThreeSlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideComponents

/-!
# The knots `b(p, 3)` have two components of characters

For the knots `b(p, ± 3)` with `p` odd and above one, which is then prime to three, one of the
two pairs of generators has a slope `(p, b)` with `3 b ≡ ± 1` modulo `p`, whose curve is
irreducible.

## Main results

* `Canon.CharacterVariety.ncard_componentIdeals_of_isTwoBridgeOfType_three`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- For the fraction of `b(p, ± 3)` one side has an irreducible curve. -/
theorem hasIrreducibleSide_of_three {l : List ℤ} (hodd : Odd (continuedFractionPair l).2)
    (h1 : 1 < (continuedFractionPair l).2.natAbs)
    (hcases : ((continuedFractionPair l).2 ∣ (continuedFractionPair l).1 - 3 ∨
        (continuedFractionPair l).2 ∣ (continuedFractionPair l).1 + 3) ∨
      ((continuedFractionPair l).2 ∣ 3 * (continuedFractionPair l).1 - 1 ∨
        (continuedFractionPair l).2 ∣ 3 * (continuedFractionPair l).1 + 1)) :
    HasIrreducibleSide l := by
  set d := (continuedFractionPair l).2
  set n := (continuedFractionPair l).1
  obtain ⟨b', hb', hG⟩ := exists_slopes_endTraces l
  obtain ⟨hfor, hback⟩ := hG _ isTwistStable_isSlopeTrace hasSlopes_base
  obtain ⟨efor, eback⟩ := hG _ (isTwistStable_eq_slopeTrace (C X) X) (hasSlopes_slopeTrace_base _ _)
  rcases hcases with hn | hn
  · have hcong : d ∣ 3 * b' - 1 ∨ d ∣ 3 * b' + 1 := by
      rcases hb' with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases hn with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact .inl ⟨i - b' * j, by linear_combination hi - b' * hj⟩
      · exact .inr ⟨b' * j - i, by linear_combination b' * hj - hi⟩
      · exact .inr ⟨i - b' * j, by linear_combination hi - b' * hj⟩
      · exact .inl ⟨b' * j - i, by linear_combination b' * hj - hi⟩
    obtain ⟨Φ, hΦ⟩ := exists_squareRoot hfor hodd
    exact ⟨_, _, Φ, .inl rfl, hfor, hΦ,
      (irreducible_squareRoot_of_three hfor hΦ efor h1 hcong).2⟩
  · obtain ⟨Φ, hΦ⟩ := exists_squareRoot hback hodd
    exact ⟨_, _, Φ, .inr rfl, hback, hΦ,
      (irreducible_squareRoot_of_three hback hΦ eback h1 hn).2⟩

/-- The knots `b(p, ± 3)` with `p > 1` odd have two components of characters. -/
theorem ncard_componentIdeals_of_isTwoBridgeOfType_three {K : Knot} {p : ℕ} (hpodd : Odd p)
    (hp : 1 < p) (h : K.1.IsTwoBridgeOfType p 3 ∨ K.1.IsTwoBridgeOfType p (-3)) :
    K.1.IsTwoBridge ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  obtain ⟨l, M, hM, hrep, hpair⟩ : ∃ l M, (M = ((3 : ℕ) : ℤ) ∨ M = -((3 : ℕ) : ℤ)) ∧
      (denominatorClosure (rationalTangle l)).Represents K.1 ∧
      Link.IsSchubertPair p M (continuedFractionPair l) := by
    rcases h with ⟨l, hrep, hpair⟩ | ⟨l, hrep, hpair⟩
    exacts [⟨l, _, .inl rfl, hrep, hpair⟩, ⟨l, _, .inr rfl, hrep, hpair⟩]
  obtain ⟨hd, hcases⟩ := dvd_cases_of_isSchubertPair hM hpair
  exact ncard_componentIdeals_of_represents hrep (hd ▸ hp)
    (hasIrreducibleSide_of_three (Int.natAbs_odd.1 (hd ▸ hpodd)) (hd ▸ hp)
      (by exact_mod_cast hcases))

end Canon.CharacterVariety

end
