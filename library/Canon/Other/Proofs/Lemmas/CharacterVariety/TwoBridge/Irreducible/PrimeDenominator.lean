import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.PrimeSlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideComponents

/-!
# Two-bridge knots with prime denominator

The character variety of the group of `b(p, ± m)`, with `p` prime and `(p - 1) / 2` prime to
`(m - 1) / 2` for an odd `m < p`, has two irreducible components. The case `m ≡ n` modulo `p`, for
the fraction `n / p` of the tangle, uses the pair of generators at the other side of the tangle.

## Main results

* `Canon.CharacterVariety.ncard_componentIdeals_of_isTwoBridgeOfType_prime`
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- For a prime denominator one side has an irreducible curve. -/
theorem hasIrreducibleSide_of_prime {l : List ℤ} (hp : (continuedFractionPair l).2.natAbs.Prime)
    (hodd : Odd (continuedFractionPair l).2) {m : ℕ} (hm : Odd m)
    (hmlt : m < (continuedFractionPair l).2.natAbs)
    (hgcd : Nat.gcd (((continuedFractionPair l).2.natAbs - 1) / 2) ((m - 1) / 2) = 1)
    (hcases : ((continuedFractionPair l).2 ∣ (continuedFractionPair l).1 - m ∨
        (continuedFractionPair l).2 ∣ (continuedFractionPair l).1 + m) ∨
      ((continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 - 1 ∨
        (continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 + 1)) :
    HasIrreducibleSide l := by
  set d := (continuedFractionPair l).2
  set n := (continuedFractionPair l).1
  obtain ⟨b', hb', hG⟩ := exists_slopes_endTraces l
  obtain ⟨hfor, hback⟩ := hG _ isTwistStable_isSlopeTrace hasSlopes_base
  rcases hcases with hn | hn
  · obtain ⟨Φ, hΦ⟩ := exists_squareRoot hback hodd
    exact ⟨_, _, Φ, .inr rfl, hback, hΦ,
      (irreducible_squareRoot_of_prime hback hΦ hp hodd hm hmlt hn hgcd).2⟩
  · have hcong : d ∣ b' - m ∨ d ∣ b' + m := by
      have hdn : ∀ {s t : ℤ}, d ∣ b' * n - s → d ∣ m * n - t → t * t = 1 →
          d ∣ b' - s * t * m := by
        intro s t h1 h2 ht
        obtain ⟨i, hi⟩ := h1
        obtain ⟨j, hj⟩ := h2
        have hcop : IsCoprime d n := ⟨-t * j, t * m, by linear_combination t * hj + ht⟩
        refine hcop.dvd_of_dvd_mul_right ⟨i - s * t * j, ?_⟩
        linear_combination hi - s * t * hj - s * ht
      rcases hb' with h1 | h1 <;> rcases hn with h2 | h2
      · exact .inl (by simpa using hdn h1 h2 (by norm_num))
      · exact .inr (by simpa using hdn (t := -1) h1 (by simpa using h2) (by norm_num))
      · exact .inr (by simpa using hdn (s := -1) (by simpa using h1) h2 (by norm_num))
      · refine .inl ?_
        simpa using hdn (s := -1) (t := -1) (by simpa using h1) (by simpa using h2) rfl
    obtain ⟨Φ, hΦ⟩ := exists_squareRoot hfor hodd
    exact ⟨_, _, Φ, .inl rfl, hfor, hΦ,
      (irreducible_squareRoot_of_prime hfor hΦ hp hodd hm hmlt hcong hgcd).2⟩

/-- The knots `b(p, ± m)` with `p` prime and coprime halves have two components of characters. -/
theorem ncard_componentIdeals_of_isTwoBridgeOfType_prime {K : Knot} {p m : ℕ} (hp : p.Prime)
    (hpodd : Odd p) (hm : Odd m) (hmlt : m < p)
    (hgcd : Nat.gcd ((p - 1) / 2) ((m - 1) / 2) = 1)
    (h : K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m)) :
    K.1.IsTwoBridge ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  obtain ⟨l, M, hM, hrep, hpair⟩ : ∃ l M, (M = (m : ℤ) ∨ M = -(m : ℤ)) ∧
      (denominatorClosure (rationalTangle l)).Represents K.1 ∧
      Link.IsSchubertPair p M (continuedFractionPair l) := by
    rcases h with ⟨l, hrep, hpair⟩ | ⟨l, hrep, hpair⟩
    exacts [⟨l, _, .inl rfl, hrep, hpair⟩, ⟨l, _, .inr rfl, hrep, hpair⟩]
  obtain ⟨hd, hcases⟩ := dvd_cases_of_isSchubertPair hM hpair
  exact ncard_componentIdeals_of_represents hrep (hd ▸ hp.one_lt)
    (hasIrreducibleSide_of_prime (hd ▸ hp) (Int.natAbs_odd.1 (hd ▸ hpodd)) hm (hd ▸ hmlt)
      (hd ▸ hgcd) hcases)

end Canon.CharacterVariety

end
