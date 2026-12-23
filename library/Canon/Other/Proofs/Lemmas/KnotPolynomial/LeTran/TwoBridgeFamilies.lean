import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DenominatorThree
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Main
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.PrimeDenominator
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.DoubleTwistSmall

/-!
# The named families of two-bridge knots with two components of characters

The hyperbolic double twist knots `J(k, l)` with `k ≠ l`, the knots `b(p, ± 3)` and the knots
`b(p, ± m)` with `p` prime and coprime halves have character varieties with two components.

## Main results

* `Canon.CharacterVariety.isTwoBridge_ncard_componentIdeals_of_family`
-/

noncomputable section

namespace Canon.CharacterVariety

/-- The three families of two-bridge knots of Lê and Tran have two components of characters. -/
theorem isTwoBridge_ncard_componentIdeals_of_family {K : Knot}
    (hyp : IsHyperbolicKnot K.1.sphereImage)
    (h : (∃ k l : ℤ, k ≠ l ∧ K.1.IsDoubleTwist k l) ∨
      (∃ p : ℕ, Odd p ∧ p.Coprime 3 ∧ 3 < p ∧
        (K.1.IsTwoBridgeOfType p 3 ∨ K.1.IsTwoBridgeOfType p (-3))) ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ Odd m ∧ m < p ∧ p.Coprime m ∧
        Nat.gcd ((p - 1) / 2) ((m - 1) / 2) = 1 ∧
          (K.1.IsTwoBridgeOfType p m ∨ K.1.IsTwoBridgeOfType p (-m))) :
    K.1.IsTwoBridge ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  rcases h with ⟨k, l, hkl, hK⟩ | ⟨p, hp, -, hp3, hK⟩ | ⟨p, m, hp, hpodd, hm, hmlt, -, hgcd, hK⟩
  · obtain ⟨hk, hl⟩ := Knot.two_le_natAbs_of_isHyperbolicKnot hK hyp
    exact ncard_componentIdeals_of_isDoubleTwist hK hk hl hkl
  · exact ncard_componentIdeals_of_isTwoBridgeOfType_three hp (by omega) hK
  · exact ncard_componentIdeals_of_isTwoBridgeOfType_prime hp hpodd hm hmlt hgcd hK

end Canon.CharacterVariety

end
