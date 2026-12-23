import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Words
import Canon.Other.Proofs.Lemmas.Knot.TwistKnot.Diagram

/-!
# Meridians along the band of a twist knot

Following two meridians `x`, `y` through `c` crossings of the antiparallel band of `J(2, l)`
gives conjugates of them by powers of `x y⁻¹`, with exponents the halves of `± c` rounded down
and up. The lower turns of either pass accumulate to the powers `bandTurnFst` and `bandTurnSnd`.
-/

namespace Canon.CharacterVariety.TwistKnot

open Canon.TwistKnot

variable {G : Type*} [Group G]

/-- The signed number of the first `c` crossings of the band. -/
def signedTurns (l : ℤ) (c : ℕ) : ℤ := if l < 0 then -c else c

/-- The first meridian after `d` signed crossings. -/
def bandFst (x y : G) (d : ℤ) : G := (x * y⁻¹) ^ (d / 2) * x * ((x * y⁻¹) ^ (d / 2))⁻¹

/-- The second meridian after `d` signed crossings. -/
def bandSnd (x y : G) (d : ℤ) : G :=
  (x * y⁻¹) ^ ((d + 1) / 2) * y * ((x * y⁻¹) ^ ((d + 1) / 2))⁻¹

/-- The product of the lower turns of the first pass. -/
def bandTurnFst (x y : G) (d : ℤ) : G := (x * y⁻¹) ^ (d / 2) * x ^ (-(d / 2))

/-- The product of the lower turns of the second pass. -/
def bandTurnSnd (x y : G) (d : ℤ) : G := y ^ (-((d + 1) / 2)) * (x * y⁻¹) ^ (-((d + 1) / 2))

/-- The changes of the meridians, of the products of the turns and of the sums of their exponents
at one crossing of the band. -/
theorem band_step (x y : G) (l : ℤ) (c : ℕ) :
    let ε : ℤ := if l < 0 then 1 else -1
    let d := signedTurns l c
    let d' := signedTurns l (c + 1)
    (firstPassOver l c = true →
      bandFst x y d' = bandFst x y d ∧
      bandSnd x y d' = bandFst x y d ^ (-ε) * bandSnd x y d * bandFst x y d ^ ε ∧
      bandTurnFst x y d' = bandTurnFst x y d ∧
      bandTurnSnd x y d' = bandTurnSnd x y d * bandFst x y d ^ ε ∧
      d' / 2 = d / 2 ∧ (d' + 1) / 2 = (d + 1) / 2 - ε) ∧
    (firstPassOver l c = false →
      bandSnd x y d' = bandSnd x y d ∧
      bandFst x y d' = bandSnd x y d ^ ε * bandFst x y d * bandSnd x y d ^ (-ε) ∧
      bandTurnSnd x y d' = bandTurnSnd x y d ∧
      bandTurnFst x y d' = bandSnd x y d ^ ε * bandTurnFst x y d ∧
      d' / 2 = d / 2 - ε ∧ (d' + 1) / 2 = (d + 1) / 2) := by
  intro ε d d'
  obtain ⟨m, h⟩ : ∃ m : ℤ,
      (d / 2 = m + 1 ∧ (d + 1) / 2 = m + 1 ∧ d' / 2 = m ∧ (d' + 1) / 2 = m + 1 ∧ ε = 1 ∧
        firstPassOver l c = false) ∨
      (d / 2 = m ∧ (d + 1) / 2 = m ∧ d' / 2 = m ∧ (d' + 1) / 2 = m + 1 ∧ ε = -1 ∧
        firstPassOver l c = true) ∨
      (d / 2 = m ∧ (d + 1) / 2 = m + 1 ∧ d' / 2 = m ∧ (d' + 1) / 2 = m ∧ ε = 1 ∧
        firstPassOver l c = true) ∨
      (d / 2 = m ∧ (d + 1) / 2 = m + 1 ∧ d' / 2 = m + 1 ∧ (d' + 1) / 2 = m + 1 ∧ ε = -1 ∧
        firstPassOver l c = false) := by
    rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩ <;> rcases lt_or_ge l 0 with hl | hl <;>
      [refine ⟨-k - 1, .inl ?_⟩; refine ⟨k, .inr (.inl ?_)⟩;
        refine ⟨-k - 1, .inr (.inr (.inl ?_))⟩; refine ⟨k, .inr (.inr (.inr ?_))⟩] <;>
      simp [ε, d, d', signedTurns, firstPassOver, hl, hl.not_gt, parity_simps] <;> omega
  rcases h with (⟨h1, h2, h3, h4, hε, ho⟩ | ⟨h1, h2, h3, h4, hε, ho⟩ | ⟨h1, h2, h3, h4, hε, ho⟩ |
    ⟨h1, h2, h3, h4, hε, ho⟩) <;>
  simp only [ho, hε, bandFst, bandSnd, bandTurnFst, bandTurnSnd, h1, h2, h3, h4, true_and,
    Bool.true_eq_false, Bool.false_eq_true, false_implies, forall_const, and_true,
    neg_neg, sub_neg_eq_add, add_sub_cancel_right] <;>
  refine ⟨?_, ?_⟩ <;> simp only [neg_add_rev, zpow_add, mul_inv_rev] <;> group

end Canon.CharacterVariety.TwistKnot
