import Canon.Lemmas.Soergel.TwistedRing

/-!
# The complete homogeneous polynomial in four elements

The divided difference of `Soergel.hThree`, for pairwise commuting elements of a ring.

## Main definitions

* `Soergel.hFour`: the complete homogeneous polynomial in four elements.
-/

namespace Soergel

variable {A : Type*} [Ring A]

/-- The complete homogeneous polynomial of degree `k - 3` in four commuting elements; it is zero
for `k ≤ 2`. -/
def hFour : ℕ → A → A → A → A → A
  | 0, _, _, _, _ => 0
  | k + 1, a, b, c, d => hThree k b c d + a * hFour k a b c d

theorem commute_hFour {e a b c d : A} (ha : Commute e a) (hb : Commute e b) (hc : Commute e c)
    (hd : Commute e d) : ∀ k : ℕ, Commute e (hFour k a b c d)
  | 0 => by simp [hFour]
  | k + 1 =>
    (commute_hThree hb hc hd k).add_right (ha.mul_right (commute_hFour ha hb hc hd k))

variable {a b c d : A}

/-- The divided-difference identities for four pairwise commuting elements. -/
theorem hFour_mul (hab : Commute a b) (hac : Commute a c) (had : Commute a d) (hbc : Commute b c)
    (hbd : Commute b d) (hcd : Commute c d) :
    ∀ k : ℕ, hFour k a b c d * (c - d) = hThree k a b c - hThree k a b d ∧
      hFour k a b c d * (b - c) = hThree k a b d - hThree k a c d ∧
      hFour k a b c d * (a - b) = hThree k a c d - hThree k b c d
  | 0 => by simp [hFour, hThree]
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := hFour_mul hab hac had hbc hbd hcd k
    obtain ⟨g1, g2⟩ := hThree_mul hbc hbd hcd k
    have hc' : Commute (hThree k b c d) (a - b) :=
      ((commute_hThree hab hac had k).sub_left
        (commute_hThree (Commute.refl b) hbc hbd k)).symm
    simp only [hFour, hThree, add_mul, mul_assoc, h1, h2, h3, g1, g2, hc'.eq]
    refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring

/-- The divided-difference identity for the first and the last of four commuting elements. -/
theorem hFour_mul_sub (hab : Commute a b) (hac : Commute a c) (had : Commute a d)
    (hbc : Commute b c) (hbd : Commute b d) (hcd : Commute c d) (k : ℕ) :
    hFour k a b c d * (d - a) = hThree k b c d - hThree k a b c := by
  obtain ⟨h1, h2, h3⟩ := hFour_mul hab hac had hbc hbd hcd k
  rw [show d - a = -((a - b) + (b - c) + (c - d)) by abel, mul_neg, mul_add, mul_add, h1, h2, h3]
  abel

end Soergel
