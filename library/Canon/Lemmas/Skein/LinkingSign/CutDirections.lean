/-
The directions of the strips of a cut of a crossing along the three pairings of the faces.
-/
import Canon.Lemmas.Skein.Kauffman.SmoothingPairing

/-!
# The three closings of a cut of a crossing

The outside of a crossing consists of two strips joining the four faces of the box, and each of
the three pictures, the crossing and its two smoothings, closes the strips up along a pairing of
the faces.  A closing is read off on pieces which continue each other only when the strips are
*directed* along its pairing (`Skein.KauffmanSphere.IsDirected`): every strip ends on a face
paired with a face on which a strip begins.  For a given pairing this holds for the cut or for
the cut with its second strip reversed, but two pairings need not be directed together.

This file contains the bookkeeping: the two smoothings pair the faces differently, so the three
pairings are the three pairings of four faces; one of them is directed for both cuts, and any
two of them are either directed together or each directed together with the third one.  A
quantity defined for the three closings whose products over pairs directed together are known
is thereby determined up to a common sign.

## Main definitions

* `Skein.KauffmanSphere.IsDirected`: the strips of a cut are directed along a pairing.

## Main results

* `Skein.KauffmanSphere.pairing_ne`: the two smoothings pair the faces differently.
* `Skein.KauffmanSphere.directed_table`: the table of the directions.
* `Skein.KauffmanSphere.eq_neg_of_directed`: three signs with product `-1` for the crossing
  against a smoothing and `1` for the two smoothings, over the pairs directed together.
-/

open Set

namespace Skein

namespace KauffmanSphere

/-- The rounded absolute value takes the value `1` at `0`. -/
theorem smoothAbs_zero : smoothAbs 0 = 1 := by
  have h := smoothAbs_le 0
  rw [abs_zero, zero_add] at h
  exact le_antisymm h (one_le_smoothAbs 0)

/-- The cores of the two smoothings of the standard crossing are different sets. -/
theorem zeroArcs_ne_inftyArcs : zeroArcs ≠ inftyArcs := by
  intro h
  have h1 : (!₂[1 / 2, -(1 / 2), 0] : E3) ∈ zeroArcs := by
    refine ⟨rfl, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring, smoothAbs_zero,
      show (-(1 / 2) : ℝ) - 1 / 2 = -1 by ring, abs_neg, abs_one]
  rw [h] at h1
  obtain ⟨-, h2⟩ := h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring, abs_zero] at h2
  linarith [one_le_smoothAbs (-(1 / 2) - 1 / 2 : ℝ)]

/-- **The two smoothings pair the faces differently.**  The pairings of the four faces of the
box by the `0`-smoothing and by the `∞`-smoothing are different. -/
theorem pairing_ne {T₀ T₁ : Set E3} {μ₀ μ₁ : Fin 4 → Fin 4}
    (hμ₀ : ∀ d, μ₀ d = d + 1 ∨ μ₀ d = d + 3)
    (hpair₀ : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ₀ d →
      T₀ = smoothingRegion (axis d) (axis (μ₀ d)) ∪ smoothingRegion (axis d') (axis (μ₀ d')) ∧
      zeroArcs = smoothingCore (axis d) (axis (μ₀ d)) ∪ smoothingCore (axis d') (axis (μ₀ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ₀ d)))
        (smoothingRegion (axis d') (axis (μ₀ d'))))
    (hpair₁ : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ₁ d →
      T₁ = smoothingRegion (axis d) (axis (μ₁ d)) ∪ smoothingRegion (axis d') (axis (μ₁ d')) ∧
      inftyArcs =
        smoothingCore (axis d) (axis (μ₁ d)) ∪ smoothingCore (axis d') (axis (μ₁ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ₁ d)))
        (smoothingRegion (axis d') (axis (μ₁ d')))) :
    μ₀ ≠ μ₁ := by
  rintro rfl
  have h2 : (2 : Fin 4) ≠ μ₀ 0 := by
    rcases hμ₀ 0 with h | h <;> rw [h] <;> decide
  exact zeroArcs_ne_inftyArcs
    ((hpair₀ 0 2 (by decide) h2).2.1.trans (hpair₁ 0 2 (by decide) h2).2.1.symm)

/-- The strips of a cut which begin on the faces `dS k` and end on the faces `dE k` are
directed along the pairing `μ` of the faces: every strip ends on a face paired with a face on
which a strip begins. -/
def IsDirected (dS dE : Fin 2 → Fin 4) (μ : Fin 4 → Fin 4) : Prop :=
  ∃ π : Equiv.Perm (Fin 2), ∀ k, dS (π k) = μ (dE k)

/-- The strips of a cut are directed along a pairing when each ends on the face paired with its
own beginning, or with the beginning of the other one. -/
theorem isDirected_iff {dS dE : Fin 2 → Fin 4} {μ : Fin 4 → Fin 4} :
    IsDirected dS dE μ ↔
      (dS 0 = μ (dE 0) ∧ dS 1 = μ (dE 1)) ∨ (dS 1 = μ (dE 0) ∧ dS 0 = μ (dE 1)) := by
  constructor
  · rintro ⟨π, hπ⟩
    have hcases : ∀ ρ : Equiv.Perm (Fin 2), ρ = 1 ∨ ρ = Equiv.swap 0 1 := by decide
    rcases hcases π with rfl | rfl
    · exact Or.inl ⟨hπ 0, hπ 1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have h := hπ 0
        rwa [Equiv.swap_apply_left] at h
      · have h := hπ 1
        rwa [Equiv.swap_apply_right] at h
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨1, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
    · refine ⟨Equiv.swap 0 1, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · rw [Equiv.swap_apply_left]
        exact h0
      · rw [Equiv.swap_apply_right]
        exact h1

/-- A pairing of the four faces of the box which joins every face to a neighbouring one is one
of two pairings. -/
theorem pairing_eq_of_neighbours {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hμμ : ∀ d, μ (μ d) = d) : μ = ![1, 0, 3, 2] ∨ μ = ![3, 2, 1, 0] := by
  have key : ∀ a b c e : Fin 4, (a = 1 ∨ a = 3) → (b = 2 ∨ b = 0) → (c = 3 ∨ c = 1) →
      (e = 0 ∨ e = 2) → (![a, b, c, e] : Fin 4 → Fin 4) a = 0 →
      (![a, b, c, e] : Fin 4 → Fin 4) b = 1 → (![a, b, c, e] : Fin 4 → Fin 4) c = 2 →
      (![a, b, c, e] : Fin 4 → Fin 4) e = 3 →
      (a = 1 ∧ b = 0 ∧ c = 3 ∧ e = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 1 ∧ e = 0) := by
    decide
  have hfun : μ = ![μ 0, μ 1, μ 2, μ 3] := by
    funext d
    fin_cases d <;> rfl
  have h0 := hμμ 0
  have h1 := hμμ 1
  have h2 := hμμ 2
  have h3 := hμμ 3
  rw [hfun] at h0 h1 h2 h3
  rcases key (μ 0) (μ 1) (μ 2) (μ 3) (hμ 0) (hμ 1) (hμ 2) (hμ 3) h0 h1 h2 h3 with
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
  · left
    rw [hfun, e0, e1, e2, e3]
  · right
    rw [hfun, e0, e1, e2, e3]

/-- Two signs with product `-1` are opposite. -/
theorem units_eq_neg_of_mul_eq_neg_one {x y : ℤˣ} (h : x * y = -1) : y = -x := by
  have e : y = x * (x * y) := by rw [← mul_assoc, Int.units_mul_self, one_mul]
  rw [e, h, mul_neg, mul_one]

/-- Two signs with product `1` are equal. -/
theorem units_eq_of_mul_eq_one {x y : ℤˣ} (h : x * y = 1) : x = y := by
  rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h
  exact h

/-- Whether the strips of a cut are directed along a pairing can be decided. -/
instance decidableIsDirected (dS dE : Fin 2 → Fin 4) (μ : Fin 4 → Fin 4) :
    Decidable (IsDirected dS dE μ) :=
  decidable_of_iff _ isDirected_iff.symm

/-- **The table of the directions.**  For four different faces `a`, `c` (the beginnings of the
strips of a cut) and `b`, `d` (their ends), and the two pairings `m`, `m'` of the faces by the
smoothings: the strips of the cut, or those of the cut with its second strip reversed, are
directed along the pairing of the crossing and along `m`; or else both are directed along `m'`,
one of them along the pairing of the crossing and the other one along `m`. -/
theorem directed_table (m m' : Fin 4 → Fin 4)
    (hm : (m = ![1, 0, 3, 2] ∧ m' = ![3, 2, 1, 0]) ∨ (m = ![3, 2, 1, 0] ∧ m' = ![1, 0, 3, 2])) :
    ∀ a b c d : Fin 4, a ≠ c → b ≠ d → a ≠ b → a ≠ d → c ≠ b → c ≠ d →
      (IsDirected ![a, c] ![b, d] (fun x => x + 2) ∧ IsDirected ![a, c] ![b, d] m) ∨
      (IsDirected ![a, d] ![b, c] (fun x => x + 2) ∧ IsDirected ![a, d] ![b, c] m) ∨
      (IsDirected ![a, c] ![b, d] (fun x => x + 2) ∧ IsDirected ![a, c] ![b, d] m' ∧
        IsDirected ![a, d] ![b, c] m' ∧ IsDirected ![a, d] ![b, c] m) ∨
      (IsDirected ![a, d] ![b, c] (fun x => x + 2) ∧ IsDirected ![a, d] ![b, c] m' ∧
        IsDirected ![a, c] ![b, d] m' ∧ IsDirected ![a, c] ![b, d] m) := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **The three closings of a cut.**  Let the two strips of a cut begin on the faces `dS k` and
end on the faces `dE k` of the box, four different faces, and let `μ₀`, `μ₁` be the two
pairings of the faces by the smoothings; the crossing pairs opposite faces.  Let `QX`, `Q0`,
`Qi` be three signs such that, whenever the strips of the cut, or those of the cut with its
second strip reversed, are directed along two of the three pairings, the product of the
corresponding two signs is `-1` if one of the two is the pairing of the crossing, and `1` for
the two smoothings.  Then `Q0 = -QX` and `Qi = -QX`: two pairings which are never directed
together are compared through the third one, which is then directed in both cases. -/
theorem eq_neg_of_directed {dS dE : Fin 2 → Fin 4} (hS : Function.Injective dS)
    (hE : Function.Injective dE) (hSE : ∀ k k', dS k ≠ dE k') {μ₀ μ₁ : Fin 4 → Fin 4}
    (hμ₀ : ∀ d, μ₀ d = d + 1 ∨ μ₀ d = d + 3) (hμ₀₀ : ∀ d, μ₀ (μ₀ d) = d)
    (hμ₁ : ∀ d, μ₁ d = d + 1 ∨ μ₁ d = d + 3) (hμ₁₁ : ∀ d, μ₁ (μ₁ d) = d) (hne : μ₀ ≠ μ₁)
    {QX Q0 Qi : ℤˣ}
    (hX0 : ∀ dS' dE' : Fin 2 → Fin 4,
      (dS' = dS ∧ dE' = dE) ∨ (dS' = ![dS 0, dE 1] ∧ dE' = ![dE 0, dS 1]) →
      IsDirected dS' dE' (fun d => d + 2) → IsDirected dS' dE' μ₀ → QX * Q0 = -1)
    (hXi : ∀ dS' dE' : Fin 2 → Fin 4,
      (dS' = dS ∧ dE' = dE) ∨ (dS' = ![dS 0, dE 1] ∧ dE' = ![dE 0, dS 1]) →
      IsDirected dS' dE' (fun d => d + 2) → IsDirected dS' dE' μ₁ → QX * Qi = -1)
    (h0i : ∀ dS' dE' : Fin 2 → Fin 4,
      (dS' = dS ∧ dE' = dE) ∨ (dS' = ![dS 0, dE 1] ∧ dE' = ![dE 0, dS 1]) →
      IsDirected dS' dE' μ₀ → IsDirected dS' dE' μ₁ → Q0 * Qi = 1) :
    Q0 = -QX ∧ Qi = -QX := by
  -- the directions of the cut in terms of the four faces
  have hO : ∀ {μ : Fin 4 → Fin 4}, IsDirected ![dS 0, dS 1] ![dE 0, dE 1] μ →
      IsDirected dS dE μ := fun h =>
    isDirected_iff.2 ((isDirected_iff (dS := ![dS 0, dS 1]) (dE := ![dE 0, dE 1])).1 h)
  have hac : dS 0 ≠ dS 1 := fun h => absurd (hS h) (by decide)
  have hbd : dE 0 ≠ dE 1 := fun h => absurd (hE h) (by decide)
  have hmm : (μ₀ = ![1, 0, 3, 2] ∧ μ₁ = ![3, 2, 1, 0]) ∨
      (μ₀ = ![3, 2, 1, 0] ∧ μ₁ = ![1, 0, 3, 2]) := by
    rcases pairing_eq_of_neighbours hμ₀ hμ₀₀ with h0 | h0 <;>
      rcases pairing_eq_of_neighbours hμ₁ hμ₁₁ with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hne
  have hmm' : (μ₁ = ![1, 0, 3, 2] ∧ μ₀ = ![3, 2, 1, 0]) ∨
      (μ₁ = ![3, 2, 1, 0] ∧ μ₀ = ![1, 0, 3, 2]) := by
    rcases hmm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact Or.inl ⟨h1, h0⟩
  constructor
  · rcases directed_table μ₀ μ₁ hmm (dS 0) (dE 0) (dS 1) (dE 1) hac hbd (hSE 0 0) (hSE 0 1)
      (hSE 1 0) (hSE 1 1) with ⟨hX, h0⟩ | ⟨hX, h0⟩ | ⟨hX, h1, h1', h0⟩ | ⟨hX, h1', h1, h0⟩
    · exact units_eq_neg_of_mul_eq_neg_one (hX0 _ _ (Or.inl ⟨rfl, rfl⟩) (hO hX) (hO h0))
    · exact units_eq_neg_of_mul_eq_neg_one (hX0 _ _ (Or.inr ⟨rfl, rfl⟩) hX h0)
    · have e1 := units_eq_neg_of_mul_eq_neg_one
        (hXi _ _ (Or.inl ⟨rfl, rfl⟩) (hO hX) (hO h1))
      have e2 := units_eq_of_mul_eq_one (h0i _ _ (Or.inr ⟨rfl, rfl⟩) h0 h1')
      rw [e2, e1]
    · have e1 := units_eq_neg_of_mul_eq_neg_one (hXi _ _ (Or.inr ⟨rfl, rfl⟩) hX h1')
      have e2 := units_eq_of_mul_eq_one (h0i _ _ (Or.inl ⟨rfl, rfl⟩) (hO h0) (hO h1))
      rw [e2, e1]
  · rcases directed_table μ₁ μ₀ hmm' (dS 0) (dE 0) (dS 1) (dE 1) hac hbd (hSE 0 0) (hSE 0 1)
      (hSE 1 0) (hSE 1 1) with ⟨hX, h1⟩ | ⟨hX, h1⟩ | ⟨hX, h0, h0', h1⟩ | ⟨hX, h0', h0, h1⟩
    · exact units_eq_neg_of_mul_eq_neg_one (hXi _ _ (Or.inl ⟨rfl, rfl⟩) (hO hX) (hO h1))
    · exact units_eq_neg_of_mul_eq_neg_one (hXi _ _ (Or.inr ⟨rfl, rfl⟩) hX h1)
    · have e1 := units_eq_neg_of_mul_eq_neg_one
        (hX0 _ _ (Or.inl ⟨rfl, rfl⟩) (hO hX) (hO h0))
      have e2 := units_eq_of_mul_eq_one (h0i _ _ (Or.inr ⟨rfl, rfl⟩) h0' h1)
      rw [← e2, e1]
    · have e1 := units_eq_neg_of_mul_eq_neg_one (hX0 _ _ (Or.inr ⟨rfl, rfl⟩) hX h0')
      have e2 := units_eq_of_mul_eq_one (h0i _ _ (Or.inl ⟨rfl, rfl⟩) (hO h0) (hO h1))
      rw [← e2, e1]

end KauffmanSphere

end Skein
