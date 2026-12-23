import Canon.Other.Proofs.Lemmas.Combinatorics.Farey

/-!
# Separation of cusps by chords

A chord divides the other cusps into the two open arcs between its ends; two chords cross exactly
when the ends of one lie in different arcs of the other.
-/

namespace Canon.FareyCusp

variable {a b c d : FareyCusp}

/-- A cusp other than the ends of a chord lies on one side of it. -/
lemma sbtw_or_sbtw (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : sbtw a c b ∨ sbtw b c a := by
  show 0 < turn a c b ∨ 0 < turn b c a
  have hne : turn a c b ≠ 0 := by
    simp only [turn, mul_ne_zero_iff, det_ne_zero_iff]
    exact ⟨⟨hca.symm, hcb⟩, hab.symm⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (by rw [turn_reverse a c b]; omega)
  · exact Or.inl h

/-- The ends of a strictly ordered triple are different. -/
lemma ne_of_sbtw (h : sbtw a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  ⟨fun e => sbtw_irrefl_left (e ▸ h), fun e => sbtw_irrefl_right (e ▸ h),
    fun e => sbtw_irrefl_left_right (e ▸ h)⟩

/-- Chords cross when the ends of the second lie strictly on different sides of the first. -/
lemma crosses_iff_sbtw :
    Crosses a b c d ↔ (sbtw a c b ∧ sbtw b d a) ∨ (sbtw a d b ∧ sbtw b c a) := by
  rw [crosses_iff_turn, mul_neg_iff]
  show _ ↔ (0 < turn a c b ∧ 0 < turn b d a) ∨ (0 < turn a d b ∧ 0 < turn b c a)
  rw [turn_reverse a d b, turn_reverse a c b]
  omega

/-- A chord with ends strictly on both sides of another crosses it. -/
lemma crosses_of_sbtw (h₁ : sbtw a c b) (h₂ : sbtw b d a) : Crosses a b c d :=
  crosses_iff_sbtw.2 (Or.inl ⟨h₁, h₂⟩)

/-- In a quadrilateral the diagonals cross. -/
lemma crosses_diagonals (habc : sbtw a b c) (hacd : sbtw a c d) : Crosses a c b d :=
  crosses_of_sbtw habc (sbtw_cyclic_left hacd)

/-- A chord crossing the diagonal `b d` of a quadrilateral `a, b, c, d` crosses one of its sides,
unless it is the other diagonal. -/
lemma crosses_side_of_crosses_diagonal {p q : FareyCusp} (habc : sbtw a b c) (hacd : sbtw a c d)
    (h : Crosses b d p q) :
    Crosses a b p q ∨ Crosses b c p q ∨ Crosses c d p q ∨ Crosses d a p q ∨
      (p = a ∧ q = c) ∨ (p = c ∧ q = a) := by
  have hbcd : sbtw b c d :=
    sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left hacd) (sbtw_cyclic_right habc))
  have hdab : sbtw d a b := sbtw_cyclic_right (sbtw_trans_right habc hacd)
  -- the case in which `p` is on the side of `c`
  have key : ∀ p q, sbtw b p d → sbtw d q b →
      Crosses a b p q ∨ Crosses b c p q ∨ Crosses c d p q ∨ Crosses d a p q ∨ (p = c ∧ q = a) := by
    intro p q hp hq
    by_cases hpc : p = c
    · by_cases hqa : q = a
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, hqa⟩)))
      subst hpc
      obtain ⟨hdq, -, -⟩ := ne_of_sbtw hq
      rcases sbtw_or_sbtw (ne_of_sbtw hdab).1 hdq.symm hqa with hh | hh
      · exact Or.inr (Or.inr (Or.inr (Or.inl (crosses_iff_sbtw.2 (Or.inr ⟨hh, hacd⟩)))))
      · exact Or.inl (crosses_iff_sbtw.2 (Or.inr ⟨sbtw_cyclic_right
          (sbtw_trans_right (sbtw_cyclic_left hq) (sbtw_cyclic_left hh)),
          sbtw_cyclic_left habc⟩))
    obtain ⟨hbp, -, -⟩ := ne_of_sbtw hp
    rcases sbtw_or_sbtw (ne_of_sbtw hbcd).1 hbp.symm hpc with hh | hh
    · exact Or.inr (Or.inl (crosses_of_sbtw hh
        (sbtw_cyclic_left (sbtw_trans_right hbcd (sbtw_cyclic_right hq)))))
    · exact Or.inr (Or.inr (Or.inl (crosses_of_sbtw
        (sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left hp) (sbtw_cyclic_left hh)))
        (sbtw_trans_right hq (sbtw_cyclic_right hbcd)))))
  rcases crosses_iff_sbtw.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases key p q h₁ h₂ with e | e | e | e | e
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)),
      Or.inr (Or.inr (Or.inr (Or.inl e))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))]
  · rcases key q p h₁ h₂ with e | e | e | e | ⟨e, e'⟩
    exacts [Or.inl (crosses_swap_right.1 e), Or.inr (Or.inl (crosses_swap_right.1 e)),
      Or.inr (Or.inr (Or.inl (crosses_swap_right.1 e))),
      Or.inr (Or.inr (Or.inr (Or.inl (crosses_swap_right.1 e)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e', e⟩))))]

/-- A chord crossing a side of a triangle crosses another side or ends at the third corner. -/
lemma crosses_triangle {u v : FareyCusp} (h : Crosses a b u v) :
    Crosses b c u v ∨ Crosses c a u v ∨ u = c ∨ v = c := by
  unfold Crosses at *
  rcases lt_trichotomy (det c u * det c v) 0 with h₀ | h₀ | h₀
  · rcases mul_neg_iff.1 h with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
    · refine Or.inr (Or.inl (mul_neg_of_neg_of_pos h₀ ?_))
      rcases mul_neg_iff.1 h with ⟨h₁, -⟩ | ⟨-, h₃⟩
      · exact h₁
      · exact absurd h₂ h₃.not_gt
    · exact Or.inl (mul_neg_of_pos_of_neg h₂ h₀)
  · rcases mul_eq_zero.1 h₀ with e | e <;> rw [det_eq_zero_iff] at e
    exacts [Or.inr (Or.inr (Or.inl e.symm)), Or.inr (Or.inr (Or.inr e.symm))]
  · rcases mul_neg_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Or.inl (mul_neg_of_neg_of_pos h₂ h₀)
    · exact Or.inr (Or.inl (mul_neg_of_pos_of_neg h₀ h₁))

/-- No chord crosses all three sides of a triangle. -/
lemma not_crosses_three {u v : FareyCusp} (h₁ : Crosses a b u v) (h₂ : Crosses b c u v)
    (h₃ : Crosses c a u v) : False := by
  unfold Crosses at *
  have h := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h₁ h₂) h₃
  nlinarith [mul_self_nonneg (det a u * det a v * (det b u * det b v) * (det c u * det c v))]

/-- Noncrossing chords give a triangle at most one third corner on each side. -/
lemma eq_of_noncrossing {r : FareyCusp → FareyCusp → Prop}
    (hr : ∀ p q u v, r p q → r u v → ¬Crosses p q u v) {c' : FareyCusp}
    (h : sbtw a b c) (hbc : r b c) (hac : r a c) (h' : sbtw a b c') (hbc' : r b c')
    (hac' : r a c') :
    c = c' := by
  by_contra hne
  rcases sbtw_or_sbtw (ne_of_sbtw h').2.2.symm (ne_of_sbtw h).2.2 hne with hs | hs
  · exact hr _ _ _ _ hac hbc' (crosses_diagonals h hs)
  · exact hr _ _ _ _ hac' hbc (crosses_diagonals h' (sbtw_cyclic_left (sbtw_cyclic_left hs)))

end Canon.FareyCusp
