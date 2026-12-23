/-
Crossings of chords before and after sliding an end to the preceding point.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic

/-!
# Sliding ends of chords

Let `b` follow `a` immediately in `R`.  The chord `xb` slides to `xa`.  Two slid chords cross
exactly when the chords do, unless an end of one becomes the first end of the other; then the
chords cross according to the order of their second ends.
-/

namespace StableMappingClass.Chord

variable {P : Type*} [LinearOrder P] {R : Set P} {a b a' b' x x' p q : P}

/-- Moving an end past no other end does not change crossings. -/
theorem IsNext.linked_iff (h : IsNext R a b) (hp : p ∈ R) (hq : q ∈ R) (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) : Linked x b p q ↔ Linked x a p q := by
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2 p hp
  have h₃ := h.2.2.2 q hq
  grind [Linked, Between]

/-- Crossing of two chords in terms of the slid ones. -/
theorem linked_slide_iff (h : IsNext R a b) (h' : IsNext R a' b') (hx : x ∈ R) (hx' : x' ∈ R)
    (hxb : x ≠ b) (hxb' : x ≠ b') (hx'b : x' ≠ b) (hx'b' : x' ≠ b') (hab' : a ≠ b')
    (ha'b : a' ≠ b) :
    Linked x b x' b' ↔
      Linked x a x' a' ∨ (a' = x ∧ Between x a x') ∨ (a = x' ∧ Between x' a' x) := by
  by_cases haa : a = a'
  · subst haa
    obtain rfl := h.right_unique h'
    grind [Linked, Between]
  · have hbb : b ≠ b' := fun e => haa (h.left_unique (e ▸ h'))
    have k₁ := h.2.2.2 x hx
    have k₂ := h.2.2.2 x' hx'
    have k₃ := h.2.2.2 a' h'.1
    have k₄ := h.2.2.2 b' h'.2.1
    have l₁ := h'.2.2.2 x hx
    have l₂ := h'.2.2.2 x' hx'
    have l₃ := h'.2.2.2 a h.1
    have l₄ := h'.2.2.2 b h.2.1
    have n₁ := h.2.2.1
    have n₂ := h'.2.2.1
    by_cases e₁ : a' = x
    · subst e₁
      by_cases e₂ : x' = a
      · subst e₂
        exact iff_of_false (by grind [Linked, Between]) (by grind [Linked, Between])
      · refine Iff.trans (b := Between a' a x') ?_ ?_
        · grind [Linked, Between]
        · exact ⟨fun k => Or.inr (Or.inl ⟨rfl, k⟩), fun k => k.elim
            (fun k => absurd k (by grind [Linked, Between]))
            fun k => k.elim And.right fun k => absurd k.1.symm e₂⟩
    · by_cases e₂ : a = x'
      · subst e₂
        refine Iff.trans (b := Between a a' x) ?_ ?_
        · grind [Linked, Between]
        · exact ⟨fun k => Or.inr (Or.inr ⟨rfl, k⟩), fun k => k.elim
            (fun k => absurd k (by grind [Linked, Between]))
            fun k => k.elim (fun k => absurd k.1 e₁) And.right⟩
      · simp only [e₁, e₂, false_and, or_false]
        rw [h.linked_iff hx' h'.2.1 (Ne.symm e₂) hx'b (Ne.symm hab') hbb.symm, linked_comm,
          h'.linked_iff hx h.1 (Ne.symm e₁) hxb' haa hab', linked_comm]

/-- Crossing of a slid chord with a chord. -/
theorem linked_of_linked_slid (h : IsNext R a b) (h' : IsNext R a' b') (hx : x ∈ R) (hx' : x' ∈ R)
    (hxb' : x ≠ b') (hx'b : x' ≠ b) (hx'b' : x' ≠ b') (hab' : a ≠ b')
    (ha'b : a' ≠ b) (hl : Linked x a x' b') :
    Linked x b x' b' ∨ (a' = a ∧ Between a x x') := by
  by_cases haa : a = a'
  · subst haa
    obtain rfl := h.right_unique h'
    refine Or.inr ⟨rfl, ?_⟩
    have k₁ := h.2.2.2 x hx
    have k₂ := h.2.2.2 x' hx'
    have n₁ := h.2.2.1
    grind [Linked, Between]
  · have hbb : b ≠ b' := fun e => haa (h.left_unique (e ▸ h'))
    by_cases hxa : x' = a
    · subst hxa
      exact absurd hl (by grind [Linked, Between])
    · exact Or.inl ((h.linked_iff hx' h'.2.1 hxa hx'b (Ne.symm hab') hbb.symm).mpr hl)

/-- The first end of a slid chord sees the old end beside the new one. -/
theorem IsNext.between_of_mem (h : IsNext R a b) (hx : x ∈ R) (hxa : x ≠ a) (hxb : x ≠ b) :
    Between a b x := by
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2 x hx
  grind [Between]

end StableMappingClass.Chord
