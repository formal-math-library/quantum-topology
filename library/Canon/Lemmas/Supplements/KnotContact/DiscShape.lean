import Canon.KnotContact.LinkDisc

/-!
# The shape of a disc on the link

A disc on the link has negative finite punctures only, or the last one is positive, at a mixed
chord.  Both cases are told by the positive finite punctures: each of them is the last one and has
the chords of the second case.

## Main results

* `Supplements.linkDiscShape_iff`.
-/

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {p : Space} {n : ℕ} {s : Fin n → Bool} {a : LinkChord K p}
  {c : Fin n → LinkChord K p}

/-- The shape of a disc on the link, read at its positive finite punctures. -/
theorem linkDiscShape_iff :
    ((∀ i, s i = false) ∨ a.IsToKnot ∧ ∃ i : Fin n, (i : ℕ) + 1 = n ∧
      s i = true ∧ (c i).IsFromKnot ∧ ∀ j ≠ i, s j = false ∧ (c j).IsPure) ↔
      ∀ i, s i = true → (i : ℕ) + 1 = n ∧ a.IsToKnot ∧ (c i).IsFromKnot ∧
        ∀ j, j ≠ i → (c j).IsPure := by
  refine ⟨fun h i hi => ?_, fun h => or_iff_not_imp_left.2 fun h0 => ?_⟩
  · obtain h | ⟨ha, j, hj, -, hc, h⟩ := h
    · exact absurd ((h i).symm.trans hi) Bool.false_ne_true
    · obtain rfl : i = j := by_contra fun e => by simp [(h i e).1] at hi
      exact ⟨hj, ha, hc, fun k hk => (h k hk).2⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h0
    rw [Bool.not_eq_false] at hi
    obtain ⟨h1, ha, hc, h2⟩ := h i hi
    refine ⟨ha, i, h1, hi, hc, fun j hj => ⟨Bool.eq_false_iff.2 fun h3 => hj ?_, h2 j hj⟩⟩
    exact Fin.ext (Nat.succ_injective ((h j h3).1.trans h1.symm))

end Supplements
