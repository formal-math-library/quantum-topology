import Canon.Other.Proofs.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.OddSquares
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups

/-!
# The character ring of every surface group is reduced

A free group, the group of a closed orientable surface of any genus and that of a closed
non-orientable surface with any number of cross-caps all have reduced character rings.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

open Canon.SurfaceWord (orientableWord squaresWord)

/-- The character ring of every closed orientable surface group is reduced. -/
theorem isReduced_characterRing_orientableWord_of_any :
    ∀ g : ℕ, IsReduced (characterRing (PresentedGroup {orientableWord g}))
  | 0 => isReduced_characterRing_orientableWord_zero
  | 1 => isReduced_characterRing_orientableWord_one
  | _ + 2 => isReduced_characterRing_orientableWord (by omega)

/-- The character ring of every closed non-orientable surface group is reduced. -/
theorem isReduced_characterRing_squaresWord {k : ℕ} (hk : 1 ≤ k) :
    IsReduced (characterRing (PresentedGroup {squaresWord k})) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨e⟩ := SurfaceWord.nonempty_mulEquiv_nonorientableWord m
    have : IsReduced (characterRing (PresentedGroup {SurfaceWord.nonorientableWord m})) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact isReduced_characterRing_nonorientableWord_zero
      · exact isReduced_characterRing_nonorientableWord hm
    exact isReduced_characterRing_of_mulEquiv e.symm
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact isReduced_characterRing_squaresWord_one
    · have := isReduced_representationRing_squaresWord_odd hm
      exact isReduced_of_injective (characterRing _).val Subtype.val_injective

/-- A group with one of the presentations of a compact surface group has reduced character
ring. -/
theorem isReduced_characterRing_of_surfaceGroup {G : Type*} [Group G]
    (h : IsFreeGroup G ∨ (∃ g, Nonempty (G ≃* PresentedGroup {orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧ Nonempty (G ≃* PresentedGroup {squaresWord k})) :
    IsReduced (characterRing G) := by
  rcases h with h | ⟨g, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · exact isReduced_characterRing_of_isFreeGroup
  · have := isReduced_characterRing_orientableWord_of_any g
    exact isReduced_characterRing_of_mulEquiv e.symm
  · have := isReduced_characterRing_squaresWord hk
    exact isReduced_characterRing_of_mulEquiv e.symm

end Canon.CharacterVariety.Relator
