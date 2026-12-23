/-
The reduced words of the longest element of the Weyl group of `GL₃`.
-/
import Canon.Lemmas.RootSystem.GL3Weyl
import Canon.RepresentationTheory.QuantumGroup.PBW

/-!
# The reduced words of the longest element of the Weyl group of `GL₃`

For the base `{α, β}` of the root datum of `GL₃` (indices `0` and `1`) the longest element of the
Weyl group `S₃` has exactly two reduced words, `s_α s_β s_α` and `s_β s_α s_β`.
-/

open RootPairing

namespace RootPairingExamples

attribute [local instance] gl3_isReduced

/-- The product of a word of three reflections of `GL₃` is the longest element for the base
`gl3Base` exactly when the composite of the three permutations of the roots sends each of the
three positive roots to a negative one. -/
theorem gl3_isLongestElement_three (a b c : Fin 6) :
    gl3Base.IsLongestElement ([a, b, c].map (weylGroup.ofIdx gl3)).prod ↔
      ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)),
        gl3Perm a (gl3Perm b (gl3Perm c i)) ∉ ({0, 1, 2} : Finset (Fin 6)) := by
  refine forall_congr' fun i => ?_
  rw [gl3_isPos_iff, gl3_isPos_iff, gl3_weylGroupToPerm_three]

/-- The reduced words of the longest element of the Weyl group of `GL₃` in the simple reflections
of the base `gl3Base` are `s_α s_β s_α` and `s_β s_α s_β`, and no others. -/
theorem gl3_isReducedWordOfLongest_iff (w : List (Fin 6)) :
    gl3Base.IsReducedWordOfLongest w ↔ w = [0, 1, 0] ∨ w = [1, 0, 1] := by
  constructor
  · rintro ⟨hs, hl, hlen⟩
    rw [gl3_card_isPos] at hlen
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
    rw [gl3_isLongestElement_three] at hl
    have ha : a ∈ ({0, 1} : Finset (Fin 6)) := hs a (by simp)
    have hb : b ∈ ({0, 1} : Finset (Fin 6)) := hs b (by simp)
    have hc : c ∈ ({0, 1} : Finset (Fin 6)) := hs c (by simp)
    clear hs hlen
    revert a b c
    decide
  · rintro (rfl | rfl)
    · exact ⟨by decide, (gl3_isLongestElement_three 0 1 0).2 (by decide), gl3_card_isPos.symm⟩
    · exact ⟨by decide, (gl3_isLongestElement_three 1 0 1).2 (by decide), gl3_card_isPos.symm⟩

end RootPairingExamples
