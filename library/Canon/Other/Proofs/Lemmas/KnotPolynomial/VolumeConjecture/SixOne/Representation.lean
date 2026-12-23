import Canon.Other.Proofs.Lemmas.Braid.Closure.Realisation
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror

/-!
# The closed word represents the knot `6₁`

The closure of `σ₁ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹ σ₁ σ₂⁻¹` represents every knot `6₁` up to reversal and mirror
image.

## Main results

* `Canon.SixOne.exists_represents_word`
-/

noncomputable section

namespace Canon.SixOne

/-- The closed word represents whatever the oriented code of `J(2, -4)` represents. -/
theorem represents_word_of_represents_twistCode {L : Link} (h : twistCode.Represents L) :
    word.closureDiagram.Represents L := by
  obtain ⟨L', hL'⟩ := word.exists_represents_closureDiagram (by norm_num)
  exact hL'.of_isIsotopic (twistCode_reidemeisterEquiv.isIsotopic_of_represents h hL').symm

/-- The closed word represents a knot `6₁`, its reverse or one of their mirror images. -/
theorem exists_represents_word {K : Knot} (hK : K.IsSixOne) :
    ∃ L : Link, (L = K.1 ∨ L = K.1.reverse ∨ L = K.1.mirror ∨ L = K.1.reverse.mirror) ∧
      word.closureDiagram.Represents L := by
  rcases hK with h | h
  · rcases h.represents_or_represents_reverse K.2 doubleTwistDiagram_isIso_twistCode.symm with
      h | h
    · exact ⟨_, .inl rfl, represents_word_of_represents_twistCode h⟩
    · exact ⟨_, .inr (.inl rfl), represents_word_of_represents_twistCode h⟩
  · rcases h.represents_or_represents_reverse K.2 doubleTwistDiagram_isIso_mirror.symm with h | h
    · exact ⟨_, .inr (.inr (.inl rfl)), represents_word_of_represents_twistCode
        (LinkDiagram.mirror_mirror twistCode ▸ h.mirror)⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), represents_word_of_represents_twistCode
        (LinkDiagram.mirror_mirror twistCode ▸ h.mirror)⟩

end Canon.SixOne

end
