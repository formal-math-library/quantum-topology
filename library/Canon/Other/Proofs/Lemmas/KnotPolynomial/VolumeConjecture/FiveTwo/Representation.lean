import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.DoubleTwistDiagrams
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror

/-!
# The closed word represents the knot `5₂`

The closure of `σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁` represents every knot `5₂` up to reversal and mirror image.

## Main results

* `Canon.FiveTwo.represents_word_of_represents_fiveTwo`
* `Canon.FiveTwo.exists_represents_word`
-/

noncomputable section

namespace Canon.FiveTwo

/-- The closed word represents whatever the five crossing code of `5₂` represents. -/
theorem represents_word_of_represents_fiveTwo {L : Link}
    (h : LinkDiagram.fiveTwo.Represents L) : word.closureDiagram.Represents L := by
  obtain ⟨L', hL'⟩ := word.exists_represents_closureDiagram (by norm_num)
  exact hL'.of_isIsotopic (reidemeisterEquiv_word.isIsotopic_of_represents hL' h)

/-- The closed word represents a knot `5₂`, its reverse or one of their mirror images. -/
theorem exists_represents_word {K : Knot} (hK : K.IsFiveTwo) :
    ∃ L : Link, (L = K.1 ∨ L = K.1.reverse ∨ L = K.1.mirror ∨ L = K.1.reverse.mirror) ∧
      word.closureDiagram.Represents L := by
  rcases hK with h | h
  · rcases h.represents_or_represents_reverse K.2 fiveTwo_isIso_doubleTwistDiagram with h | h
    · exact ⟨_, .inl rfl, represents_word_of_represents_fiveTwo h⟩
    · exact ⟨_, .inr (.inl rfl), represents_word_of_represents_fiveTwo h⟩
  · rcases h.represents_or_represents_reverse K.2 fiveTwo_mirror_isIso_doubleTwistDiagram with h | h
    · exact ⟨_, .inr (.inr (.inl rfl)), represents_word_of_represents_fiveTwo
        (LinkDiagram.mirror_mirror LinkDiagram.fiveTwo ▸ h.mirror)⟩
    · exact ⟨_, .inr (.inr (.inr rfl)), represents_word_of_represents_fiveTwo
        (LinkDiagram.mirror_mirror LinkDiagram.fiveTwo ▸ h.mirror)⟩

end Canon.FiveTwo

end
