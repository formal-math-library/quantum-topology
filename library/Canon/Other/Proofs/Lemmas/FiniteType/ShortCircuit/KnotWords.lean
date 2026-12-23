import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Words
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# Knots and their sliced words

A knot has a sliced word, any two words of isotopic knots are isotopic as words, and knots with
isotopic words are isotopic: the last is read off from braided forms of the knots by Markov's
theorem.

## Main results

* `Canon.Knot.HasWord.plainIsotopic`: words of isotopic knots are isotopic.
* `Canon.Knot.HasWord.isIsotopic`: knots with isotopic words are isotopic.
* `Canon.Knot.exists_hasWord`: every knot has a word.
-/

namespace Canon

open SlicedTangle

/-- A braid word closing to a link gives the link's diagram the word of the closure as a value. -/
theorem BraidWord.exists_hasValue_closureDiagram {n : ℕ} (w : BraidWord n) :
    ∃ v, w.closureDiagram.HasValue v ∧ PlainIsotopic [] [] w.closureSlices v := by
  obtain ⟨v, hv, i⟩ := w.exists_value_cutState
  obtain ⟨v', hv', j⟩ := w.hasValue_of_cutState hv
  exact ⟨v', hv', i.symm.trans j⟩

namespace Knot

variable {K K' : Knot} {v v' : CodeValue.Word}

/-- A value of a diagram of a knot is one of its words. -/
theorem hasWord_of_hasValue {D : LinkDiagram} (hD : D.Represents K.1) (hv : D.HasValue v)
    (hP : PlainIsotopic [] [] v v') : K.HasWord v' :=
  ⟨D, v, hD, hv, hP⟩

/-- A word isotopic to a word of a knot is one of its words. -/
theorem HasWord.congr (h : K.HasWord v) (hv : PlainIsotopic [] [] v v') : K.HasWord v' := by
  obtain ⟨D, u, hD, hu, i⟩ := h
  exact ⟨D, u, hD, hu, i.trans hv⟩

/-- Isotopic knots have the same words. -/
theorem HasWord.of_isIsotopic (h : K.HasWord v) (hK : K.1.IsIsotopic K'.1) : K'.HasWord v := by
  obtain ⟨D, u, ⟨L, hL, hD⟩, hu, i⟩ := h
  exact ⟨D, u, ⟨L, hK.symm.trans hL, hD⟩, hu, i⟩

/-- Any two words of isotopic knots are isotopic. -/
theorem HasWord.plainIsotopic (h : K.HasWord v) (h' : K'.HasWord v')
    (hK : K.1.IsIsotopic K'.1) : PlainIsotopic [] [] v v' := by
  obtain ⟨D, u, hD, hu, i⟩ := h
  obtain ⟨D', u', hD', hu', i'⟩ := h'
  exact i.symm.trans ((LinkDiagram.HasValue.of_reidemeisterEquiv hD.isPlanar hD'.isPlanar
    (hD.reidemeisterEquiv hD' hK) hu hu').trans i')

/-- A knot that closes a braid has the word of that closure. -/
theorem hasWord_of_closure {n : ℕ} {w : BraidWord n} (h : w.closureDiagram.Represents K.1) :
    K.HasWord w.closureSlices := by
  obtain ⟨u, hu, i⟩ := w.exists_hasValue_closureDiagram
  exact hasWord_of_hasValue h hu i.symm

/-- Every knot has a word. -/
theorem exists_hasWord (K : Knot) : ∃ v, K.HasWord v := by
  obtain ⟨n, β, w, -, hw⟩ := K.1.exists_closure
  exact ⟨_, hasWord_of_closure hw⟩

/-- Knots with isotopic words are isotopic. -/
theorem HasWord.isIsotopic (h : K.HasWord v) (h' : K'.HasWord v')
    (hv : PlainIsotopic [] [] v v') : K.1.IsIsotopic K'.1 := by
  obtain ⟨n, β, hK⟩ := K.1.exists_closure
  obtain ⟨m, β', hK'⟩ := K'.1.exists_closure
  obtain ⟨w, rfl, hw⟩ := id hK
  obtain ⟨w', rfl, hw'⟩ := id hK'
  have i := ((hasWord_of_closure hw).plainIsotopic h K.1.isIsotopic_refl).trans
    (hv.trans ((h'.plainIsotopic (hasWord_of_closure hw') K'.1.isIsotopic_refl)))
  have hM := TracedBraid.value_markov i
  rw [TracedBraid.value_closureSlices_eq, TracedBraid.value_closureSlices_eq] at hM
  exact BraidGroup.MarkovEquivalent.isIsotopic hM hK hK'

/-- A planar code with one component and a value is a diagram of a knot with that word. -/
theorem exists_hasWord_of_isPlanar {D : LinkDiagram} (hP : D.IsPlanar)
    (hD : D.numComponents = 1) (hv : D.HasValue v) :
    ∃ K : Knot, D.Represents K.1 ∧ K.HasWord v := by
  obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents hP
  exact ⟨⟨L, hL.numComponents_eq.symm.trans hD⟩, hL,
    hasWord_of_hasValue hL hv (LinkDiagram.HasValue.of_reidemeisterEquiv hP hP (.refl D) hv hv)⟩

end Knot

end Canon
