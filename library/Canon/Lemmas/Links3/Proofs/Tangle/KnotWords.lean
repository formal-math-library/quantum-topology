/-
The words of a knot and the official codes of sliced diagrams.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedCode
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal

/-!
# The words of a knot and the official codes of sliced diagrams

A knot has a closed sliced word, `Canon.Knot.HasWord`, when a diagram of the knot has that word as
its value, up to isotopy of words.  This happens exactly when the code of the word is a diagram of
the knot.  A knot thus has one of the words with given slices, without directions, exactly when the
official code of these slices is a diagram of the knot.

## Main results

* `Published3.Links.KnotWords.hasWord_iff_represents`: a knot has a word exactly when it is
  represented by the code of the word.
* `Published3.Links.KnotWords.exists_hasWord_iff`: the same for the official code of the slices.
-/

namespace Published3.Links.KnotWords

open Canon Canon.SlicedTangle Canon.UnorientedWord Diagram Diagram.Sliced SlicedCode
open scoped Manifold

/-- **A knot has a closed word exactly when the code of the word represents the knot.** -/
theorem hasWord_iff_represents {K : Canon.Knot} (d : SlicedTangle Unit (NoCoupon Unit) [] []) :
    K.HasWord d.slices ↔ d.linkDiagram.Represents K.1 := by
  obtain ⟨v, hv, i⟩ := d.exists_hasValue_linkDiagram
  refine ⟨fun ⟨D, u, hD, hu, j⟩ => ?_, fun h => Knot.hasWord_of_hasValue h hv i⟩
  obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram d)
  exact hL.of_isIsotopic (hL.isIsotopic_of_plainIsotopic hD hv hu (i.trans j.symm))

/-- With all strands reversed, a closed diagram has the reversed code. -/
theorem isIso_linkDiagram_redirect (d : SlicedTangle Unit (NoCoupon Unit) [] []) :
    d.linkDiagram.reverse.IsIso (d.redirect (κ' := Unit) id fun _ => true).linkDiagram := by
  obtain ⟨e, -, hfree, hpos, hedge⟩ := linkDiagram_redirect (κ' := Unit) id (fun _ => true) d
    (fun _ => ()) (fun _ => ()) fun c =>
      List.getElem?_eq_getElem (by rw [length_crossingLabels]; exact c.2)
  refine ⟨hfree, e, fun c => (hpos c).trans (beq_true _), fun x => ?_⟩
  have h := hedge (x.1, x.2 + 2)
  simp only [if_true, add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero] at h
  refine Eq.trans ?_ h.symm
  erw [UnorientedDiagram.rotate_edge]
  exact Prod.ext rfl ((show ∀ u : Fin 4, u - 2 = u + 2 by decide) _)

/-- A closed word without directions draws a knot exactly when the knot has one of the words with
these slices. -/
theorem draws_iff_exists_hasWord {K : Canon.Knot} {A : List UnorientedSlice} :
    Draws A K.1 ↔ ∃ d : SlicedTangle Unit (NoCoupon Unit) [] [],
      forget d.slices = A ∧ K.HasWord d.slices := by
  constructor
  · rintro ⟨d, L, hd, hL, hiso⟩
    have h : d.linkDiagram.toUnorientedDiagram.Represents K.1 :=
      (UnorientedDiagram.Represents.of_linkDiagram hL
        ⟨rfl, .refl _, fun _ => false, fun x => by simp⟩).of_isIsotopicUnoriented hiso.symm
    rcases h.represents_or_represents_reverse (D₀ := d.linkDiagram) K.2
      ⟨rfl, .refl _, fun _ => false, fun x => by simp⟩ with h | h
    · exact ⟨d, hd, (hasWord_iff_represents d).2 h⟩
    · refine ⟨d.redirect id fun _ => true, (forgetDirections_redirect _ _ d).trans hd,
        (hasWord_iff_represents _).2 ?_⟩
      have := h.reverse.of_isIso (isIso_linkDiagram_redirect d)
      rwa [Link.reverse_reverse] at this
  · rintro ⟨d, hd, h⟩
    exact ⟨d, K.1, hd, (hasWord_iff_represents d).1 h,
      (Link.isIsotopic_refl _).isIsotopicUnoriented⟩

/-- **A knot has a word with the slices of given rows exactly when the official code of these rows,
with one of its directions, is a diagram of the knot.** -/
theorem exists_hasWord_iff {W : List (List Elementary)} (hW : IsSliced W 0 0)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    (∃ d : SlicedTangle Unit (NoCoupon Unit) [] [],
      forget d.slices = (wordPieces 0 W).flatMap pieceSlices ∧
        L.toPeriodOneKnot.HasWord d.slices) ↔
      ∃ o : (toPD W).Orientation, (toPD W).IsDiagramOf o L :=
  draws_iff_exists_hasWord.symm.trans (draws_iff hW)

end Published3.Links.KnotWords
