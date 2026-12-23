import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot
import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation

/-!
# Knots as closures of braids on two or more strands

Every knot is represented by the closed-up diagram of a braid word on at least two strands, and
then every position is moved by some letter, so that the diagram has no free circle and each
position has a highest crossing.
-/

namespace Canon.MelvinMorton

open BraidGroup BraidWord

variable {n : ℕ} {w : BraidWord n}

/-- When the closure of a word is a knot, its permutation is one cycle. -/
theorem sameCycle_toPerm_of_isKnotDiagram (hK : w.closureDiagram.IsKnotDiagram) (p q : Fin n) :
    (toPerm (ofWord w)).SameCycle p q := by
  have h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (ofWord w)))) = 1 := by
    rw [← numComponents_closureDiagram]; exact hK
  exact Quotient.exact
    (((Nat.card_eq_one_iff_unique.1 h).1).elim (Quotient.mk _ p) (Quotient.mk _ q))

/-- When the closure of a word on two or more strands is a knot, every position is touched. -/
theorem isTouched_of_isKnotDiagram (hn : 2 ≤ n) (hK : w.closureDiagram.IsKnotDiagram)
    (p : Fin n) : w.IsTouched p := by
  by_contra hp
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨q, hq⟩ := exists_ne p
  have hs := sameCycle_toPerm_of_isKnotDiagram hK p q
  exact hq (hs.eq_of_left (toPerm_eq_self_of_untouched hp)).symm

/-- Such a diagram has no free circle. -/
theorem numFreeCircles_eq_zero (hn : 2 ≤ n) (hK : w.closureDiagram.IsKnotDiagram) :
    w.closureDiagram.numFreeCircles = 0 := by
  show (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card = 0
  exact Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun p _ h =>
    (isTouched_of_isKnotDiagram hn hK p).elim h

/-- The diagram with one kink is the closure of one positive letter on two strands. -/
theorem curl_isIso_closureDiagram : LinkDiagram.curl.IsIso
    (BraidWord.closureDiagram ([(⟨0, by omega⟩, true)] : BraidWord 2)) :=
  ⟨by decide, Equiv.refl _, by decide, by decide⟩

/-- Every knot is represented by the closed-up diagram of a word on two or more strands. -/
theorem exists_closureDiagram_represents (K : Knot) :
    ∃ (n : ℕ) (w : BraidWord n), 2 ≤ n ∧ w.closureDiagram.Represents K.1 := by
  obtain ⟨n, w, hw⟩ : ∃ (n : ℕ) (w : BraidWord n), w.closureDiagram.Represents K.1 := by
    obtain ⟨L, hL, hb⟩ := K.1.exists_isIsotopic_isBraided
    obtain ⟨r, hr, hball⟩ := BraidTwist.exists_ball_isBraided hb
    obtain ⟨v, hv, hgen⟩ := GeneralPosition.exists_mem_isGeneric_shearLink L Metric.isOpen_ball
      (Metric.nonempty_ball.2 hr)
    obtain ⟨n, w, hw⟩ := (hball v hv).exists_closureDiagram_isProjectionOf hgen
    exact ⟨n, w, _, hL.trans (GeneralPosition.isIsotopic_shearLink L v), hw⟩
  by_cases hn : 2 ≤ n
  · exact ⟨n, w, hn, hw⟩
  have hempty : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
  have h0 : w.closureDiagram.numCrossings = 0 := by
    show w.length = 0
    cases w with
    | nil => rfl
    | cons a _ => exact hempty.elim a.1
  have hU : K.1.IsUnknot := (UnorientedDiagram.Represents.of_linkDiagram hw
      (UnorientedDiagram.isIso_refl _)).isUnknot_of_numCrossings_le_one
    (hw.numComponents_eq.trans K.2) (by omega)
  have hiso : K.1.IsIsotopic (Link.unlink 1) := by
    have h := Link.IsUnlink.isIsotopic_unlink (L := K.1) (by
      show K.1.IsIsotopicUnoriented _
      rw [K.2]; exact hU)
    rwa [K.2] at h
  exact ⟨2, _, le_rfl, (KnotExample.curl_represents_unlink.of_isIso
    curl_isIso_closureDiagram).of_isIsotopic hiso.symm⟩

end Canon.MelvinMorton
