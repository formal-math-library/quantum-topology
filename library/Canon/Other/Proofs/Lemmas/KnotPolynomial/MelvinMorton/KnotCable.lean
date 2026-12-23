import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureKnot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureTurning
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableBracket
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.ModelWeight

/-!
# Cable brackets of closed braids with the turning round the axis

Every knot is the closure of an ascending word, and the brackets of the cables of such a diagram
are state sums over letters in which the edges round the axis turn once against the letters.
-/

noncomputable section

namespace Canon.MelvinMorton

open BraidWord QHolonomicity

variable {n : ℕ} {w : BraidWord n}

/-- The bracket of a cable of an ascending closed braid is the state sum over letters with the
standard turning. -/
theorem kauffmanBracket_cable_closureDiagram (hw : ∀ p, IsTouched w p) (hn : 0 < n)
    (hasc : IsAscending w) (j : w.closureDiagram.Component → ℕ) :
    (w.closureDiagram.cable j).kauffmanBracket = circleValue ^ (∑ k, j (Sum.inr k)) *
      cableStateSum laurentVariable w.closureDiagram (axisTurning w) j := by
  obtain ⟨e, he, hs⟩ := exists_hasTurning_closureDiagram hw (A := laurentVariable) hasc hn
  rw [← hs]
  exact kauffmanBracket_cable_eq
    (sum_states_eq_cableStateSum laurentVariable e
      (hasModelWeight_of_hasTurning laurentVariable he))

/-- Every knot is represented by the closure of an ascending word on two or more strands. -/
theorem exists_isAscending_represents (K : Knot) :
    ∃ (n : ℕ) (w : BraidWord n), 2 ≤ n ∧ IsAscending w ∧ w.closureDiagram.Represents K.1 := by
  obtain ⟨n, v, hn, hv⟩ := exists_closureDiagram_represents K
  obtain ⟨w, hw, hiso⟩ := exists_isAscending v (hv.isKnotDiagram_iff.2 K.2)
  exact ⟨n, w, hn, hw, hv.of_isIso hiso⟩

end Canon.MelvinMorton

end
