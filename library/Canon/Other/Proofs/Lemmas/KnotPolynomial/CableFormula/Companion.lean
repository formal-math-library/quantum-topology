import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.TorusWord
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureValues

/-!
# Ascending companion braids of low writhe

Negative stabilisations lower the writhe of a closed braid by one each, so every knot is the
closure of an ascending word on at least two strands of writhe below any bound. A cable then
needs only positive torus patterns.

## Main results

* `Canon.CableFormula.exists_isAscending_represents_writhe_le`
-/

noncomputable section

namespace Canon.CableFormula

open BraidWord BraidGroup

/-- The last letter of a stabilisation lowers the writhe by one. -/
theorem exists_stabilisation {n : ℕ} (w : BraidWord (n + 1)) :
    ∃ w' : BraidWord (n + 2), w'.closedLink.IsIsotopic w.closedLink ∧
      w'.closureDiagram.writhe = w.closureDiagram.writhe - 1 := by
  refine ⟨addInnermost w ++ [(⟨n, by omega⟩, false)],
    isIsotopic_closedLink_stabilization w n.succ_pos false _ ?_, ?_⟩
  · rw [ofWord_append, ofWord_addInnermost, stabilization]
    simp [ofWord]
  · rw [writhe_eq_sum_letterSign, writhe_eq_sum_letterSign w]
    simp [natLetters, addInnermost, letterSign, Function.comp_def]
    ring

/-- Every knot is the closure of an ascending word on at least two strands of writhe below any
bound. -/
theorem exists_isAscending_represents_writhe_le {K : Link} (hK : K.IsKnot) (B : ℤ) :
    ∃ (m : ℕ) (w : BraidWord (m + 1)), 1 ≤ m ∧ w.IsAscending ∧
      w.closureDiagram.IsKnotDiagram ∧ w.closureDiagram.writhe ≤ B ∧
      w.closureDiagram.Represents K := by
  obtain ⟨n, β, hβ⟩ := K.exists_closure
  obtain ⟨w, rfl, hw⟩ := hβ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (w.pos_of_numComponents_closureDiagram_ne_zero (by
      rw [show w.closureDiagram.numComponents = 1 from (hw.isKnotDiagram_iff).2 hK]
      exact one_ne_zero)).ne'
  have hiso : K.IsIsotopic w.closedLink := IsClosure.isIsotopic_closedLink ⟨w, rfl, hw⟩
  have step : ∀ k : ℕ, ∃ (m : ℕ) (v : BraidWord (m + 1)), k ≤ m ∧
      K.IsIsotopic v.closedLink ∧ v.closureDiagram.writhe ≤ w.closureDiagram.writhe - k := by
    intro k
    induction k with
    | zero => exact ⟨n, w, n.zero_le, hiso, by simp⟩
    | succ k ih =>
      obtain ⟨m, v, hm, hv, hwr⟩ := ih
      obtain ⟨v', hv', hwr'⟩ := exists_stabilisation v
      exact ⟨m + 1, v', by omega, hv.trans hv'.symm, by push_cast; omega⟩
  obtain ⟨m, v, hm, hv, hwr⟩ := step ((w.closureDiagram.writhe - B).toNat + 1)
  have hrep : v.closureDiagram.Represents K := ⟨_, hv, v.isProjectionOf_closedLink⟩
  obtain ⟨u, hu, huv⟩ := exists_isAscending v (hrep.isKnotDiagram_iff.2 hK)
  refine ⟨m, u, by omega, hu, (hrep.of_isIso huv).isKnotDiagram_iff.2 hK, ?_, hrep.of_isIso huv⟩
  rw [← LinkDiagram.IsIso.writhe_eq huv]
  omega

end Canon.CableFormula

end
