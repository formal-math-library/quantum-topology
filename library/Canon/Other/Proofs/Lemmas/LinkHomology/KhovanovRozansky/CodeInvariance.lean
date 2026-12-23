import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InvarianceReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingIndependence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RenumberingInvariance

/-!
# Isomorphic codes and markings

The complexes of two isomorphic codes, with any markings, are isomorphic. This is the step for
isomorphisms in the reduction of invariance to single moves.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

/-- Isomorphic codes have, for all markings, complexes that differ by the shift of their crossings,
which is none. -/
theorem IsShiftedComplex.of_isIso {b : ℕ} (n : ℕ) {D D' : VirtualTangleDiagram b}
    (h : D.IsIso D') : IsShiftedComplex n D D' := by
  intro ε hε
  obtain ⟨hf, hin, e, he⟩ := h
  refine ⟨hin.symm.trans hε, fun μ μ' => ?_⟩
  obtain ⟨μ₀, H⟩ := Marking.exists_tangleComplex_iso_of_isIso ⟨hf, hin, e, he⟩ μ
  obtain ⟨i⟩ := H n ε hε (hin.symm.trans hε)
  obtain ⟨j⟩ := Marking.nonempty_tangleComplex_iso_marking n (hin.symm.trans hε) μ₀ μ'
  have hk : (0 : ZMod 2) = D.numCrossings + D'.numCrossings := by
    have : D.numCrossings = D'.numCrossings := by simpa using Fintype.card_congr e
    rw [this, CharTwo.add_self_eq_zero]
  exact ⟨i ≪≫ j ≪≫ (shiftComplexesZero n _ _ _).symm ≪≫ shiftComplexesCongr n _ _ hk rfl _⟩

end Canon.LinkHomology.KhovanovRozansky
