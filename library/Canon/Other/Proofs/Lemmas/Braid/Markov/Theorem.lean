import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureValue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureValue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureWord
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Moves
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem

/-!
# Markov's theorem

Braids with isotopic closures are Markov equivalent.
-/

namespace Canon.BraidGroup

open SlicedTangle

/-- Braid words with Reidemeister equivalent planar closure diagrams spell Markov equivalent
braids. -/
theorem markovEquivalent_of_reidemeisterEquiv {n m : ℕ} {w : BraidWord n} {w' : BraidWord m}
    (hw : w.closureDiagram.IsPlanar) (hw' : w'.closureDiagram.IsPlanar)
    (hR : w.closureDiagram.ReidemeisterEquiv w'.closureDiagram) :
    MarkovEquivalent (ofWord w) (ofWord w') := by
  have key : ∀ {k : ℕ} (u : BraidWord k), ∃ v,
      u.closureDiagram.HasValue v ∧ PlainIsotopic [] [] u.closureSlices v := fun u => by
    obtain ⟨v, hv, i⟩ := u.exists_value_cutState
    obtain ⟨v', hv', j⟩ := u.hasValue_of_cutState hv
    exact ⟨v', hv', i.symm.trans j⟩
  obtain ⟨v, hv, i⟩ := key w
  obtain ⟨v', hv', j⟩ := key w'
  have h := TracedBraid.value_markov
    (i.trans ((LinkDiagram.HasValue.of_reidemeisterEquiv hw hw' hR hv hv').trans j.symm))
  rwa [TracedBraid.value_closureSlices_eq, TracedBraid.value_closureSlices_eq] at h

/-- Braids with isotopic closures are Markov equivalent. -/
theorem IsClosure.markovEquivalent {n m : ℕ} {β : BraidGroup n} {β' : BraidGroup m} {L L' : Link}
    (hL : IsClosure β L) (hL' : IsClosure β' L') (hiso : L.IsIsotopic L') :
    MarkovEquivalent β β' := by
  obtain ⟨w, rfl, hw⟩ := hL
  obtain ⟨w', rfl, hw'⟩ := hL'
  have hR := hw.reidemeisterEquiv hw' hiso
  obtain ⟨M, -, hM⟩ := hw
  obtain ⟨M', -, hM'⟩ := hw'
  exact markovEquivalent_of_reidemeisterEquiv hM.isPlanar hM'.isPlanar hR

end Canon.BraidGroup
