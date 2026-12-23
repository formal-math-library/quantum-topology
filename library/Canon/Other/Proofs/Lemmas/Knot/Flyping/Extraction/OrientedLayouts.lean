import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AlternatingInvariants
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Phase0
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Existence
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SignCount

/-!
# Layouts and orientations of two codes of one link

Two reduced alternating codes of one prime link have layouts and can be oriented as diagrams of
one oriented link, with as many crossings and one writhe.

## Main results

* `Canon.Flyping.exists_orientedLayouts`
-/

namespace Canon.Flyping

open UnorientedDiagram

variable {D D' : UnorientedDiagram} {L : Link}

/-- Layouts and orientations of two reduced alternating codes of one prime link, with as many
crossings and one writhe. -/
theorem exists_orientedLayouts (hL : L.IsPrime) (hD : D.Represents L) (hD' : D'.Represents L)
    (h : D.IsAlternating) (h' : D'.IsAlternating) (hr : D.IsReduced) (hr' : D'.IsReduced) :
    ∃ (P : D.Layout) (P' : D'.Layout), P.IsValid ∧ P'.IsValid ∧
    ∃ (E E' : LinkDiagram) (e : Fin E.numCrossings ≃ Fin D.numCrossings)
      (r : Fin E.numCrossings → Bool) (e' : Fin E'.numCrossings ≃ Fin D'.numCrossings)
      (r' : Fin E'.numCrossings → Bool),
      (∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)) ∧
      (∀ x, slotEquiv e' r' (E'.edge x) =
        D'.edge (slotEquiv (D := E'.toUnorientedDiagram) e' r' x)) ∧
      E.Represents L ∧ E'.Represents L ∧ E.numFreeCircles = 0 ∧ E'.numFreeCircles = 0 ∧
      E.numCrossings = E'.numCrossings ∧ E.writhe = E'.writhe := by
  obtain ⟨hp, -, h₀, -⟩ := isConnected_of_isPrime hD hL hr h
  obtain ⟨hp', -, h₀', -⟩ := isConnected_of_isPrime hD' hL hr' h'
  obtain ⟨P, hP⟩ := hp.exists_isValid_layout
  obtain ⟨P', hP'⟩ := hp'.exists_isValid_layout
  obtain ⟨E, hE, hEL⟩ := hD.exists_linkDiagram
  obtain ⟨E', hE', hEL'⟩ := hD'.exists_linkDiagram
  obtain ⟨hn₁, hn₂⟩ := hEL.numPositive_eq_and_numNegative_eq hEL' (hE.isAlternating_iff.2 h)
    (hE.isReduced_iff.2 hr) (hE'.isAlternating_iff.2 h') (hE'.isReduced_iff.2 hr')
  obtain ⟨hf, e, r, hedge⟩ := isIso_iff.1 hE
  obtain ⟨hf', e', r', hedge'⟩ := isIso_iff.1 hE'
  exact ⟨P, P', hP, hP', E, E', e, r, e', r', hedge, hedge', hEL, hEL', hf.trans h₀,
    hf'.trans h₀', by rw [← E.numPositive_add_numNegative, ← E'.numPositive_add_numNegative,
      hn₁, hn₂], by rw [E.writhe_eq_sub, E'.writhe_eq_sub, hn₁, hn₂]⟩

end Canon.Flyping
