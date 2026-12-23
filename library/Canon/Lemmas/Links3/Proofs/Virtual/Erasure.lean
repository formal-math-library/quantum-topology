import Canon.Lemmas.SharedLemmasB.Proofs.VirtualLinks
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Gauss

/-!
# Deleting arrows of a Gauss diagram and visits of paired points

`LinkGaussDiagram.IsDeletion` deletes arrows from a Gauss diagram.  The proofs on virtual links
erase arrows along a given embedding of those that stay, and erase crossings of paired points on
fixed circles.  `SharedLemmasB.successorForm` is the form in which they store a Gauss diagram.

## Main results

* `exists_erasesBy_iff`: `Canon.GaussDiagram.ErasesBy` for some embedding is a deletion.
* `exists_erasesVisits_iff`: `Canon.PairedPoints.ErasesVisits` deletes the arrows of the erased
  crossings from the Gauss diagram that the points realise.
-/

open Function GaussDiagramB SharedLemmasB Canon

namespace Published3.Links.Erasure

variable {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}

/-- What is erased from the form of a Gauss diagram with the other marking is deleted. -/
theorem isDeletion_of_isErasure (h : (successorForm A).IsErasure (successorForm B) S) :
    A.IsDeletion S B := by
  obtain ⟨hc, e, hr, hs, hn⟩ := h
  have hS : ∀ p : Fin B.m × Bool, (Prod.map e id p : Fin A.m × Bool).1 ∉ S := fun p =>
    (hr _).1 ⟨p.1, rfl⟩
  have key : ∀ p, ∃ k > 0, (A.next ^ k) (Prod.map e id p) = Prod.map e id (B.next p) ∧
      ∀ j, 0 < j → j < k → ((A.next ^ j) (Prod.map e id p)).1 ∈ S := fun p => by
    obtain ⟨k, hk, hk', hj⟩ := hn (endFlip B.m p)
    refine ⟨k, hk, (endFlip A.m).injective ?_, fun j h0 h1 => ?_⟩
    · rw [← successorForm_iterate]
      refine hk'.trans (congrArg _ (successorForm_next B rfl))
    · have := hj j h0 h1
      rwa [show Prod.map e id (endFlip B.m p) = endFlip A.m (Prod.map e id p) from rfl,
        successorForm_iterate] at this
  refine ⟨e, ?_, fun a => ?_, fun p q => ⟨fun h => h ▸ key p, fun ⟨k, hk, hk', hj⟩ => ?_⟩, ?_⟩
  · ext a
    simpa using hr a
  · have := hs a
    rcases Int.units_eq_one_or (B.sign a) with h | h <;>
      rcases Int.units_eq_one_or (A.sign (e a)) with h' | h' <;> simp_all
  · obtain ⟨l, hl, hl', hi⟩ := key p
    have hkl : k = l := by
      rcases lt_trichotomy k l with h | h | h
      · exact absurd (hk' ▸ hi k hk h) (hS q)
      · exact h
      · exact absurd (hl' ▸ hj l hl h) (hS _)
    subst hkl
    exact (e.injective.prodMap injective_id) (hl'.symm.trans hk')
  · rw [← numCircles_successorForm, ← numCircles_successorForm, hc]

/-- **Erasing along an embedding.**  Erasing the arrows in `S` along some embedding of the others is
deleting them. -/
theorem exists_erasesBy_iff :
    (∃ e, (successorForm A).ErasesBy (successorForm B) S e) ↔ A.IsDeletion S B :=
  (GaussDiagram.isErasure_iff S).symm.trans ⟨isDeletion_of_isErasure, isErasure_successorForm⟩

/-- **Erasing visits.**  Let paired points realise the Gauss diagram `A`.  The diagrams that result
from deleting the arrows in `S` are those of the paired points without the visits of these
arrows. -/
theorem exists_erasesVisits_iff {P : Type} [Finite P] [DecidableEq P] {τ : Equiv.Perm P}
    {D : PairedPoints P} {f : Fin A.m × Bool → P} (hD : D.Realises τ (successorForm A) f) :
    (∃ D' g, D.ErasesVisits D' ((S ×ˢ Finset.univ).image f) ∧ D'.Realises τ (successorForm B) g) ↔
      A.IsDeletion S B := by
  rw [← exists_erasesBy_iff]
  constructor
  · rintro ⟨D', g, h, hD'⟩
    refine (GaussDiagram.isErasure_iff S).1 (hD.isErasure_of_erases h (fun a => ?_) hD')
    rw [Finset.mem_image]
    exact ⟨fun ⟨v, hv, hv'⟩ => by simpa [hD.follows.injective hv'] using hv,
      fun ha => ⟨(a, true), by simpa using ha, rfl⟩⟩
  · rintro ⟨e, h⟩
    obtain ⟨D', hD'⟩ := hD.erase h
    exact ⟨D', _, hD'⟩

end Published3.Links.Erasure
