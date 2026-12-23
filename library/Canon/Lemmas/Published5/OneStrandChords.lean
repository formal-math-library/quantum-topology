import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.QTangle.HeightOrder
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# Two chords on one strand as a Jacobi diagram

* `Published5.chordsToJacobi_two_chords`: a chord diagram with two chords on one strand, read as a
  Jacobi diagram without trivalent vertices on the line.
-/

namespace Published5

open StrandChord Jacobi FiniteTypeFoundations

/-- A chord diagram with two chords on one strand, whose four end points are joined by the
permutation `σ`, is the Jacobi diagram of two chords whose four legs are joined by `σ`. -/
theorem chordsToJacobi_two_chords (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 4))
    (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) {T : Finset (Sym2 (Unit × ℕ))}
    (hT : Raw.IsValid T) (hmem : ∀ i : Fin 4, s(((), (i : ℕ)), ((), (σ i : ℕ))) ∈ T)
    (hcov : ∀ z ∈ Raw.points T, ∃ i : Fin 4, ((), (i : ℕ)) = z) :
    chordsToJacobi R (fun _ => false) (ChordAlgebra.of R Unit (Diagram.ofRaw T)) =
      TangleSpace.of R _ (SmallDiagram.chords σ h h') := by
  let key : Fin 4 → Unit × ℕ := fun i => ((), i)
  have hkey : Function.Injective key := by decide
  have hiso := chordTangle_ofRaw_iso h h' hkey hT hmem hcov fun _ => SiteKind.interval
  refine (chordsToJacobi_of R _ _).trans (TangleSpace.of_iso (TangleDiagram.Iso.trans ?_ hiso))
  refine TangleDiagram.Iso.of_pair (D := SmallDiagram.chords σ h h') (E := placedTangle key σ _ _)
    (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl (Fin 4)) ?_ fun s => SiteKind.SameLegs.of_eq _
      ((eq_of_increasing (pairwise_sortByHeight hkey s)
        (l₂ := [0, 1, 2, 3]) ?_ fun a => ?_).trans (List.map_id _).symm)
  · rintro (⟨v, _⟩ | a)
    · exact v.elim
    · rfl
  · simp [key]
  · rw [mem_sortByHeight]
    revert a s
    decide

end Published5
