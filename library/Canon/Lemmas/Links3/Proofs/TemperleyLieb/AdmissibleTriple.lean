import Canon.DAHA.GenusTwo.Macdonald
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalCombs

/-!
# The colours at a vertex

`Canon.IsVertex a b c` says that three natural numbers are the colours at a vertex of a trivalent
graph, and `GenusTwoDAHA.IsAdmissible j` that a triple of integers is admissible.  The admissible
triples are exactly the triples of natural numbers that are the colours at a vertex.

## Main results

* `AdmissibleTriple.isVertex_iff`: three natural numbers are the colours at a vertex exactly when
  they form an admissible triple.
* `AdmissibleTriple.isAdmissible_iff`: every admissible triple arises in this way.
-/

namespace Published3.Links.AdmissibleTriple

/-- Three natural numbers are the colours at a vertex exactly when they form an admissible
triple. -/
theorem isVertex_iff (a b c : ℕ) :
    Canon.IsVertex a b c ↔ GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c] := by
  simp [Canon.IsVertex, GenusTwoDAHA.IsAdmissible, Fin.forall_fin_succ, Int.even_iff]
  omega

/-- A triple of integers is admissible exactly when its entries are natural numbers that are the
colours at a vertex. -/
theorem isAdmissible_iff (j : Fin 3 → ℤ) :
    GenusTwoDAHA.IsAdmissible j ↔ ∃ a b c : ℕ, j = ![(a : ℤ), b, c] ∧ Canon.IsVertex a b c := by
  refine ⟨fun h => ?_, fun ⟨a, b, c, hj, h⟩ => hj ▸ (isVertex_iff a b c).1 h⟩
  lift j to Fin 3 → ℕ using h.1
  have hj : (fun k => (j k : ℤ)) = ![(j 0 : ℤ), j 1, j 2] := by
    ext k
    fin_cases k <;> rfl
  exact ⟨j 0, j 1, j 2, hj, (isVertex_iff _ _ _).2 (hj ▸ h)⟩

end Published3.Links.AdmissibleTriple
