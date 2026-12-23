/-
The rows of the matching equations in the proofs are the official ones.
-/
import Canon.Lemmas.NormalSurface.VertexBound
import Canon.Published3.NormalSurface.MatchingRow

/-!
# The rows of the matching equations

The coefficients of the arc counts and of the matching equations are the same in the proof of the
bound on the minimal vertex solutions and in the official version.
-/

namespace Published3.Links.MatchingRow

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- **The coefficients of the arc count** in the proofs are the official ones. -/
theorem arcRow_eq (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n))
    (u : Fin n) : NormalSurface.arcRow K s F u = Published3.arcRow K s F u := by
  funext ⟨t, k⟩
  simp only [NormalSurface.arcRow, Published3.arcRow, NormalSurface.arcCount]
  by_cases h : t = s
  · subst h
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
    simp
  · refine (if_neg fun h' => h h'.1).trans (Finset.sum_eq_zero fun l _ => ?_).symm
    simp [Ne.symm h]

/-- **The coefficient vectors of the matching equations** in the proofs are the official ones. -/
theorem matchingRows_eq : NormalSurface.matchingRows K = Published3.matchingRows K := by
  simp only [NormalSurface.matchingRows, Published3.matchingRows, arcRow_eq]

end Published3.Links.MatchingRow
