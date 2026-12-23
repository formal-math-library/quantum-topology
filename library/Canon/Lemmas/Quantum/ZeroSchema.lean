import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.SiteOperator

/-!
# The Hamiltonian schema without terms

The schema all of whose terms are zero gives every complex the zero Hamiltonian: every state
is a ground state.
-/

namespace Quantum

/-- The schema all of whose terms are zero, for qudits of dimension `d` on the simplices with
size in `c`. -/
noncomputable def zeroSchema (d : ℕ) (c : Set ℕ) : HamiltonianSchema d c where
  localTerm _ _ := 0
  isHermitian_localTerm _ _ := Matrix.isHermitian_zero
  localTerm_eq_zero _ _ _ := rfl
  localTerm_eq_zero_of_not_isSurfaceComplex _ _ _ := rfl
  localTerm_eq_of_isStarIso _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  exists_isSiteLocal := ⟨1, one_pos, fun _ _ => isSiteLocal_sumLocalTerms _ fun _ _ => rfl⟩

/-- The Hamiltonian of the zero schema is zero. -/
theorem zeroSchema_hamiltonian (d : ℕ) (c : Set ℕ) {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) : (zeroSchema d c).hamiltonian K = 0 := by
  rw [HamiltonianSchema.hamiltonian, sumLocalTerms]
  exact Finset.sum_eq_zero fun s _ => localOpOn_zero _

/-- A sum of terms of the zero schema is zero. -/
theorem sum_localOpOn_zeroSchema (d : ℕ) (c : Set ℕ) {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (F : Finset (Finset (Fin n))) :
    ∑ s ∈ F, localOpOn (L := fun _ : sites c K => Fin d) (starSites c K s)
      ((zeroSchema d c).localTerm K s) = 0 :=
  Finset.sum_eq_zero fun _ _ => localOpOn_zero _

end Quantum
