/-
The least symmetrizer of a Cartan datum: a criterion for its value.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The least symmetrizer

The least `⨅ k, d k` of the symmetrizers of a Cartan datum is the scale by which the form
`(α_i, α_j) = d i * a i j` is divided to give the short roots the square length `2`.  It is one of
the symmetrizers and it is positive (`CartanDatum.exists_d_eq_iInf`, `CartanDatum.iInf_d_pos`);
here a symmetrizer that is at most all the others is shown to be the least one.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A symmetrizer that is at most all the others is the least symmetrizer. -/
theorem iInf_d_eq {i : I} (h : ∀ k, C.d i ≤ C.d k) : ⨅ k, C.d k = C.d i :=
  haveI : Nonempty I := ⟨i⟩
  le_antisymm (C.iInf_d_le i) (le_ciInf h)

end CartanDatum

end QuantumGroup
