/-
The errors that a code detects act on exactly `k` qubits.
-/
import Canon.Lemmas.Quantum.LocalOperator
import Canon.Quantum.ErrorCorrection

/-!
# Errors on exactly `k` qubits

## Main results

* `Quantum.detects_iff_forall_isLocal`: a code detects the errors on `k` qubits exactly when every
  `k`-local operator acts on it by a scalar, as long as there are `k` qubits.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator on at most `k` qubits acts on `k` qubits, if there are so many. Hence a code detects
the errors on `k` qubits exactly when `P O P = c P` for every `k`-local operator `O`. -/
theorem detects_iff_forall_isLocal (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Detects C k ↔ ∀ O, IsLocal k O →
      ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  refine ⟨fun h O hO => h O ⟨k, le_rfl, hO⟩, fun h O ⟨j, hj, S, hS, hO⟩ => h O ?_⟩
  obtain ⟨T, hST, hT⟩ := S.exists_superset_card_eq (hS.trans_le hj) hk
  exact ⟨T, hT, hO.mono hST⟩

end Quantum
