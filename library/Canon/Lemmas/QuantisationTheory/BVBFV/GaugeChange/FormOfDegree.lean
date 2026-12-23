/-
A form of known degree.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial

/-!
# Forms of known degree
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ}

/-- A form of known degree, with its values. -/
theorem exists_homForm_eq {q : ℕ} (h : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (hq : h.1 = q) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ,
      h = ⟨q, A⟩ ∧ ∀ w, A w = wedgeValue [h] w := by
  obtain ⟨d, X⟩ := h
  subst hq
  exact ⟨X, rfl, fun w => (wedgeValue_singleton_apply X w).symm⟩

end QuantisationTheory.BVBFV
