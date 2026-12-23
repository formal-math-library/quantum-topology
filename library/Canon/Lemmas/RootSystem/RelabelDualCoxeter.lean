/-
The dual Coxeter number does not depend on the names of the simple roots.
-/
import Canon.Lemmas.RootSystem.Relabel
import Canon.RootSystem.Highest

/-!
# The dual Coxeter number of a renamed Cartan datum

## Main results

* `QuantumGroup.CartanDatum.IsRelabelled.dualCoxeterNumber_eq`
-/

namespace QuantumGroup

namespace CartanDatum

variable {I J : Type*} [Fintype I] [Fintype J] {C : CartanDatum I} {C' : CartanDatum J}
  {e : J ≃ I}

/-- The highest roots correspond. -/
theorem IsRelabelled.highestRoot_eq (h : IsRelabelled C C' e) :
    C'.highestRoot = C.highestRoot ∘ e := by
  classical
  have hle : ∀ β γ : I → ℤ, β ∘ e ≤ γ ∘ e ↔ β ≤ γ := fun β γ =>
    ⟨fun hh i => by simpa using hh (e.symm i), fun hh j => hh _⟩
  unfold highestRoot greatestRoot
  by_cases hex : ∃ θ ∈ C.roots, ∀ β ∈ C.roots, β ≤ θ
  · obtain ⟨hmem, hmax⟩ := hex.choose_spec
    have hmemC : hex.choose ∘ e ∈ C'.roots := h.comp_mem_roots hmem
    have hex' : ∃ θ ∈ C'.roots, ∀ β ∈ C'.roots, β ≤ θ := by
      refine ⟨_, hmemC, ?_⟩
      rw [h.roots_eq]
      rintro _ ⟨β, hβ, rfl⟩
      exact (hle _ _).2 (hmax β hβ)
    obtain ⟨hmem', hmax'⟩ := hex'.choose_spec
    rw [dif_pos hex, dif_pos hex']
    refine le_antisymm ?_ (hmax' _ hmemC)
    obtain ⟨β, hβ, hβe⟩ := h.roots_eq.subset hmem'
    rw [← hβe]
    exact (hle _ _).2 (hmax β hβ)
  · rw [dif_neg hex, dif_neg]
    · rfl
    · rw [h.roots_eq]
      rintro ⟨_, ⟨θ, hθ, rfl⟩, hmax⟩
      exact hex ⟨θ, hθ, fun β hβ => (hle _ _).1 (hmax _ ⟨β, hβ, rfl⟩)⟩

/-- The dual Coxeter numbers agree. -/
theorem IsRelabelled.dualCoxeterNumber_eq (h : IsRelabelled C C' e) :
    C'.dualCoxeterNumber = C.dualCoxeterNumber := by
  classical
  simp only [dualCoxeterNumber, corootPairing, h.highestRoot_eq, h.rootNorm_comp]
  congr 4
  simp only [form, rho, Function.comp_apply, h.d_eq]
  exact Equiv.sum_comp e fun i => C.highestRoot i * (C.d i * 1)

end CartanDatum

end QuantumGroup
