import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtension
import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The completion embeds in its extension by the Cartan factor

The extension maps to every algebra over the completion in which the conjugation by the Cartan
factor is inner, and `exists_cartanFactor_extension` gives one that contains the completion.

## Main result

* `ofCompletion_injective`: the completion embeds in `CartanExtension`.
-/

namespace QuantumGroup.ClusterRealisation

/-- The completion of `D_n ⊗ D_n` embeds in its extension by the Cartan factor. -/
theorem ofCompletion_injective {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    Function.Injective (ofCompletion v : Completion k v n →ₐ[k] CartanExtension k v n) := by
  obtain ⟨A, _, _, f, _, hf, hu⟩ := exists_cartanFactor_extension v n
  obtain ⟨φ, rfl, -⟩ := exists_algHom_cartanExtension v f hu
  exact .of_comp hf

end QuantumGroup.ClusterRealisation
