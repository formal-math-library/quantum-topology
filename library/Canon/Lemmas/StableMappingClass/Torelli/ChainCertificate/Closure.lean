/-
The conjugates along the triples are invariant under the twists in genus three and four.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourChecks

/-!
# The certificate

The finite set of conjugates of the seed given by `chainWords` generates, along the triples of
handles, a subgroup that the twists of genus three and of genus four preserve.

## Main results

* `StableMappingClass.WordTable.conj_mem_triples_chainWords`
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- **The certificate of finite generation.** -/
theorem conj_mem_triples_chainWords (k : ℕ) (hk : k = 3 ∨ k = 4) (U : Fin 2 ↪o Fin k)
    (_hU : Handles.IsNeighbours U) (β : MulAut (FreeGroup (Fin 2 ⊕ Fin 2)))
    (hβ : β ∈ twistPairs.map TablePair.aut) (y : MulAut (FreeGroup (Fin k ⊕ Fin k)))
    (hy : y ∈ Handles.triples k (conjugateSet chainWords)) :
    Handles.ext U β * y * (Handles.ext U β)⁻¹ ∈ Handles.triples k (conjugateSet chainWords) ∧
      (Handles.ext U β)⁻¹ * y * Handles.ext U β ∈
        Handles.triples k (conjugateSet chainWords) := by
  rcases hk with rfl | rfl
  · exact conj_mem_triples_of_le wordTorelli_le_triples_three hβ hy
  · exact conj_mem_triples_of_le wordTorelli_le_triples_four hβ hy

end StableMappingClass.WordTable
