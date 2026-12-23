/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Sigma

/-!
# Listing the variables of a multiplicity vector

The variables `(k, a)`, `a < β k`, in blocks of increasing `a`, the blocks of a set `T` of nodes
first.

## Main definitions

* `QuantumAffine.variableList`: the list.

## Main statements

* `QuantumAffine.nodup_variableList`, `QuantumAffine.mem_variableList`.
* `QuantumAffine.pairwise_variableList`: a node outside `T` is not followed by one in `T`.
-/

namespace QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (β : I → ℕ) (T : Finset I)

/-- The variables `(k, a)`, `a < β k`, in blocks, those of the nodes in `T` first. -/
noncomputable def variableList : List (Σ k, Fin (β k)) :=
  (T.toList ++ Tᶜ.toList).sigma fun k => List.finRange (β k)

/-- No variable occurs twice. -/
theorem nodup_variableList : (variableList β T).Nodup :=
  (List.nodup_append.mpr ⟨T.nodup_toList, Tᶜ.nodup_toList, fun a ha b hb he => by
    rw [Finset.mem_toList] at ha hb
    exact Finset.mem_compl.mp hb (he ▸ ha)⟩).sigma fun k => List.nodup_finRange (β k)

/-- Every variable occurs. -/
theorem mem_variableList (b : Σ k, Fin (β k)) : b ∈ variableList β T := by
  refine List.mem_sigma.mpr ⟨?_, List.mem_finRange b.2⟩
  rcases em (b.1 ∈ T) with h | h <;> simp [h]

/-- A variable of a node in `T` comes before those of the other nodes. -/
theorem pairwise_variableList :
    ((variableList β T).map Sigma.fst).Pairwise fun b a => a ∈ T → b ∈ T := by
  have hsub : ∀ l : List I, ∀ x ∈ ((l.sigma fun k => List.finRange (β k)).map Sigma.fst), x ∈ l := by
    intro l x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (List.mem_sigma.mp hp).1
  rw [variableList, List.sigma, List.flatMap_append, List.map_append, List.pairwise_append]
  refine ⟨?_, ?_, fun b hb a ha _ => ?_⟩
  · exact List.pairwise_of_forall_mem_list fun b hb a _ _ => Finset.mem_toList.mp (hsub _ b hb)
  · exact List.pairwise_of_forall_mem_list fun b _ a ha haT =>
      absurd haT (Finset.mem_compl.mp (Finset.mem_toList.mp (hsub _ a ha)))
  · exact Finset.mem_toList.mp (hsub _ b hb)

end QuantumAffine
