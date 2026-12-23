import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype

/-!
# Maps from labels with fibres of given cardinalities

Two maps from a finite set whose fibres have the same cardinalities differ by a permutation, and
every family of cardinalities is that of the fibres of a map.

Original citation: Bourbaki, Theory of Sets.
See more: Wikipedia, Multinomial theorem, Interpretations.

## Main results

* `MainEquivalence.exists_perm_comp_eq`, `MainEquivalence.exists_card_fibre_eq`
-/

namespace MainEquivalence

variable {K : Type*} [DecidableEq K]

/-- Maps whose fibres have the same cardinalities differ by a permutation. -/
theorem exists_perm_comp_eq {ι : Type*} [Fintype ι] {f g : ι → K}
    (h : ∀ j, Finset.card {x | f x = j} = Finset.card {x | g x = j}) :
    ∃ σ : Equiv.Perm ι, f ∘ σ = g := by
  have e (j : K) : {x // g x = j} ≃ {x // f x = j} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨(Equiv.sigmaFiberEquiv g).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaFiberEquiv f)), funext fun x => (e (g x) ⟨x, rfl⟩).2⟩

/-- A map whose fibres have given cardinalities. -/
theorem exists_card_fibre_eq [Fintype K] (l : K → ℕ) :
    ∃ f : ULift (Fin (∑ j, l j)) → K, ∀ j, Finset.card {x | f x = j} = l j := by
  let e : ULift (Fin (∑ j, l j)) ≃ Σ j, Fin (l j) :=
    Equiv.ulift.trans (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  rw [← Fintype.card_subtype, ← Fintype.card_fin (l j)]
  exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype j))

end MainEquivalence
