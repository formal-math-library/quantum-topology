/-
Disjoint non-empty pieces refining finitely many constructible sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Mathlib.Order.Disjointed

/-!
# Disjoint pieces

Finitely many constructible sets have the union of finitely many disjoint non-empty constructible
pieces, each inside one of them.

## Main results

* `SkeinStructure.Constructible.exists_disjoint_nonempty_pieces`
-/

open Set

namespace SkeinStructure.Constructible

variable {σ : Type}

/-- **Disjoint pieces.**  The union of finitely many constructible sets is that of finitely many
disjoint non-empty constructible sets, each contained in one of them. -/
theorem exists_disjoint_nonempty_pieces {α : Type*} [Fintype α] {W : α → Set (σ → ℝ)}
    (hW : ∀ a, IsConstructible (W a)) :
    ∃ (N : ℕ) (D : Fin N → Set (σ → ℝ)) (p : Fin N → α),
      (∀ k, IsConstructible (D k)) ∧ (Pairwise fun k m => Disjoint (D k) (D m)) ∧
      (∀ k, (D k).Nonempty) ∧ (∀ k, D k ⊆ W (p k)) ∧ ⋃ a, W a = ⋃ k, D k := by
  classical
  let e := (Fintype.equivFin α).symm
  let S := disjointed fun i => W (e i)
  have hS : ∀ i, IsConstructible (S i) := fun i =>
    disjointedRec (p := IsConstructible) (fun _ _ h => h.diff (hW _)) (hW _)
  let d := (Fintype.equivFin {i // (S i).Nonempty}).symm
  refine ⟨_, fun k => S (d k).1, fun k => e (d k).1, fun k => hS _,
    fun k m hkm => disjoint_disjointed _ (Subtype.val_injective.ne (d.injective.ne hkm)),
    fun k => (d k).2, fun k => disjointed_subset _ _, ?_⟩
  rw [← e.surjective.iUnion_comp, ← iUnion_disjointed]
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun k => subset_iUnion S (d k).1)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨d.symm ⟨i, x, hi⟩, by rwa [Equiv.apply_symm_apply]⟩

end SkeinStructure.Constructible
