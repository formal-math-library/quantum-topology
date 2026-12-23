/-
Heegaard diagrams and their codes when the circles are listed in another order.
-/
import Canon.Manifold3.HeegaardCode

/-!
# The order of the circles of a Heegaard diagram

The circles of a Heegaard diagram may be listed in any order. A code of the diagram is then listed
in the same order.

## Main results

* `Manifold3.IsHeegaardDiagram.perm`, `Manifold3.IsHeegaardCode.perm`: the diagram and its code with
  the circles in another order.
-/

open scoped Manifold ContDiff Real
open Set Topology

namespace Manifold3

/-- A Heegaard diagram stays a Heegaard diagram when its circles are listed in another order. -/
theorem IsHeegaardDiagram.perm {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsHeegaardDiagram g H₁ H₂ α β) (p q : Equiv.Perm (Fin g)) :
    IsHeegaardDiagram g H₁ H₂ (fun i => α (p i)) fun j => β (q j) where
  isHeegaardSplitting := h.isHeegaardSplitting
  lower_isEmbedding i := h.lower_isEmbedding (p i)
  upper_isEmbedding j := h.upper_isEmbedding (q j)
  lower_subset i := h.lower_subset (p i)
  upper_subset j := h.upper_subset (q j)
  lower_disjoint _ _ hij := h.lower_disjoint (p.injective.ne hij)
  upper_disjoint _ _ hij := h.upper_disjoint (q.injective.ne hij)
  lower_bounds i := h.lower_bounds (p i)
  upper_bounds j := h.upper_bounds (q j)
  lower_connected := by
    rw [p.surjective.iUnion_comp fun i => range (α i)]
    exact h.lower_connected
  upper_connected := by
    rw [q.surjective.iUnion_comp fun j => range (β j)]
    exact h.upper_connected

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A code of a Heegaard diagram, listed in the new order, is a code of the diagram with its circles
in this order. -/
theorem IsHeegaardCode.perm {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (p q : Equiv.Perm (Fin g)) :
    IsHeegaardCode o H₁ H₂ (fun i => α (p i)) (fun j => β (q j)) (fun i => lower (p i))
      (fun j => upper (q j)) ε := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hall, hlow, hupp⟩ := h
  refine ⟨hd.perm p q, fun x => p.symm (i x), fun x => q.symm (j x), s, t, hst, ?_, ?_, ?_,
    fun i₀ => ⟨(hlow _).1, fun x => ?_⟩, fun j₀ => ⟨(hupp _).1, fun x => ?_⟩⟩
  · simpa using hcr
  · simpa using hinj
  · intro i₀ j₀ u v huv
    simpa using hall _ _ u v huv
  · rw [(hlow _).2, Equiv.symm_apply_eq]
  · rw [(hupp _).2, Equiv.symm_apply_eq]

end Manifold3
