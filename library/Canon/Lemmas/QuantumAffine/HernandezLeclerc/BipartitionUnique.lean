import Canon.QuantumGroup.HernandezLeclerc.Category
import Canon.RootSystem.Basic

/-!
# The bipartition is unique up to swapping

For an indecomposable Cartan datum the two parts of a bipartition of the diagram are unique up to
their order, so `ξ` is unique up to `ξ ↦ 1 - ξ`.

## Main statements

* `QuantumGroup.QuantumAffine.bipartition_eq_or_eq_compl`, `bipartiteHeight_eq_or_eq_one_sub`.
-/

namespace QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- Two bipartitions of a connected diagram are equal or opposite. -/
theorem bipartition_eq_or_eq_compl (hind : C.IsIndecomposable) {I₀ J₀ : Finset I}
    (hI : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hJ : ∀ i j, C.cartan i j < 0 → (i ∈ J₀ ↔ j ∉ J₀)) : J₀ = I₀ ∨ J₀ = I₀ᶜ := by
  -- the nodes at which the two bipartitions agree form a union of components
  by_cases h : ∃ i, (i ∈ J₀ ↔ i ∈ I₀)
  · obtain ⟨i, hi⟩ := h
    have hall := hind.2 (Finset.univ.filter fun a => a ∈ J₀ ↔ a ∈ I₀)
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ fun a ha b hb => by
        by_contra hab
        have hne : a ≠ b := fun e => hb (e ▸ ha)
        have hlt : C.cartan a b < 0 := lt_of_le_of_ne (C.cartan_nonpos a b hne) hab
        refine hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        have h1 := hI a b hlt
        have h2 := hJ a b hlt
        have h3 := (Finset.mem_filter.1 ha).2
        tauto
    refine Or.inl (Finset.ext fun a => ?_)
    have ha := Finset.mem_univ a
    rw [← hall] at ha
    exact (Finset.mem_filter.1 ha).2
  · push Not at h
    refine Or.inr (Finset.ext fun a => ?_)
    have := h a
    rw [Finset.mem_compl]
    tauto

/-- **`ξ` is unique up to `ξ ↦ 1 - ξ`.** -/
theorem bipartiteHeight_eq_or_eq_one_sub (hind : C.IsIndecomposable) {I₀ J₀ : Finset I}
    (hI : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀))
    (hJ : ∀ i j, C.cartan i j < 0 → (i ∈ J₀ ↔ j ∉ J₀)) :
    bipartiteHeight J₀ = bipartiteHeight I₀ ∨
      bipartiteHeight J₀ = fun i => 1 - bipartiteHeight I₀ i := by
  rcases bipartition_eq_or_eq_compl hind hI hJ with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (funext fun i => ?_)
    by_cases hi : i ∈ I₀ <;> simp [bipartiteHeight, hi]

end QuantumGroup.QuantumAffine
