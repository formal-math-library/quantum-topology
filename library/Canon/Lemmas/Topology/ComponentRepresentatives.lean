/-
One chosen point in every connected component that meets a given set.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Representatives of connected components

Let `S` be a subset of a topological space.  By choice there is a subset `B` of `S` with exactly
one point in every connected component of the space that meets `S`.  Points fixed in advance, at
most one in each component, can be kept in `B`.

## Main statements

* `exists_subset_existsUnique_mem_connectedComponent`: the set `B`, containing a given set `B₀`
  of points of `S` in pairwise different components.
-/

open Set

variable {X : Type*} [TopologicalSpace X]

/-- Let `S` be a subset of a topological space and `B₀` a subset of `S` with at most one point
in every connected component.  Then there is a set `B` with `B₀ ⊆ B ⊆ S` such that for every
point `x` of `S` exactly one point of `B` lies in the connected component of `x`. -/
theorem exists_subset_existsUnique_mem_connectedComponent (S B₀ : Set X) (h₀ : B₀ ⊆ S)
    (huniq : ∀ P ∈ B₀, ∀ Q ∈ B₀, Q ∈ connectedComponent P → P = Q) :
    ∃ B : Set X, B₀ ⊆ B ∧ B ⊆ S ∧ ∀ x ∈ S, ∃! P, P ∈ B ∧ P ∈ connectedComponent x := by
  classical
  let rep : Set X → X → X := fun C x =>
    if h : ∃ P, P ∈ B₀ ∧ P ∈ C then h.choose else if h' : ∃ P, P ∈ S ∧ P ∈ C then h'.choose else x
  have hrep_mem : ∀ C x, (∃ P, P ∈ S ∧ P ∈ C) → rep C x ∈ S ∧ rep C x ∈ C := by
    intro C x hC
    by_cases h : ∃ P, P ∈ B₀ ∧ P ∈ C
    · simp only [rep, dif_pos h]
      exact ⟨h₀ h.choose_spec.1, h.choose_spec.2⟩
    · simp only [rep, dif_neg h, dif_pos hC]
      exact hC.choose_spec
  have hrep_eq : ∀ C x x', (∃ P, P ∈ S ∧ P ∈ C) → rep C x = rep C x' := by
    intro C x x' hC
    by_cases h : ∃ P, P ∈ B₀ ∧ P ∈ C
    · simp only [rep, dif_pos h]
    · simp only [rep, dif_neg h, dif_pos hC]
  refine ⟨{P | ∃ x ∈ S, P = rep (connectedComponent x) x}, ?_, ?_, ?_⟩
  · intro P hP
    refine ⟨P, h₀ hP, ?_⟩
    have h : ∃ Q, Q ∈ B₀ ∧ Q ∈ connectedComponent P := ⟨P, hP, mem_connectedComponent⟩
    simp only [rep, dif_pos h]
    exact huniq P hP _ h.choose_spec.1 h.choose_spec.2
  · rintro P ⟨x, hx, rfl⟩
    exact (hrep_mem _ x ⟨x, hx, mem_connectedComponent⟩).1
  · intro x hx
    have hC : ∃ P, P ∈ S ∧ P ∈ connectedComponent x := ⟨x, hx, mem_connectedComponent⟩
    refine ⟨rep (connectedComponent x) x, ⟨⟨x, hx, rfl⟩, (hrep_mem _ x hC).2⟩, ?_⟩
    rintro Q ⟨⟨x', hx', rfl⟩, hQ⟩
    have hC' : ∃ P, P ∈ S ∧ P ∈ connectedComponent x' := ⟨x', hx', mem_connectedComponent⟩
    have h1 : connectedComponent x' = connectedComponent x :=
      (connectedComponent_eq (hrep_mem _ x' hC').2).trans (connectedComponent_eq hQ).symm
    rw [h1]
    exact hrep_eq _ x' x hC
