import Mathlib.Topology.Irreducible

/-!
# Maximal irreducible subsets along lines of self-maps

A family of self-maps of a space indexed by an infinite set of parameters is a line when a closed
set contains the images of a given point for all parameters or for finitely many.  A line through
the identity that keeps a subset `Y` for almost all parameters maps a maximal irreducible subset of
`Y` into itself, as far as it stays in `Y`, and into its closure in any case.

## Main results

* `IsIrreducible.mem_of_line`: a line keeps a maximal irreducible subset.
* `IsIrreducible.mem_closure_of_line`: it stays in the closure.
-/

namespace IsIrreducible

variable {T κ : Type*} [TopologicalSpace T] [Infinite κ] {Y Z : Set T} {γ : κ → T → T} {o : κ}

/-- **A line of maps through the identity keeps a maximal irreducible subset** of a set that it
keeps for almost all parameters. -/
theorem mem_of_line (hZ : Maximal (fun W => W ⊆ Y ∧ IsIrreducible W) Z)
    (hγ : ∀ c, Continuous (γ c))
    (hline : ∀ z C, IsClosed C → {c | γ c z ∈ C}.Finite ∨ ∀ c, γ c z ∈ C)
    (ho : ∀ z, γ o z = z) (hY : ∀ z ∈ Z, {c | γ c z ∉ Y}.Finite) {c : κ} {z : T} (hz : z ∈ Z)
    (hc : γ c z ∈ Y) : γ c z ∈ Z := by
  let W : Set T := {w | w ∈ Y ∧ ∃ c, ∃ z ∈ Z, γ c z = w}
  have hZW : Z ⊆ W := fun z hz => ⟨hZ.prop.1 hz, o, z, hz, ho z⟩
  have hfin : ∀ z U, IsOpen U → (∃ c, γ c z ∈ U) → {c | γ c z ∉ U}.Finite := by
    rintro z U hU ⟨c, hc⟩
    exact (hline z Uᶜ hU.isClosed_compl).resolve_right fun h => h c hc
  have hW : IsIrreducible W := by
    refine ⟨hZ.prop.2.nonempty.mono hZW, fun U V hU hV => ?_⟩
    rintro ⟨_, ⟨-, c₁, z₁, hz₁, rfl⟩, h₁⟩ ⟨_, ⟨-, c₂, z₂, hz₂, rfl⟩, h₂⟩
    obtain ⟨z, hz, hzU, hzV⟩ := hZ.prop.2.2 _ _ (hU.preimage (hγ c₁)) (hV.preimage (hγ c₂))
      ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
    obtain ⟨c, hc⟩ := (((hfin z U hU ⟨c₁, hzU⟩).union (hfin z V hV ⟨c₂, hzV⟩)).union
      (hY z hz)).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact ⟨γ c z, ⟨hc.2, c, z, hz, rfl⟩, hc.1.1, hc.1.2⟩
  exact hZ.le_of_ge ⟨fun w hw => hw.1, hW⟩ hZW ⟨hc, c, z, hz, rfl⟩

/-- **The images of a maximal irreducible subset under such a line lie in its closure.** -/
theorem mem_closure_of_line (hZ : Maximal (fun W => W ⊆ Y ∧ IsIrreducible W) Z)
    (hγ : ∀ c, Continuous (γ c))
    (hline : ∀ z C, IsClosed C → {c | γ c z ∈ C}.Finite ∨ ∀ c, γ c z ∈ C)
    (ho : ∀ z, γ o z = z) (hY : ∀ z ∈ Z, {c | γ c z ∉ Y}.Finite) (c : κ) {z : T} (hz : z ∈ Z) :
    γ c z ∈ closure Z := by
  refine (hline z _ isClosed_closure).resolve_left (fun h => ?_) c
  obtain ⟨c, hc⟩ := (h.union (hY z hz)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hc.1 (subset_closure (mem_of_line hZ hγ hline ho hY hz hc.2))

end IsIrreducible
