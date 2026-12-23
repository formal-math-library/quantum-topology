/-
The genus of a connected ribbon graph from the count of its boundary circles.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Diagram.Basic

/-!
# The genus of a connected ribbon graph

For a connected ribbon graph without isolated vertices the genus is given by Euler's formula from
the numbers of vertices and half-edges and the number of cycles of the face permutation, all of
which can be computed.

## Main results

* `Combinatorics.RibbonGraph.genus_eq_of_connected`: the formula.
-/

namespace Combinatorics.RibbonGraph

variable {V H : Type*} [Finite V] [Fintype H] [DecidableEq H] (G : RibbonGraph V H)

/-- Every edge has two ends. -/
theorem two_mul_natCard_edge : 2 * Nat.card G.Edge = Fintype.card H := by
  classical
  cases nonempty_fintype G.Edge
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := H),
    Finset.card_eq_sum_card_fiberwise (f := G.edgeOf) (t := Finset.univ)
      fun h _ => Finset.mem_univ _,
    Finset.sum_const_nat (m := 2), Finset.card_univ, mul_comm]
  intro e _
  obtain ⟨h, rfl⟩ : ∃ h, G.edgeOf h = e := Quotient.exists_rep e
  rw [Finset.card_eq_two]
  refine ⟨h, G.flip h, fun he => G.flip_ne h he.symm, ?_⟩
  ext h'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun he => ?_, ?_⟩
  · rcases (Quotient.exact he : h = h' ∨ h = G.flip h') with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, G.flip_flip])
  · rintro (rfl | rfl)
    · rfl
    · exact G.edgeOf_flip h

/-- A ribbon graph in which every vertex has a half-edge and is joined by an edge to the vertex
`v₀` has `2 - 2 g = V - E + F`, the faces being the cycles of `next * σ` for the exchange `σ` of
the ends of the edges. -/
theorem genus_eq_of_connected (hV : Function.Surjective G.vert) (σ : Equiv.Perm H)
    (hσ : ∀ h, G.flip h = σ h) (v₀ : V)
    (hc : ∀ v, v = v₀ ∨ ∃ h, G.vert h = v₀ ∧ G.vert (G.flip h) = v) :
    G.genus =
      (2 + Fintype.card H / 2 - (Nat.card V + Diagram.numCycles (G.next * σ))) / 2 := by
  classical
  have hb : G.numBoundary Set.univ = Diagram.numCycles (G.next * σ) := by
    have hr : (Set.range G.vert)ᶜ = (∅ : Set V) :=
      Set.compl_empty_iff.2 (Set.range_eq_univ.2 hV)
    have hf : G.flipOn Set.univ = σ := Equiv.ext fun h => by
      simp [flipOn, hσ]
    rw [numBoundary, hr, Set.ncard_empty, Nat.add_zero, hf]
    unfold Diagram.numCycles
    convert Nat.card_eq_fintype_card
  have h1 : Nat.card (Quotient (Relation.EqvGen.setoid
      fun u v : G.underlyingGraph.vertexSet =>
        ∃ e ∈ (Set.univ : Set G.Edge), G.underlyingGraph.IsLink e u v)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk _ ⟨v₀, Set.mem_univ _⟩⟩⟩
    intro p q
    induction p using Quotient.inductionOn with
    | _ u =>
      induction q using Quotient.inductionOn with
      | _ v =>
        have key : ∀ w : G.underlyingGraph.vertexSet,
            Relation.EqvGen (fun u v : G.underlyingGraph.vertexSet =>
              ∃ e ∈ (Set.univ : Set G.Edge), G.underlyingGraph.IsLink e u v)
              ⟨v₀, Set.mem_univ _⟩ w := by
          rintro ⟨w, hw⟩
          rcases hc w with rfl | ⟨h, hh, hh'⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ ⟨G.edgeOf h, Set.mem_univ _, h, rfl, hh, hh'⟩
        exact Quotient.sound
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (key u)) (key v))
  have hk : G.numComponentsOn Set.univ = 1 := by
    have hpos : 0 < Nat.card V := Nat.card_pos_iff.2 ⟨⟨v₀⟩, inferInstance⟩
    have hn : G.underlyingGraph.vertexSet.ncard = Nat.card V := Set.ncard_univ V
    rw [numComponentsOn, Graph.rank, h1, hn]
    omega
  have hE : Fintype.card H / 2 = Nat.card G.Edge := by
    rw [← two_mul_natCard_edge G, Nat.mul_div_cancel_left _ two_pos]
  rw [genus, hk, hb, hE, mul_one]

end Combinatorics.RibbonGraph
