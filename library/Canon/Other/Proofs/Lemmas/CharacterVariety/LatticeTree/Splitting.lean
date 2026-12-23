import Canon.Other.Proofs.Lemmas.CharacterVariety.LatticeTree.Action
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Splittings from unbounded representations

A group with a representation in `SL₂` of a discretely valued field that has a trace outside the
valuation ring acts without a fixed point on the tree of lattice classes and so splits over the
stabiliser of an edge.
-/

open Pointwise MatrixGroups

namespace Canon.BassSerreTree

variable {F : Type*} [Field F] {O : ValuationSubring F}

/-- The action of `SL₂` on lattice classes respects adjacency. -/
theorem adj_smul (g : SL(2, F)) {v w : Vertex O} (h : (graph O).Adj v w) :
    (graph O).Adj (g • v) (g • w) := by
  have key : ∀ {v w : Vertex O}, (∃ L L' : PlaneLattice O, Vertex.of L = v ∧ Vertex.of L' = w ∧
      IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1) →
      ∃ L L' : PlaneLattice O, Vertex.of L = g • v ∧ Vertex.of L' = g • w ∧
        IsLocalRing.maximalIdeal O • L'.1 < L.1 ∧ L.1 < L'.1 := by
    rintro v w ⟨L, L', rfl, rfl, h1, h2⟩
    have hinj : Function.Injective (matrixMap (O := O) g) :=
      (Matrix.SpecialLinearGroup.toLin' g).injective
    refine ⟨⟨_, map_isLattice g L⟩, ⟨_, map_isLattice g L'⟩, (smul_of g L).symm,
      (smul_of g L').symm, ?_, Submodule.map_strictMono_of_injective hinj h2⟩
    rw [← Submodule.map_smul'']
    exact Submodule.map_strictMono_of_injective hinj h1
  rw [graph, SimpleGraph.fromRel_adj] at h ⊢
  exact ⟨fun he => h.1 ((MulAction.injective g) he), h.2.imp key key⟩

/-- A group with a representation in `SL₂` of a discretely valued field and an element whose trace
is not integral splits nontrivially over the stabiliser of an edge of the tree. -/
theorem hasNontrivialSplitting_of_trace_notMem {Γ : Type*} [Group Γ] [IsDiscreteValuationRing O]
    (ρ : Γ →* SL(2, F)) {γ : Γ} (hγ : (ρ γ : Matrix (Fin 2) (Fin 2) F).trace ∉ O) :
    ∃ v w : Vertex O, (graph O).Adj v w ∧ CharacterVariety.HasNontrivialSplittingOver Γ
      ((MulAction.stabilizer SL(2, F) v ⊓ MulAction.stabilizer SL(2, F) w).comap ρ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let act : MulAction Γ (Vertex O) := MulAction.compHom (Vertex O) ρ
  obtain ⟨v, w, hvw, h⟩ := TreeSplitting.hasNontrivialSplitting (G := Γ) (graph_isTree hπ)
    (fun g _ _ h => adj_smul (ρ g) h) (fun g x y h hxy _ => not_adj_smul hπ (ρ g) x
      ((show ρ g • x = y from hxy).symm ▸ h))
    (g := γ) fun x hx => hγ (trace_mem_of_fixes hπ hx)
  exact ⟨v, w, hvw, h⟩

end Canon.BassSerreTree
