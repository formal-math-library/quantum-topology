/-
A tree of two loops and two marked points without a trunk.
-/
import Canon.Lemmas.Skein.TwoPointGraph
import Canon.Lemmas.Skein.TwicePuncturedPlane
import Canon.WRT.LollipopTree

/-!
# A tree without a trunk

In the plane without two points take two loops, the path of three edges between them and a stub
to a univalent vertex at each inner vertex of the path.  All vertices are trivalent or univalent,
the loops are the edges with equal ends, the other edges make a tree and the surface retracts
onto the graph, but each point is beside a different loop and no edge parts both points from both
loops: so this is no lollipop tree, for want of a trunk alone.

## Main results

* `WRT.TwoPointTree.not_isTrunk`: no edge is a trunk.
* `WRT.TwoPointTree.not_isLollipopTree`: the graph is no lollipop tree.
* `WRT.TwoPointTree.all_but_trunk`: it has all other properties of one.
-/

open Skein Skein.StripGraph

noncomputable section

namespace WRT.TwoPointTree

/-- The two loops of the graph. -/
abbrev loop : Fin 2 → Fin 7 := ![0, 1]

/-- The graph has everything of a lollipop tree of genus two but the trunk: the surface, the
retraction, the loops, the valences and univalent vertices. -/
theorem all_but_trunk :
    Nonempty (TwicePuncturedPlane.region ≃ₜ interior (Manifold3.discWithHoles 2)) ∧
      Topology.IsDeformationRetract TwoPointGraph.graph.support ∧ Function.Injective loop ∧
      (∀ e, TwoPointGraph.graph.ends e false = TwoPointGraph.graph.ends e true ↔
        e ∈ Set.range loop) ∧
      (∀ v, (TwoPointGraph.graph.halfEdges v).card = 3 ∨
        (TwoPointGraph.graph.halfEdges v).card = 1) ∧
      (TwoPointGraph.graph.halfEdges 4).card = 1 ∧
      (TwoPointGraph.graph.halfEdges 5).card = 1 := by
  refine ⟨TwicePuncturedPlane.nonempty_homeomorph_region,
    TwoPointGraph.isDeformationRetract_support, by decide, ?_, ?_, ?_, ?_⟩
  · simp only [TwoPointGraph.graph, TwoPointGraph.ends, Set.mem_range]; decide
  all_goals simp only [halfEdges, TwoPointGraph.graph]; decide

/-- No edge of the graph parts both univalent vertices from both loops. -/
theorem not_isTrunk (e : Fin 7) : ¬ IsTrunk TwoPointGraph.graph loop e := by
  rintro ⟨U, hU, hl, hu⟩
  have h4 : (4 : Fin 6) ∉ U := hu 4 all_but_trunk.2.2.2.2.2.1
  have h5 : (5 : Fin 6) ∉ U := hu 5 all_but_trunk.2.2.2.2.2.2
  have h0 : (0 : Fin 6) ∈ U := hl 0
  have h1 : (1 : Fin 6) ∈ U := hl 1
  have hsame : ∀ e', e' ≠ e → (TwoPointGraph.ends e' false ∈ U ↔ TwoPointGraph.ends e' true ∈ U) :=
    fun e' he => (hU e').2 he
  have hleft : e = 2 ∨ e = 5 := by
    by_contra! h
    exact h4 ((hsame 5 h.2.symm).1 ((hsame 2 h.1.symm).1 h0))
  have hright : e = 4 ∨ e = 6 := by
    by_contra! h
    exact h5 ((hsame 6 h.2.symm).1 ((hsame 4 h.1.symm).2 h1))
  rcases hleft with rfl | rfl <;> simp at hright

/-- The graph is no lollipop tree. -/
theorem not_isLollipopTree : ¬ IsLollipopTree TwoPointGraph.graph loop := by
  rintro ⟨-, -, -, -, -, htrunk⟩
  obtain ⟨e, he⟩ := htrunk ⟨4, all_but_trunk.2.2.2.2.2.1⟩
  exact not_isTrunk e he

end WRT.TwoPointTree

end
