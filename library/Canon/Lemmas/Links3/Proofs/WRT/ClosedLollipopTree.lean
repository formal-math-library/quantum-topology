import Canon.Lemmas.Checks.Proofs.BandedGraphBetti
import Canon.Lemmas.Links3.WRT.TrivalentGraph
import Canon.Lemmas.WRT.LollipopShape
import Canon.Published3.WRT.ClosedLollipopTree

/-!
# Lollipop trees without univalent vertices

The proofs list the incidences of a closed lollipop tree, without its first Betti number. The
official notion is a connected graph with this Betti number, and in a surface a lollipop tree
without univalent vertices. A disc with holes that retracts onto a graph gives it the Betti number,
so they are the same trees.

## Main results

* `Published3.Links.isClosedLollipopShape_iff`: the incidences agree.
* `Published3.Links.isClosedLollipopTree_iff`: the trees agree.
-/

open WRT

namespace Published3.Links

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- A closed lollipop shape has no univalent vertices. -/
theorem IsClosedLollipopShape.card_halfEdges_ne_one (h : IsClosedLollipopShape G loop)
    (v : Fin nV) : (G.halfEdges v).card ≠ 1 := by
  rcases h.2.2 with ⟨rfl, rfl, rfl⟩ | ⟨-, h3⟩
  · have hu : G.halfEdges v = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    simp [hu]
  · simp [h3 v]

/-- A graph onto which a disc with holes retracts is connected. -/
theorem connected_of_isDeformationRetract
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) (v₀ : Fin nV) :
    (SimpleGraph.fromRel fun v w => ∃ e, G.ends e false = v ∧ G.ends e true = w).Connected := by
  set T := SimpleGraph.fromRel fun v w => ∃ e, G.ends e false = v ∧ G.ends e true = w
  have hT (e : Fin nE) : T.Reachable (G.ends e false) (G.ends e true) := by
    by_cases h : G.ends e false = G.ends e true
    · rw [h]
    · exact SimpleGraph.Adj.reachable ⟨h, .inl ⟨e, rfl, rfl⟩⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w => ?_, ⟨v₀⟩⟩
  exact (Checks.BandedGraph.forall_iff_of_edges hF hG (p := fun u => T.Reachable v u)
    (fun e => ⟨fun h => h.trans (hT e), fun h => h.trans (hT e).symm⟩) v w).1 .rfl

/-- **Closed lollipop shapes.** For a graph onto which a disc with holes retracts the two lists of
incidences are equivalent. -/
theorem isClosedLollipopShape_iff (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) :
    IsClosedLollipopShape G loop ↔ Published3.WRT.IsClosedLollipopShape G.ends loop := by
  have h1 := Checks.BandedGraph.card_edges_add_one hF hG
  refine ⟨fun h => ?_, fun h => ⟨h.2.1.1, h.2.1.2, ?_⟩⟩
  · have hg : 0 < g := by rcases h.2.2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> omega
    exact ⟨⟨connected_of_isDeformationRetract hF hG (G.ends (loop ⟨0, hg⟩) false), h1⟩,
      ⟨h.1, h.2.1⟩, h.2.2.symm.imp And.right And.right⟩
  · rcases h.2.2 with h3 | ⟨hV, hE⟩
    · obtain ⟨v⟩ := h.1.1.nonempty
      have h2 := v.pos
      have h4 := two_mul_card_edges_of_trivalent h3
      exact .inr ⟨by omega, h3⟩
    · exact .inl ⟨by omega, hV, hE⟩

/-- **Closed lollipop trees.** The two notions are equivalent. -/
theorem isClosedLollipopTree_iff :
    IsClosedLollipopTree G loop ↔ Published3.WRT.IsClosedLollipopTree G loop :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.isLollipopShape⟩,
    IsClosedLollipopShape.card_halfEdges_ne_one h.2.2⟩, fun h => h.1.closed h.2⟩

end Published3.Links
