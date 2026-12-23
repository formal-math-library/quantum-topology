import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint
import Canon.Published5.StringNet.Legs

/-!
# The edges of a graph with a boundary value

An edge of a graph with a boundary value lies in the interior of the surface, or a piece of it is a
piece of a leg, and then it has the colour of this leg.

## Main results

* `Published5.StringNet.GraphWithLegs.isInner_or_colour_mem`: the two kinds of edges.
-/

namespace Published5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets CategoryTheory Set Filter Topology
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U}

/-- **An edge of a graph with a boundary value lies in the interior of the surface, with straight
stretches through all its inner points, or has the colour of a leg.** -/
theorem GraphWithLegs.isInner_or_colour_mem [T2Space S] (Γ : GraphWithLegs σ U V)
    (e : Fin Γ.numEdges) :
    (U ∈ 𝓝[univ] Γ.vertex (Γ.source e) ∧ U ∈ 𝓝[univ] Γ.vertex (Γ.target e) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ U g ∧
        IsStraightStretch Γ.toGraphData g e a b ∧ τ ∈ Ioo a b) ∨
    ∃ p ∈ V.1, p.2 = Γ.colour e := by
  obtain ⟨K, hKU, hK, hag⟩ := Γ.agree
  have hc := continuousOn_graph_edge Γ.toColouredGraph e
  by_cases h : MapsTo (Γ.edge e) (Icc 0 1) K
  · have hU : ∀ t ∈ Icc (0 : ℝ) 1, U ∈ 𝓝 (Γ.edge e t) := fun t ht =>
      V.2.1.mem_nhds (hKU (h ht))
    refine .inl ⟨?_, ?_, fun τ hτ => ?_⟩
    · rw [nhdsWithin_univ, ← Γ.edge_zero]
      exact hU 0 ⟨le_rfl, zero_le_one⟩
    · rw [nhdsWithin_univ, ← Γ.edge_one]
      exact hU 1 ⟨zero_le_one, le_rfl⟩
    · obtain ⟨g, hgc, -, -, hg⟩ := exists_chartDisc (σ := σ) (hU τ (Ioo_subset_Icc_self hτ))
        isCompact_unitSquare squareCentre
      exact exists_isStraightStretch_of_mem Γ.toColouredGraph
        (hg (AffineMap.id ℝ ℂ) (by simp) fun z hz => hz) hτ
        ⟨squareCentre, squareCentre_mem, hgc⟩
  · -- a piece of the edge lies off the compact part
    obtain ⟨t, ht, htK⟩ : ∃ t ∈ Icc (0 : ℝ) 1, Γ.edge e t ∉ K := by
      simpa [MapsTo, and_assoc] using h
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((hc t ht).eventually (hK.isClosed.isOpen_compl.mem_nhds htK)))
    have hab : max 0 (t - δ / 2) < min 1 (t + δ / 2) := max_lt
      (lt_min zero_lt_one (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
    have ha : 0 ≤ max 0 (t - δ / 2) := le_max_left _ _
    have hb : min 1 (t + δ / 2) ≤ 1 := min_le_left _ _
    obtain ⟨i, -, hi, -⟩ := hag.1.1 e _ ⟨ha, hab.le.trans hb⟩ _ ⟨ha.trans hab.le, hb⟩ hab
      fun s hs => hball (abs_lt.2 ⟨by linarith [(le_max_right _ _).trans hs.1],
        by linarith [hs.2.trans (min_le_right _ _)]⟩) ⟨ha.trans hs.1, hs.2.trans hb⟩
    exact .inr ⟨_, List.getElem_mem i.2, hi⟩

end Published5.StringNet
