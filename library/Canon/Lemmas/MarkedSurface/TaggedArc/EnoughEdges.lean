/-
A bordered surface with a puncture and another marked point has at least four edges.
-/
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.FareySet.PunctureLoop
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.MarkedSurface.ArcCurve.FoldedFace
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Bordered surfaces have enough edges

The only surfaces with at most three edges and boundary segments that have a puncture and another
marked point are the once-punctured monogon and the sphere with three punctures, which are no
bordered surfaces.

## Main results

* `MarkedSurface.IsBordered.hasEnoughEdges`: a triangulation on the Farey set of a bordered
  surface has enough edges.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

namespace MarkedSurface

/-- A triangulation with at most three edges has one face, and then at most three sides, or two
faces and three glued edges. -/
theorem faces_of_card_le_three {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) [Nonempty F] (h : Nat.card E ≤ 3) :
    Nat.card F = 1 ∨ (Nat.card F = 2 ∧ Nat.card E = 3 ∧ ∀ e, ¬ T.IsBoundaryEdge e) := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have hF := Nat.card_pos (α := F)
  have h3 := T.three_mul_card_faces
  have hsplit : Nat.card E = Nat.card {e : E // T.IsBoundaryEdge e} +
      Nat.card {e : E // ¬ T.IsBoundaryEdge e} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  rcases (by omega : Nat.card F = 1 ∨ (Nat.card F = 2 ∧ Nat.card E = 3 ∧
      Nat.card {e : E // T.IsBoundaryEdge e} = 0)) with h1 | ⟨h1, h2, h0⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, h2, fun e he => ?_⟩
    have : Nonempty {e : E // T.IsBoundaryEdge e} := ⟨⟨e, he⟩⟩
    exact (Nat.card_pos (α := {e : E // T.IsBoundaryEdge e})).ne' h0

/-- In a single triangle with two sides glued to each other these sides are consecutive and the
third one is glued to nothing. -/
theorem exists_folded_of_not_isBoundaryEdge {S F E : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S F E) [Subsingleton F] {e : E} (he : ¬ T.IsBoundaryEdge e) :
    ∃ f k, T.side f k = T.side f (k + 1) ∧ T.IsBoundaryEdge (T.side f (k + 2)) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨⟨g, l⟩, hl, hne⟩ : ∃ q : F × Fin 3, T.side q.1 q.2 = T.side f k ∧ q ≠ (f, k) := by
    by_contra hcon
    push Not at hcon
    exact he ⟨(f, k), rfl, fun q hq => hcon q hq⟩
  obtain rfl := Subsingleton.elim g f
  obtain ⟨j, hj⟩ : ∃ j, T.side g j = T.side g (j + 1) := by
    rcases eq_or_eq_add_one_or_eq_add_two k l with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨k, hl.symm⟩
    · exact ⟨k + 2, hl.trans (by rw [show k + 2 + 1 = k by fin_cases k <;> rfl])⟩
  refine ⟨g, j, hj, (g, j + 2), rfl, fun q hq => ?_⟩
  obtain ⟨g', i⟩ := q
  obtain rfl := Subsingleton.elim g' g
  rcases eq_or_eq_add_one_or_eq_add_two j i with rfl | rfl | rfl
  · rcases T.side_le_two (g', i + 1) (g', i) (g', i + 2) hj.symm hq with h | h | h <;>
      simp at h
  · rcases T.side_le_two (g', j) (g', j + 1) (g', j + 2) hj hq with h | h | h <;>
      simp at h
  · rfl

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
  {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E}

/-- **Bordered surfaces have enough edges.**  If a triangulation on the Farey set of a bordered
surface with marked points has a puncture and a cusp over another marked point, it has at least
four edges, boundary segments included. -/
theorem IsBordered.hasEnoughEdges (h : IsBordered o M)
    (T : FareySet.IdealTriangulation G p cusp ι) : T.HasEnoughEdges := by
  intro b u hb hbu
  by_contra hlt
  have := T.isFareyAction
  have hM := M.finite_toSet
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  have hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π := ⟨h1, h2, h3, h4⟩
  have hover : FareySet.IdealTriangulation.LiesOver G T.label T₀.side := ⟨π, h1, h2, h3, h4⟩
  obtain ⟨v, x, y, hc, hv⟩ := FareySet.IdealTriangulation.exists_isCorner_of_cusp T.not_crosses
    T.finite_crosses T.exists_crosses T.exists_three b
  have : Nonempty (Fin n) := ⟨(π (v, x, y)).1⟩
  rcases faces_of_card_le_three T₀ (by omega) with hn | ⟨-, hE, hint⟩
  · -- one face: it has two sides glued to each other
    have : Subsingleton (Fin n) := (Nat.card_eq_one_iff_unique.1 hn).1
    obtain ⟨e, he⟩ : ∃ e, ¬ T₀.IsBoundaryEdge e := by
      -- an edge at the puncture is inner
      obtain ⟨w, hw, hbw⟩ : ∃ w, T.IsEdge s(b, w) ∧ b ≠ w := by
        rcases hv with rfl | rfl | rfl
        · exact ⟨x, hc.2.1, fun e => sbtw_irrefl_left (e ▸ hc.1)⟩
        · exact ⟨y, hc.2.2.1, fun e => sbtw_irrefl_right (e ▸ hc.1)⟩
        · exact ⟨v, hc.2.2.2, fun e => sbtw_irrefl_left_right (e ▸ hc.1)⟩
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hw
      exact ⟨i, (hover.isInnerEdge_iff i).1 ((T.isInnerPair_iff hi).1 (hb.isInnerPair hbw))⟩
    obtain ⟨f, k, hk, hkb⟩ := exists_folded_of_not_isBoundaryEdge T₀ he
    obtain ⟨hdisc⟩ := nonempty_homeomorph_closedBall_of_folded T₀ hM f k hk
    obtain ⟨a, c, ha, hcn, hMeq⟩ := exists_eq_pair_of_folded T₀ hM f k hk hkb
    have hbd : (M : Set S) ∩ (𝓡∂ 2).boundary S = {a} := by
      rw [hMeq]
      ext z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun hz => hz.1.resolve_right fun e => hcn (e ▸ hz.2), fun hz => ⟨Or.inl hz, hz ▸ ha⟩⟩
    have hin : (M : Set S) ∩ (𝓡∂ 2).interior S = {c} := by
      rw [hMeq, ← ModelWithCorners.compl_boundary]
      ext z
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff]
      exact ⟨fun hz => hz.1.resolve_left fun e => hz.2 (e ▸ ha),
        fun hz => ⟨Or.inr hz, hz ▸ hcn⟩⟩
    have := h.one_lt_ncard_of_monogon ⟨hdisc⟩ (by rw [hbd, ncard_singleton])
    rw [hin, ncard_singleton] at this
    omega
  · -- two faces: the surface is closed, a sphere or a torus
    have hbdry : (𝓡∂ 2).boundary S = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨z', hz'W, hz'z, hz'⟩ := Surface.exists_mem_ne_and_mem_boundary_iff z
        ((hM.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds fun hzM => hzM.2 rfl)
      let U : TopologicalSpace.Opens S := ⟨(↑M)ᶜ, hM.isClosed.isOpen_compl⟩
      obtain ⟨e, he, -⟩ := (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T₀
        ⟨z', fun hm => hz'W ⟨hm, hz'z⟩⟩).1 (hz'.2 hz)
      exact hint e he
    obtain ⟨w⟩ : Nonempty S := inferInstance
    obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty o hbdry w
    have hS : IsOfType S g 0 0 :=
      hg.of_homeomorph ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ w)).trans
        (Homeomorph.Set.univ S))
    have hU : IsOfType {x : S // x ∉ (↑M : Set S)} g 0 M.card := by
      have h5 := hS.compl_of_closed hM
      rwa [ncard_coe_finset] at h5
    have hcount := T₀.card_edges_add_six_of_isOfType hU
    have hpos := Finset.card_pos.2 h.nonempty
    rw [hE] at hcount
    rcases (by omega : g = 0 ∧ M.card = 3 ∨ M.card = 1) with ⟨rfl, h6⟩ | h6
    · exact h.card_notMem_of_sphere hS.nonempty_homeomorph_sphere (by simp [h6])
    · obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h6
      have key : ∀ c, T.cuspPoint hM c = m := fun c => by
        have h7 : T.cuspPoint hM c ∈ M := T.cuspPoint_mem hM c
        exact Finset.mem_singleton.1 ((Finset.ext_iff.1 hm _).1 h7)
      obtain ⟨k, hk⟩ := T.exists_smul_eq_of_cuspPoint_eq hM hπ hL ((key u).trans (key b).symm)
      exact hbu k hk

end MarkedSurface
