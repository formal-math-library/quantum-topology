/-
The insertion of a collapsed edge is realised.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.InsertCollapse
import Canon.Lemmas.Surface.FatGraph.Realised

/-!
# The insertion of a collapsed edge is realised

* `Surface.FatGraph.IsCollapsibleEdge.isRealised_collapseInsert`: the insertion is realised, as
  it is induced after the collapse of the edge in the blown up graph.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

namespace IsCollapsibleEdge

variable {G : FatGraph} {e : G.Dart} (he : G.IsCollapsibleEdge e)

include he

/-- **The insertion of a collapsed edge is realised.** -/
theorem isRealised_collapseInsert : (collapseInsert he).IsRealised := by
  obtain ⟨pb, hw, hb⟩ := (collapseInsert he).exists_blowUpMap
  obtain ⟨q, hq, hqk, hqn⟩ := he.blowUpEdge.exists_collapseWalk
  have hmap : ∀ l : List G.blowUp.Dart, (∀ z ∈ l, ¬ G.blowUp.OnEdge (.inl e) z) →
      q.wordImage l = l.map q.base := by
    intro l hl
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [WalkMap.wordImage_cons, ih fun y hy => hl y (List.mem_cons_of_mem _ hy),
        (hqk z (hl z List.mem_cons_self)).1, List.map_cons, (hqk z (hl z List.mem_cons_self)).2]
      rfl
  have htoHead : ∀ d, q.wordImage (G.toHead e d) = [] ∧
      q.wordImage (G.blowUp.revWalk (G.toHead e d)) = [] := fun d => by
    have h : q.wordImage (G.toHead e d) = [] := by
      unfold toHead
      split_ifs
      · show q.word (.inl e) ++ [] = []
        rw [(hqn _ (Or.inl rfl)).1]
        rfl
      · rfl
    exact ⟨h, (WalkMap.wordImage_revWalk _ _).trans (congrArg _ h)⟩
  have hinl : ∀ x, (q.comp pb).word (.inl x) = [he.keptDart x] := fun x => by
    show q.wordImage (pb.word (.inl x)) = _
    rw [hw]
    show q.wordImage ((collapseInsert he).edgeWord x) = _
    rw [edgeWord_collapseInsert, WalkMap.wordImage_append, WalkMap.wordImage_append,
      (htoHead _).2, (htoHead _).1, List.nil_append, List.append_nil]
    have hx : ¬ G.blowUp.OnEdge (.inl e) (.inl x.1) := fun k => x.2 (blowUp_onEdge_inl.1 k)
    exact (hmap [.inl x.1] fun z hz => (List.mem_singleton.1 hz).symm ▸ hx).trans
      (congrArg (fun d => [d]) (hqk _ hx).2)
  have hseg : ∀ u, (q.comp pb).word (.inr (u, true)) =
      (List.range (G.arcCount e u.1.1)).map fun i => he.pieceDart u i true := fun u => by
    show q.wordImage (pb.word (.inr (u, true))) = _
    rw [hw]
    show q.wordImage ((collapseInsert he).forwardArc _ _) = _
    rw [he.forwardArc_eq_circleArc u.1,
      ← range_map_eq_circleArc _ _ fun i => pow_mem_marked (he.insertBase_mem u.2) i]
    refine (hmap _ fun z hz => ?_).trans ((List.map_map).trans (List.map_congr_left fun i _ => ?_))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      exact blowUp_not_onEdge_inr _
    · exact (hqk _ (blowUp_not_onEdge_inr _)).2
  obtain ⟨Ψ, hΨ⟩ := hq.exists_isInducedBy
  obtain ⟨Φ, hΦ⟩ := (he.isForestCollapse_insert hinl hseg).exists_isInducedBy
  obtain ⟨P, hP⟩ := pb.exists_isSpaceMap
  obtain ⟨Q, hQ⟩ := q.exists_isSpaceMap
  obtain ⟨R, hR⟩ := (q.comp pb).exists_isSpaceMap
  exact (FatMap.isRealised_iff _).2 ⟨_, pb, hw, hb, WalkMap.IsInducedBy.of_comp hΨ hΦ hP hQ hR
    (WalkMap.homotopic_comp (g := pb) (g' := q) (w := q.comp pb) (fun _ => SameVertex.refl _ _)
      (fun _ => PathEquiv.refl _) hP hQ hR)⟩

end IsCollapsibleEdge

end FatGraph

end Surface

end
