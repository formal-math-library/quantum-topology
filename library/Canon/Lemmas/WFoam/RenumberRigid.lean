import Canon.Lemmas.WFoam.SkeletonLoops
import Canon.Lemmas.WFoam.WenCancel
import Canon.Lemmas.WFoam.Renumber

/-!
# The numbering of vertices and caps is determined by the skeleton

The diagrams of w-tangled foams carry numbers on their vertices and caps, by which the
operations name the edges, and the relations keep these numbers. This file shows that the
numbers are not a choice made for each foam: they belong to the skeleton.

A renumbering of the vertices and caps that keeps the edges of a valid diagram, up to their
order, fixes a point of the skeleton exactly when it fixes a point joined to it by a path
(`WFoamB.Diagram.map_eq_self_iff_of_walk`), because a tangle end, a leg of a vertex or a cap is
the start or the stop of one edge only. The tangle ends are not renumbered, so every point
joined to a tangle end is fixed (`WFoamB.Diagram.map_eq_self_of_conn`). Hence, when every
vertex and every cap is joined to a tangle end, a renumbering that keeps the edges changes
nothing (`WFoamB.Diagram.renumber_eq_self_of_arcs`). The skeleton of a foam, as an element of
the skeleta of w-tangled foams or of orientable w-tangled foams, determines the edges with
their ends; so if the renumbered diagram has the skeleton of the diagram, it is the diagram
(`WFoamB.renumber_eq_self_of_skeleton_eq`, `WFoamB.renumber_eq_self_of_skeleton_eq_orientable`).
A renumbering that does change the diagram gives a diagram on another skeleton.
-/

namespace WFoamB

open Diagram

namespace Diagram

variable {σ : Type} {d : Diagram σ} {g h : ℕ → ℕ}

/-- The ends of the edges of a renumbered diagram are the renamed ends of the edges. -/
theorem arcs_renumber (g h : ℕ → ℕ) (d : Diagram σ) :
    (d.renumber g h).arcs =
      d.arcs.map (Prod.map (End.map id g h) (End.map id g h)) := by
  unfold arcs
  change (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)).map _ = _
  rw [List.map_map, List.map_map]
  rfl

/-- A renaming of the ends that fixes the point at which an end lies fixes the end. -/
theorem map_eq_self_of_root (g h : ℕ → ℕ) {a : End}
    (ha : End.map id g h a.root = a.root) : End.map id g h a = a := by
  induction a using End.cases' with
  | tangle i => rfl
  | leg v l =>
    have e : g v = v := by
      have h1 : End.leg (g v) 0 = End.leg v 0 := ha
      exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))).1
    change End.leg (g v) l = End.leg v l
    rw [e]
  | cap k => exact ha

/-- A renaming of the ends that fixes an end fixes the point at which it lies. -/
theorem map_root_eq_self (g h : ℕ → ℕ) {a : End}
    (ha : End.map id g h a = a) : End.map id g h a.root = a.root := by
  induction a using End.cases' with
  | tangle i => rfl
  | leg v l =>
    have e : g v = v := by
      have h1 : End.leg (g v) l = End.leg v l := ha
      exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))).1
    change End.leg (g v) 0 = End.leg v 0
    rw [e]
  | cap k => exact ha

/-- A renumbering that keeps the edges of a valid diagram, up to their order, fixes the point
where an edge stops exactly when it fixes the point where the edge starts. -/
theorem map_root_stop_iff (hd : d.Valid)
    (hs : (d.arcs.map (Prod.map (End.map id g h) (End.map id g h))).Perm d.arcs) {s : Strand}
    (hmem : s ∈ d.strands) :
    End.map id g h s.1.root = s.1.root ↔ End.map id g h s.2.2.root = s.2.2.root := by
  have hsep := ArrowFlow.sep2_of_valid hd
  have hin : (End.map id g h s.1, End.map id g h s.2.2) ∈ d.arcs :=
    hs.mem_iff.1 (List.mem_map.2 ⟨(s.1, s.2.2), List.mem_map.2 ⟨s, hmem, rfl⟩, rfl⟩)
  obtain ⟨s', hs', e⟩ := List.mem_map.1 hin
  have e1 : s'.1 = End.map id g h s.1 := congrArg Prod.fst e
  have e2 : s'.2.2 = End.map id g h s.2.2 := congrArg Prod.snd e
  constructor
  · intro ha
    have h1 := map_eq_self_of_root g h ha
    have h2 : s' = s := hsep.eq_of_start hs' hmem (e1.trans h1)
    rw [h2] at e2
    exact map_root_eq_self g h e2.symm
  · intro hb
    have h1 := map_eq_self_of_root g h hb
    have h2 : s' = s := hsep.eq_of_stop hs' hmem (e2.trans h1)
    rw [h2] at e1
    exact map_root_eq_self g h e1.symm

/-- A renumbering that keeps the edges of a valid diagram, up to their order, fixes a point of
the skeleton exactly when it fixes a point joined to it by a path. -/
theorem map_eq_self_iff_of_walk (hd : d.Valid)
    (hs : (d.arcs.map (Prod.map (End.map id g h) (End.map id g h))).Perm d.arcs) {a c : End}
    {q : Bool} (hw : d.Walk a c q) :
    End.map id g h a = a ↔ End.map id g h c = c := by
  induction hw with
  | nil a => exact Iff.rfl
  | @fwd s hmem c q _ ih =>
    have h1 := map_root_stop_iff hd hs hmem
    have r1 : (s.1.root).root = s.1.root := by
      induction s.1 using End.cases' <;> rfl
    have r2 : (s.2.2.root).root = s.2.2.root := by
      induction s.2.2 using End.cases' <;> rfl
    refine Iff.trans ⟨fun ha => ?_, fun hb => ?_⟩ ih
    · exact map_eq_self_of_root g h (by rw [r2]; exact h1.1 (r1 ▸ map_root_eq_self g h ha))
    · exact map_eq_self_of_root g h (by rw [r1]; exact h1.2 (r2 ▸ map_root_eq_self g h hb))
  | @bwd s hmem c q _ ih =>
    have h1 := map_root_stop_iff hd hs hmem
    have r1 : (s.1.root).root = s.1.root := by
      induction s.1 using End.cases' <;> rfl
    have r2 : (s.2.2.root).root = s.2.2.root := by
      induction s.2.2 using End.cases' <;> rfl
    refine Iff.trans ⟨fun hb => ?_, fun ha => ?_⟩ ih
    · exact map_eq_self_of_root g h (by rw [r1]; exact h1.2 (r2 ▸ map_root_eq_self g h hb))
    · exact map_eq_self_of_root g h (by rw [r2]; exact h1.1 (r1 ▸ map_root_eq_self g h ha))

/-- A renumbering of the vertices and caps that keeps the edges of a valid diagram, up to their
order, fixes every point of the skeleton that is joined to a tangle end by a path. -/
theorem map_eq_self_of_conn (hd : d.Valid)
    (hs : (d.arcs.map (Prod.map (End.map id g h) (End.map id g h))).Perm d.arcs) {i : ℕ}
    {a : End} (hc : d.Conn (End.tangle i) a) : End.map id g h a = a := by
  obtain ⟨q, hw⟩ := hc
  exact (map_eq_self_iff_of_walk hd hs hw).1 rfl

/-- **The numbering of the vertices and the caps is determined by the edges**: a renumbering
of the vertices and caps of a valid diagram that keeps its edges, up to their order, changes
nothing when every vertex and every cap is joined to a tangle end by a path in the skeleton. -/
theorem renumber_eq_self_of_arcs (hd : d.Valid)
    (hs : (d.renumber g h).arcs.Perm d.arcs)
    (hv : ∀ v < d.vertices.length, ∃ i, d.Conn (End.tangle i) (End.leg v 0))
    (hk : ∀ k < d.caps, ∃ i, d.Conn (End.tangle i) (End.cap k)) :
    d.renumber g h = d := by
  rw [arcs_renumber] at hs
  have hg : ∀ v < d.vertices.length, g v = v := fun v hlt => by
    obtain ⟨i, hc⟩ := hv v hlt
    have h1 : End.leg (g v) 0 = End.leg v 0 := map_eq_self_of_conn hd hs hc
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))).1
  have hh : ∀ k < d.caps, h k = k := fun k hlt => by
    obtain ⟨i, hc⟩ := hk k hlt
    have h1 : End.cap (h k) = End.cap k := map_eq_self_of_conn hd hs hc
    exact cap_inj.1 h1
  have hfix : ∀ ε ∈ d.skeletonEnds, End.map id g h ε = ε := by
    intro ε hε
    rcases mem_skeletonEnds_cases hε with ⟨k, -, rfl⟩ | ⟨v, hlt, l, rfl⟩ | ⟨c, hlt, rfl⟩
    · rfl
    · change End.leg (g v) l = End.leg v l
      rw [hg v hlt]
    · change End.cap (h c) = End.cap c
      rw [hh c hlt]
  have e1 : (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) =
      d.strands := by
    conv_rhs => rw [← List.map_id d.strands]
    refine List.map_congr_left fun s hmem => ?_
    rw [hfix _ (hd.ends_mem hmem).1, hfix _ (hd.ends_mem hmem).2]
    rfl
  have e2 : renumberTypes g d.vertices = d.vertices := by
    unfold renumberTypes
    refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, hg i h2, List.getD_eq_getElem _ _ h2]
  change Diagram.mk d.ends (renumberTypes g d.vertices) d.caps
    (d.strands.map fun s => (End.map id g h s.1, s.2.1, End.map id g h s.2.2)) d.loops
    d.chords = d
  rw [e1, e2]
  rfl

end Diagram

/-- **The numbering of the vertices and the caps of a w-tangled foam is determined by its
skeleton**: if a valid foam diagram with its vertices and caps renumbered has the skeleton of
the diagram, as a skeleton of w-tangled foams, and every vertex and every cap of the diagram is
joined to a tangle end by a path in the skeleton, then the renumbered diagram is the diagram.
So a foam on a given skeleton whose vertices and caps are joined to tangle ends has one
numbering only. -/
theorem renumber_eq_self_of_skeleton_eq {d : Diagram Bool} (hd : d.Valid) {g h : ℕ → ℕ}
    (hs : (Quot.mk _ (d.renumber g h) : Skeleton WRel foamAux) = Quot.mk _ d)
    (hv : ∀ v < d.vertices.length, ∃ i, d.Conn (End.tangle i) (End.leg v 0))
    (hk : ∀ k < d.caps, ∃ i, d.Conn (End.tangle i) (End.cap k)) :
    d.renumber g h = d :=
  renumber_eq_self_of_arcs hd (Skeleton.parityEq_of_mk_eq hs).arcs_perm hv hk

/-- **The numbering of the vertices and the caps of an orientable w-tangled foam is determined
by its skeleton**: if a valid foam diagram with its vertices and caps renumbered has the
skeleton of the diagram, as a skeleton of orientable w-tangled foams, and every vertex and
every cap of the diagram is joined to a tangle end by a path in the skeleton, then the
renumbered diagram is the diagram. -/
theorem renumber_eq_self_of_skeleton_eq_orientable {d : Diagram Bool} (hd : d.Valid)
    {g h : ℕ → ℕ}
    (hs : (Quot.mk _ (d.renumber g h) : Skeleton ORel ofoamAux) = Quot.mk _ d)
    (hv : ∀ v < d.vertices.length, ∃ i, d.Conn (End.tangle i) (End.leg v 0))
    (hk : ∀ k < d.caps, ∃ i, d.Conn (End.tangle i) (End.cap k)) :
    d.renumber g h = d :=
  renumber_eq_self_of_arcs hd (Skeleton.parityEq_of_mk_eq_orientable hs).arcs_perm hv hk

end WFoamB
