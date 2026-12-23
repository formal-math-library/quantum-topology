import Canon.Lemmas.WFoam.ChordRel.Graph
import Canon.Lemmas.WFoam.SKTG.Chords
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Diagrams of long trivalent graphs, planar or not

The operations of signed knotted trivalent graphs keep the valid Gauss diagrams without caps and
wens and with one or two tangle ends, whether or not they can be drawn in the plane.

## Main definitions

* `WFoamB.SKTG.IsPlain`.

## Main results

* `WFoamB.SKTG.IsPlain.gaussUnary`, `WFoamB.SKTG.IsPlain.glue`.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- A valid Gauss diagram without caps and wens and with one or two tangle ends. -/
structure IsPlain (d : Diagram Bool) : Prop where
  valid : d.Valid
  caps : d.caps = 0
  wen : Mark.wen ∉ d.marks
  ends : d.ends = 1 ∨ d.ends = 2

variable {d T S : Diagram Bool}

theorem IsDiagram.isPlain (h : IsDiagram d) : IsPlain d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem IsPlain.isDiagram (h : IsPlain d) (hp : Planar d) : IsDiagram d :=
  ⟨h.valid, h.caps, h.wen, h.ends, hp⟩

theorem IsPlain.marks_perm (h : IsPlain d) : d.marks.Perm (allMarks d.chords.length) := by
  have hf : (d.marks.filter fun x => x ≠ Mark.wen) = d.marks :=
    List.filter_eq_self.2 fun x hx => decide_eq_true fun e => h.wen (e ▸ hx)
  exact hf ▸ h.valid.2

theorem IsPlain.mem_marks (h : IsPlain d) {c : ℕ} (hc : c < d.chords.length) :
    Mark.over c ∈ d.marks ∧ Mark.under c ∈ d.marks :=
  ⟨h.marks_perm.mem_iff.2 (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩),
    h.marks_perm.mem_iff.2 (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by simp⟩)⟩

theorem wen_mem_marks_skeleton :
    Mark.wen ∈ (d.skeleton : Diagram Unit).marks ↔ Mark.wen ∈ d.marks := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact mem_marks.2 (Or.inl ⟨t, ht, (List.mem_filter.1 hx).1⟩)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact mem_marks.2 (Or.inr ⟨u, hu, (List.mem_filter.1 hx).1⟩)
  · exact mem_marks.2 (Or.inl ⟨_, List.mem_map_of_mem hs, List.mem_filter.2 ⟨hx, by simp⟩⟩)
  · exact mem_marks.2 (Or.inr ⟨_, List.mem_map_of_mem hw, List.mem_filter.2 ⟨hx, by simp⟩⟩)

theorem isPlain_iff_skeleton :
    IsPlain d ↔ ChordRel.IsChordDiagram d.skeleton ∧ d.HasChords := by
  refine ⟨fun h => ⟨⟨(isGraph_skeleton h.valid).1, h.caps,
    mt wen_mem_marks_skeleton.1 h.wen, h.ends⟩,
    h.valid.2⟩, fun ⟨h, h'⟩ => ⟨⟨(hasSkeleton_skeleton _).1 h.1.1, h'⟩, h.2.1,
      mt wen_mem_marks_skeleton.2 h.2.2.1, h.2.2.2⟩⟩

theorem IsPlain.gaussUnary (h : IsPlain d) (i : Op₁) : IsPlain (gaussUnary i d) := by
  have hs := isPlain_iff_skeleton.1 h
  refine isPlain_iff_skeleton.2 ⟨?_, hasChords_gaussUnary i hs.2⟩
  rw [skeleton_gaussUnary i h.valid.1]
  have := ChordRel.isChordDiagram_graphUnary i hs.1
  rwa [show ((d.skeleton : Diagram Unit).skeleton : Diagram Unit) = d.skeleton by
    simp [Diagram.skeleton, Function.comp_def]] at this

theorem IsPlain.glue (hT : IsPlain T) (hS : IsPlain S) (j : Op₂) : IsPlain (glue j T S) := by
  refine isPlain_iff_skeleton.2 ⟨?_, hasChords_glue j hT.valid hS.valid⟩
  rw [skeleton_glue j hT.valid.1]
  exact ChordRel.isChordDiagram_glue_graph j (isPlain_iff_skeleton.1 hT).1
    (isPlain_iff_skeleton.1 hS).1

end WFoamB.SKTG
