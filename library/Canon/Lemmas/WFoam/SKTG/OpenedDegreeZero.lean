import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.Eval.GroupLikeStandard

/-!
# The degree zero of the opened values

The term of degree zero of the opened value of a diagram of a knotted graph is the class of its
skeleton read as a foam and cut open, so it is one on all diagrams with one skeleton.

## Main results

* `WFoamB.ArrowSpace.openedValue_zero_eq`.
-/

namespace WFoamB

open Diagram SKTG
open IsFoamOf (toFoam foamType)

namespace Diagram

/-- A diagram with chords for all its marks and none of either has empty words. -/
theorem word_eq_nil_of_chords {d : Diagram Unit} (hd : d.Valid) (hw : d.WenFree)
    (hc : d.chords = []) {w : List Mark} (hm : w ∈ d.words) : w = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
  have hzm : z ∈ d.marks := List.mem_flatten.2 ⟨w, hm, hz⟩
  have h := hd.2.mem_iff.1 (List.mem_filter.2 ⟨hzm, decide_eq_true fun e => hw (e ▸ hzm)⟩)
  simp [hc] at h

/-- Two diagrams without chords and without closed components on the same edges are one. -/
theorem SameEdges.same_of_chords {d d' : Diagram Unit} (h : SameEdges d d') (hd : d.Valid)
    (hw : d.WenFree) (hc : d.chords = []) (hd' : d'.Valid) (hw' : d'.WenFree)
    (hc' : d'.chords = []) (hl : d.loops = []) : Same d d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hs : ∀ {e : Diagram Unit}, e.Valid → e.WenFree → e.chords = [] →
      e.strands = (e.strands.map fun s => (s.1, s.2.2)).map fun p => (p.1, [], p.2) :=
    fun {e} he hew hec => by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id e.strands]
    refine List.map_congr_left fun s hs => ?_
    have h0 := word_eq_nil_of_chords he hew hec
      (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))
    exact Prod.ext rfl (Prod.ext h0 rfl)
  refine ⟨h1, h2, h3, hc'.trans hc.symm, ?_, ?_⟩
  · rw [hs hd hw hc, hs hd' hw' hc']
    exact h4.map _
  · rw [hl, List.eq_nil_of_length_eq_zero (h5.trans (by simp [hl]))]

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K] {W : ℕ → Series K 2} {C : Series K 1}
  (hW : ∀ v, GradedCompletion.component (degreePart K 2) 0 (W v) = 1)
  (hC : GradedCompletion.component (degreePart K 1) 0 C = 1)

include hW hC

/-- The term of degree zero of a standard value: the frame with the slots emptied. -/
theorem exists_value_standard_zero {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) :
    ∃ D : Diagram Unit, D.Valid ∧ D.WenFree ∧ SameEdges d D ∧ D.chords = [] ∧
      value K true (BoxValues.standard W C) d 0 = of K true D := by
  classical
  set ψ := fun x : Site => (d.slotAt x).map
    (Fintype.equivFin (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)))
  have hF := (hd.isLabelling_slotAt.map (Fintype.equivFin
    (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)))).isFrame
  refine ⟨(StrandDiagram.empty _).fillIn (d.frameWith ψ), StrandDiagram.valid_fillIn hF _,
    StrandDiagram.wenFree_fillIn (wenFree_frameWith hw ψ) _, ?_, ?_, ?_⟩
  · exact SameEdges.trans (d' := d.frameWith ψ)
      ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [frameWith, Function.comp_def]),
        by simp [frameWith]⟩
      ⟨rfl, rfl, rfl, List.Perm.of_eq (by
        simp [StrandDiagram.fillIn, Diagram.reword, Function.comp_def]),
        by simp [StrandDiagram.fillIn, Diagram.reword]⟩
  · exact List.eq_nil_of_length_eq_zero ((StrandDiagram.chords_fillIn _ _).trans
      (by simp [StrandDiagram.degree, StrandDiagram.empty, ArrowWord.degree, ArrowWord.ends]))
  · unfold value boxEval fillSeries
    rw [component_zero_boxProd _ ?_
      (show ∀ k, GradedCompletion.component (degreePart K 1) 0
          ((BoxValues.standard W C).one d k) = 1 from fun k => component_zero_switchSeries _ hC),
      show (1 : ArrowAlgebra K _) = ArrowAlgebra.of K (1 : StrandDiagram _) by
        rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one], fill_of K true hF]
    · rfl
    · rintro (c | v)
      · exact GradedCompletion.component_zero_exp _
      · refine component_zero_switchSeries _ ?_
        split_ifs
        · exact hW _
        · rw [component_tailSignSeries, hW, map_one]

/-- **The degree zero of the opened value is one on each skeleton.** -/
theorem openedValue_zero_eq {d d' : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (hd' : d'.Valid) (hw' : d'.WenFree) (h : SameEdges d d') :
    openedValue K (BoxValues.standard W C) d 0 = openedValue K (BoxValues.standard W C) d' 0 := by
  obtain ⟨D, hD, hDw, hDe, hDc, e⟩ := exists_value_standard_zero hW hC
    (valid_openLoops_toFoam hd) (wenFree_openLoops (wenFree_toFoam hw))
  obtain ⟨D', hD', hDw', hDe', hDc', e'⟩ := exists_value_standard_zero hW hC
    (valid_openLoops_toFoam hd') (wenFree_openLoops (wenFree_toFoam hw'))
  unfold openedValue
  rw [e, e']
  refine congrArg (toOpened K) (of_eq_of_same K true hD hD'
    (SameEdges.same_of_chords ((hDe.symm.trans h.toFoam.openLoops).trans hDe') hD hDw hDc hD'
      hDw' hDc' (List.eq_nil_of_length_eq_zero ?_)))
  exact hDe.2.2.2.2.trans rfl

end ArrowSpace

end WFoamB
