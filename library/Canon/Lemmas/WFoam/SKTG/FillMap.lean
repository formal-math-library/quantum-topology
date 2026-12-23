import Canon.Lemmas.WFoam.SKTG.OpenedDesc
import Canon.Lemmas.WFoam.Unique.VertexEquation

/-!
# Linear maps on filled frames

Two linear maps that agree on the arrow diagrams on one skeleton agree on the elements inserted
in a frame on it. A diagram without arrows beside a filled frame is in a larger frame.

## Main results

* `WFoamB.ArrowSpace.map_fill`: agreement on a frame.
-/

namespace WFoamB

open Diagram

namespace StrandDiagram

variable {n : ℕ}

/-- A diagram in a frame lies on the skeleton of the frame. -/
theorem sameEdges_fillIn (F : Diagram Unit) (D : StrandDiagram n) :
    SameEdges F (D.fillIn F) :=
  ⟨rfl, rfl, rfl, List.Perm.of_eq (by simp [fillIn, Diagram.reword, Function.comp_def]), by
    simp [fillIn, Diagram.reword]⟩

/-- A diagram without arrows before a filled frame is in the frame after it. -/
theorem juxt_fillIn_right (F : Diagram Unit) {T : Diagram Unit} (hm : T.marks = [])
    (hc : T.chords = []) (D : StrandDiagram n) :
    Diagram.juxt T (D.fillIn F) = D.fillIn (Diagram.juxt T F) := by
  have hs : ∀ w ∈ T.words, w = [] := fun w hw => List.eq_nil_iff_forall_not_mem.2 fun z hz =>
    by
    have h : z ∈ T.marks := List.mem_flatten.2 ⟨w, hw, hz⟩
    rw [hm] at h
    exact List.not_mem_nil h
  have e : Mark.map (· + ([] : List Unit).length) = id := by
    funext z
    rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> rfl
  unfold fillIn Diagram.juxt
  simp only [Diagram.reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    List.map_append, List.map_map, hc, List.nil_append, e, List.map_id, Function.comp_def]
  congr 2
  · refine (List.map_id _).symm.trans (List.map_congr_left fun s hs' => ?_)
    have h := hs s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs', rfl⟩))
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp [h]
  · refine (List.map_id _).symm.trans (List.map_congr_left fun w hw => ?_)
    simp [hs w (List.mem_append_right _ hw)]

end StrandDiagram

namespace ArrowSpace

open StrandDiagram

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}

/-- **Agreement on a frame.** Linear maps that agree on the arrow diagrams without wens on the
skeleton of a frame agree on the elements inserted in it. -/
theorem map_fill {F : Diagram Unit} (hF : F.IsFrame n) (hw : F.WenFree) (x : ArrowAlgebra K n)
    {f g : Raw K true →ₗ[K] M}
    (h : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges F D →
      f (of K true D) = g (of K true D)) :
    f (fill K true F x) = g (fill K true F x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, fill_of K true hF]
    rw [h _ (valid_fillIn hF D) (wenFree_fillIn hw D) (sameEdges_fillIn F D)]

end ArrowSpace

end WFoamB
