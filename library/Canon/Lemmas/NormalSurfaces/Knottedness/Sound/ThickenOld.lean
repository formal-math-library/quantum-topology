/-
The old part of a thickened complex cut open along its surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Parts
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenStage

/-!
# The old part of a thickened complex

Cut open along its surface a thickened complex falls apart into the complex cut open along the set
and the bands with the hubs.

## Main definitions

* `PatternedComplex.IsThickenable.oldDarts`: the list of the old darts.

## Main results

* `PatternedComplex.IsThickenable.restrict_oldDarts`: they make the complex cut open along the set.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

/-- Complexes whose darts with equal numbers correspond are equal. -/
theorem eq_of_isRelabelling_cast {C C' : PatternedComplex} (e : C.size = C'.size)
    (h : IsRelabelling (finCongr e)) : C = C' := by
  refine table_injective ?_
  refine List.ext_getElem (by simp [table, e]) fun i hi hi' => ?_
  have hiC : i < C.size := by simpa [table] using hi
  simp only [table, List.getElem_ofFn]
  have hd : (⟨i, by simpa [table] using hi'⟩ : Fin C'.size) = finCongr e ⟨i, hiC⟩ := Fin.ext rfl
  rw [hd, h.rot, h.flip, h.glue, h.kind, h.mark]
  rfl

namespace IsThickenable

variable {C : PatternedComplex} {W : Finset (Fin C.size)} (h : C.IsThickenable W)

/-- The old darts of the thickened complex in their order. -/
noncomputable def oldDarts : List (Fin h.sheets.unglue.size) :=
  (List.finRange C.size).map fun d => thickEquiv h (.old d)

/-- The old darts keep the gluing off the set. -/
theorem glue_old (d : Fin C.size) :
    h.sheets.unglue.glue (thickEquiv h (.old d)) =
      thickEquiv h (.old ((C.unglue h.isUngluable).glue d)) := by
  change h.sheets.isUngluable.keptGlue (thickEquiv h (.old d)) =
    thickEquiv h (.old (h.isUngluable.keptGlue d))
  rw [IsUngluable.keptGlue_apply, IsUngluable.keptGlue_apply]
  by_cases hd : d ∈ W
  · rw [if_pos (of_decide_eq_true ((h.sheets_mem (.old d)).trans (decide_eq_true hd))), if_pos hd]
  · rw [if_neg (of_decide_eq_false ((h.sheets_mem (.old d)).trans (decide_eq_false hd))), if_neg hd,
      thicken_glue, thickGlue, dif_neg hd]

/-- The old darts are closed under the three maps of the open complex. -/
theorem isClosedList_oldDarts : h.sheets.unglue.IsClosedList h.oldDarts where
  nodup := (List.nodup_finRange _).map
    ((thickEquiv h).injective.comp fun _ _ e => ThickDart.old.inj e)
  rot_mem i hi := by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hi
    refine List.mem_map.2 ⟨C.rot d, List.mem_finRange _, ?_⟩
    rw [← C.next_flip]
    exact (thicken_rot h (.old d)).symm
  flip_mem i hi := by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨C.flip d, List.mem_finRange _, (thicken_flip h (.old d)).symm⟩
  glue_mem i hi := by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨_, List.mem_finRange _, (h.glue_old d).symm⟩

/-- The places of the old darts. -/
theorem length_oldDarts : h.oldDarts.length = C.size := by
  simp [oldDarts]

/-- The dart at a place. -/
theorem get_oldDarts (i : Fin h.oldDarts.length) :
    h.oldDarts.get i = thickEquiv h (.old (i.cast h.length_oldDarts)) := by
  change h.oldDarts[i.1] = _
  simp only [oldDarts, List.getElem_map, List.getElem_finRange]
  rfl

variable (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)
  (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap)
include hc hs hcap

/-- The old darts keep the marks of the complex cut open along the set. -/
theorem mark_old (d : Fin C.size) :
    h.sheets.unglue.mark (thickEquiv h (.old d)) = (C.unglue h.isUngluable).mark d := by
  have hmem : ∀ z : Fin C.size, thickEquiv h (.old z) ∈ h.sheets.carrier ↔ z ∈ W := fun z => by
    have := h.sheets_mem (.old z)
    simpa [Sheets.mem, ThickDart.isSheet] using this
  refine Bool.eq_iff_iff.2 ((mark_unglue _ _).trans ?_)
  rw [h.sheets.isUngluable.isUnglueMarked_iff (h.hasSteadyBridges_thicken hc hs hcap),
    mark_unglue, h.isUngluable.isUnglueMarked_iff hs, thicken_mark, thicken_flip, thicken_kind,
    thicken_kind]
  simp only [thickFlip, thickKind, thickMark, hmem]

/-- **The old darts make the complex cut open along the set.** -/
theorem restrict_oldDarts :
    h.sheets.unglue.restrict h.oldDarts h.isClosedList_oldDarts = C.unglue h.isUngluable := by
  refine eq_of_isRelabelling_cast h.length_oldDarts ?_
  have hinj : ∀ {i : Fin h.oldDarts.length} {d : Fin C.size},
      h.oldDarts.get i = thickEquiv h (.old d) → finCongr h.length_oldDarts i = d := fun e =>
    ThickDart.old.inj ((thickEquiv h).injective ((h.get_oldDarts _).symm.trans e))
  have hget : ∀ i : Fin (h.sheets.unglue.restrict h.oldDarts h.isClosedList_oldDarts).size,
      h.oldDarts.get i = thickEquiv h (.old (i.cast h.length_oldDarts)) := h.get_oldDarts
  refine ⟨fun i => (hinj ?_).symm, fun i => (hinj ?_).symm, fun i => (hinj ?_).symm, fun i => ?_,
    fun i => ?_⟩
  · refine (get_restrict_rot h.isClosedList_oldDarts i).trans ?_
    erw [hget]
    refine (thicken_rot h (.old _)).trans ?_
    simp [thickNext, thickFlip, C.flip_flip]
    rfl
  · refine (get_restrict_flip h.isClosedList_oldDarts i).trans ?_
    erw [hget]
    exact thicken_flip h (.old _)
  · refine (get_restrict_glue h.isClosedList_oldDarts i).trans ?_
    erw [hget]
    exact h.glue_old _
  · change _ = h.sheets.unglue.kind (h.oldDarts.get i)
    erw [hget]
    set d := i.cast h.length_oldDarts
    by_cases hd : d ∈ W
    · rw [h.sheets.kind_of_mem_unglue ((h.sheets_mem (.old d)).trans (decide_eq_true hd))]
      exact kind_unglue_of_mem _ hd
    · rw [h.sheets.kind_of_not_mem ((h.sheets_mem (.old d)).trans (decide_eq_false hd)),
        thicken_kind]
      exact kind_unglue_of_not_mem _ hd
  · change _ = h.sheets.unglue.mark (h.oldDarts.get i)
    erw [hget, h.mark_old hc hs hcap]
    rfl

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex

