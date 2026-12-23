import Canon.Lemmas.WFoam.Eval.GroupLike
import Canon.Lemmas.WFoam.Symbol.OnOwnSkeleton

/-!
# Values lie in the spaces of arrow diagrams on their skeleta

A series inserted in a frame is, degree by degree, an arrow diagram on the skeleton of the
frame, so the value of a valid foam diagram is a sequence of arrow diagrams on its skeleton.

## Main results

* `WFoamB.ArrowSpace.fillSeries_mem_part`, `WFoamB.ArrowSpace.value_mem_part`.
-/

namespace WFoamB

open Diagram

namespace StrandDiagram

theorem wenFree_fillIn {n : ℕ} {F : Diagram Unit} (hw : F.WenFree) (D : StrandDiagram n) :
    (D.fillIn F).WenFree := by
  unfold Diagram.WenFree fillIn at *
  rw [Diagram.marks_reword']
  intro h
  obtain ⟨z, hz, hzw⟩ := List.mem_flatMap.1 h
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change Mark.wen ∈ (if h : i < n then _ else []) at hzw
    split_ifs at hzw with hi
    · obtain ⟨e, -, he⟩ := List.mem_map.1 hzw
      exact endMark_ne_wen e he
    · cases hzw
  · cases hzw
  · exact hw hz

end StrandDiagram

namespace Diagram

theorem wenFree_frameWith {n : ℕ} {σ : Type} {d : Diagram σ} (hw : d.WenFree)
    (ψ : Site → List (Fin n)) : (d.frameWith ψ).WenFree := by
  intro h
  unfold marks words frameWith at h
  simp only [strands_mk, loops_mk, List.map_map, List.mem_flatten, List.mem_append,
    List.mem_map, Function.comp_apply] at h
  have key : ∀ a : Site, Mark.wen ∈ siteWord ψ a → a = Sum.inl Mark.wen := by
    rintro (x | ε) ha
    · by_cases hx : x = Mark.wen
      · rw [hx]
      · simp only [siteWord, if_neg hx, List.mem_map] at ha
        obtain ⟨_, _, e⟩ := ha
        cases e
    · simp only [siteWord, List.mem_map] at ha
      obtain ⟨_, _, e⟩ := ha
      cases e
  obtain ⟨w, hw', hm⟩ := h
  rcases hw' with ⟨s, hs, rfl⟩ | ⟨v, hv, rfl⟩
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 hm
    obtain rfl := key a hm
    simp only [strandSites, List.mem_append, List.mem_cons, List.mem_map, Sum.inl.injEq,
      exists_eq_right, reduceCtorEq, false_or, List.not_mem_nil, or_false] at ha
    exact hw (List.mem_flatten.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), ha⟩)
  · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 hm
    obtain rfl := key a hm
    obtain ⟨x, hx, e⟩ := List.mem_map.1 ha
    cases e
    exact hw (List.mem_flatten.2 ⟨_, List.mem_append_right _ hv, hx⟩)

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] (o : Bool) {n : ℕ}

/-- An inserted series consists of arrow diagrams on the skeleton of the frame. -/
theorem fillSeries_mem_part {F : Diagram Unit} (hF : F.IsFrame n)
    (hw : o = false ∨ F.WenFree) {s : (foamSig o).Kind} (hs : IsOnSkeleton o s F)
    (X : Series K n) (m : ℕ) : fillSeries K o F X m ∈ part K o s m := by
  have h := GradedCompletion.component_mem (𝒜 := degreePart K n) m X
  rw [fillSeries]
  generalize GradedCompletion.component (degreePart K n) m X = y at h
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [fill_of K o hF, ← hD, ← StrandDiagram.chords_fillIn F D]
    refine (onPart_of_valid (StrandDiagram.valid_fillIn hF D)
      (hw.imp_right fun h => StrandDiagram.wenFree_fillIn h D)).mem_part ?_
    cases o <;> simpa only [IsOnSkeleton, StrandDiagram.skeleton_fillIn] using hs

/-- The value of a valid diagram consists of arrow diagrams on its skeleton. -/
theorem value_mem_part (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    (hw : o = false ∨ d.WenFree) {s : (foamSig o).Kind} (hs : IsOnSkeleton o s d.skeleton)
    (m : ℕ) : value K o X d m ∈ part K o s m := by
  classical
  refine fillSeries_mem_part o (IsLabelling.isFrame
    (hd.isLabelling_slotAt.map (Fintype.equivFin _)))
    (hw.imp_right fun h => Diagram.wenFree_frameWith h _) ?_ _ m
  have hsk : ∀ {τ : Type}, ((d.skeleton : Diagram Unit).skeleton : Diagram τ) = d.skeleton := by
    intro τ
    simp [Diagram.skeleton, List.map_map, List.filter_filter, Function.comp_def]
  cases o <;> simpa only [IsOnSkeleton, skeleton_frameWith, hsk] using hs

end ArrowSpace

end WFoamB
