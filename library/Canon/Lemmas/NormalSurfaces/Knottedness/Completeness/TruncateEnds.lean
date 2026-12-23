/-
The ends of the new edges of a truncation at one vertex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.VertexMove
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateChains
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TruncateStraight

/-!
# The vertices of a truncated opened stage

When no two fans follow one another, a vertex at the tail of a short edge of a new lake meets only
one new lake, or two whose bridges follow one another along their edge. So the disc round it
meets the long and short edges of the new lakes as told here, and at most two marked edges.

## Main results

* `PatternedComplex.IsOpenedStage.vertexLow_across_side` and its three companions: how often the
  disc round the tail of a short or long edge meets each.
* `PatternedComplex.IsOpenedStage.boundaryMate_side_eq_iff`: the mate of a long edge.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles SteadyLinks

variable {C : PatternedComplex}

/-- The vertex may be named by any of its tails. -/
theorem vertexLow_congr_left {x y : Fin C.size} (h : C.vertexSetoid x y) (d : Fin C.size) :
    vertexLow x d = vertexLow y d := by
  classical
  exact if_congr ⟨fun h' => Setoid.trans' _ (Setoid.symm' _ h) h', fun h' => Setoid.trans' _ h h'⟩
    rfl rfl

variable {E : Fin C.size → Bool}

namespace IsTruncatable

variable (hE : C.IsTruncatable E)
include hE

/-- A short edge starts at the tail of its bridge. -/
theorem vertexSetoid_old_across (e : {d // E d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv E (.old e.1)) (truncEquiv E (.across e)) :=
  Relation.EqvGen.rel _ _ (Or.inl (by
    rw [truncateSeamed_rot]
    simp only [truncFlip, dif_pos e.2, truncNext]
    rfl))

/-- A short edge seen from the old lake starts at the other new corner. -/
theorem vertexSetoid_old_rot_back (e : {d // E d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv E (.old (C.rot e.1)))
      (truncEquiv E (.back e)) :=
  Relation.EqvGen.rel _ _ (Or.inl (hE.rot_old_rot e.2).symm)

/-- The long edge after a short one starts where that ends. -/
theorem vertexSetoid_back_side (e : {d // E d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv E (.back e))
      (truncEquiv E (.side ⟨C.flip e.1, (hE.flip e.1).trans e.2⟩)) :=
  Relation.EqvGen.rel _ _ (Or.inl (by
    rw [truncateSeamed_rot]
    rfl))

/-- A long edge starts where the short one before it ends. -/
theorem vertexSetoid_back_flip_side {e h : {d // E d = true}} (he : e.1 = C.flip h.1) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv E (.back e)) (truncEquiv E (.side h)) := by
  have := hE.vertexSetoid_back_side e
  rwa [show (⟨C.flip e.1, (hE.flip e.1).trans e.2⟩ : {d // E d = true}) = h from
    Subtype.ext (by simp only [he, C.flip_flip])] at this

/-- The other dart of a short edge in the boundary. -/
theorem boundaryMate_across {e : {d // E d = true}} (hk : C.kind (C.rot (C.rot e.1)) = .lake) :
    (C.truncateSeamed hE).boundaryMate (truncEquiv E (.across e)) = truncEquiv E (.back e) := by
  have h₁ : (C.truncateSeamed hE).kind (truncEquiv E (.across e)) ≠ .glued := by
    simp [truncateSeamed_kind, truncKind]
  have h₂ : (C.truncateSeamed hE).kind (truncEquiv E (.back e)) ≠ .glued := by
    simp [truncateSeamed_kind, truncKind, hk]
  have hc : circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
      (truncEquiv E (.across e)) (truncEquiv E (.back e)) := by
    have := circleSetoid_left (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
      (truncEquiv E (.across e))
    rwa [truncateSeamed_flip] at this
  rcases eq_or_eq_boundaryMate h₁ h₂ hc with h | h
  · exact absurd ((truncEquiv E).injective h) (by simp)
  · exact h.symm

end IsTruncatable

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)
include hC hE

/-- The short edges are marked. -/
theorem mark_truncateSeamed_across (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).mark (truncEquiv _ (.across e)) = true := by
  simp [truncateSeamed_mark, truncSeamMark, hC.kind_third e.1 e.2]

/-- The mate of a short edge. -/
theorem boundaryMate_truncEquiv_across (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e)) = truncEquiv _ (.back e) :=
  hE.boundaryMate_across (hC.kind_third e.1 e.2)

/-- The mate of a short edge is no long one. -/
theorem boundaryMate_across_ne_side (e h : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.across e)) ≠ truncEquiv _ (.side h) := by
  rw [hC.boundaryMate_truncEquiv_across hE e]
  exact fun h' => absurd ((truncEquiv _).injective h') (by simp)

/-- The mate of a long edge is no short one. -/
theorem boundaryMate_side_ne_across (h e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.side h)) ≠ truncEquiv _ (.across e) := by
  intro hm
  have h₁ := mark_boundaryMate (C := C.truncateSeamed hE) (truncEquiv _ (.side h))
  rw [hm, hC.mark_truncateSeamed_across hE e, truncateSeamed_mark] at h₁
  simp [truncSeamMark] at h₁

/-- **The mate of a long edge** is long exactly when the bridge behind is opened. -/
theorem boundaryMate_side_eq_iff (h k : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (truncEquiv _ (.side h)) = truncEquiv _ (.side k) ↔
      k.1 = C.glue h.1 := by
  have h₁ : (C.truncateSeamed hE).kind (truncEquiv _ (.side h)) ≠ .glued := by
    simp [truncateSeamed_kind, truncKind]
  have hc₁ : circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
      (truncEquiv _ (.side h)) (truncEquiv _ (.old (C.glue h.1))) := by
    have := circleSetoid_left (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue
      (truncEquiv _ (.side h))
    have h' := Setoid.trans' _ this (circleSetoid_right _ _ _)
    rwa [truncateSeamed_flip, show truncFlip (TruncDart.side h) = .old h.1 from rfl,
      truncateSeamed_glue] at h'
  have hc₂ := Setoid.trans' _ hc₁ (circleSetoid_left (C.truncateSeamed hE).flip
    (C.truncateSeamed hE).glue _)
  rw [truncateSeamed_flip] at hc₂
  by_cases hg : C.openBridge (C.glue h.1) = true
  · simp only [truncFlip, dif_pos hg] at hc₂
    rcases eq_or_eq_boundaryMate h₁
      (by simp [truncateSeamed_kind, truncKind]) hc₂ with e | e
    · have e' := congrArg Subtype.val (TruncDart.side.inj ((truncEquiv _).injective e))
      exact absurd e' ((C.glue_ne_iff h.1).2 (hE.kind _ h.2))
    · rw [← e]
      exact ⟨fun e' =>
          (congrArg Subtype.val (TruncDart.side.inj ((truncEquiv _).injective e'))).symm,
        fun e' => congrArg _ (congrArg TruncDart.side (Subtype.ext e'.symm))⟩
  · refine iff_of_false (fun e => ?_) fun e => hg (e ▸ k.2)
    have hl : C.kind (C.flip (C.glue h.1)) = .lake :=
      (hC.openBridge_glue_or hE h.2).resolve_left hg
    simp only [truncFlip, dif_neg hg] at hc₂
    rcases eq_or_eq_boundaryMate h₁
      (by simp [truncateSeamed_kind, truncKind, hl]) hc₂ with e' | e'
    · exact absurd ((truncEquiv _).injective e') (by simp)
    · exact absurd ((truncEquiv _).injective (e.symm.trans e'.symm)) (by simp)

variable (hend : ∀ d, C.openBridge (C.glue d) = true → C.kind (C.flip d) ≠ .glued →
  C.kind (C.rot (C.rot d)) ≠ .glued ∧ C.kind (C.rot (C.next d)) ≠ .glued)
include hend

/-- **Two bridges do not start at one new vertex.** -/
theorem vertexSetoid_across_iff (e h : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.across e)) (truncEquiv _ (.across h)) ↔
      h = e := by
  refine ⟨fun hv => ?_, fun he => he ▸ Setoid.refl' _ _⟩
  have hv' := Setoid.trans' _ (hE.vertexSetoid_old_across e)
    (Setoid.trans' _ hv (Setoid.symm' _ (hE.vertexSetoid_old_across h)))
  rcases hC.eq_or_eq_of_vertexSetoid_old hE (hE.kind _ e.2) (hE.isSingle_old e.2)
    (hE.kind _ h.2) hv' with he | he
  · exact Subtype.ext he
  exfalso
  by_cases hg : C.openBridge (C.glue e.1) = true
  · refine hE.rot_false ((hE.flip (C.glue e.1)).trans hg) ?_
    rw [← C.next_flip (C.flip (C.glue e.1)), C.flip_flip, ← he]
    exact h.2
  · have hl : C.kind (C.flip (C.glue e.1)) = .lake :=
      (hC.openBridge_glue_or hE e.2).resolve_left hg
    have := (hend (C.glue e.1) (by rw [C.glue_glue]; exact e.2) (by rw [hl]; decide)).2
    rw [← he] at this
    exact this (hE.kind_rot_of_mem h.2)

/-- **Two bridges do not end at one new vertex.** -/
theorem vertexSetoid_back_iff (e h : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.back e)) (truncEquiv _ (.back h)) ↔
      h = e := by
  refine ⟨fun hv => ?_, fun he => he ▸ Setoid.refl' _ _⟩
  have hv' := Setoid.trans' _ (hE.vertexSetoid_old_rot_back e)
    (Setoid.trans' _ hv (Setoid.symm' _ (hE.vertexSetoid_old_rot_back h)))
  rcases hC.eq_or_eq_of_vertexSetoid_old hE (hE.kind_rot_of_mem e.2) (hE.isSingle_old_rot e.2)
    (hE.kind_rot_of_mem h.2) hv' with he | he
  · exact Subtype.ext (C.rot.injective he)
  exfalso
  have hf : C.openBridge (C.flip e.1) = true := (hE.flip _).trans e.2
  have hg : C.rot h.1 = C.glue (C.flip e.1) := by
    rw [he, ← C.next_flip e.1, next_apply, next_apply]
    exact C.next_glue_next _ (hE.kind _ hf)
  have hn : ¬ C.openBridge (C.glue (C.flip e.1)) = true := hg ▸ hE.rot_false h.2
  have hl : C.kind (C.flip (C.glue (C.flip e.1))) = .lake :=
    (hC.openBridge_glue_or hE hf).resolve_left hn
  have := (hend (C.glue (C.flip e.1)) (by rw [C.glue_glue]; exact hf) (by rw [hl]; decide)).1
  rw [← hg, C.rot_rot_rot] at this
  exact this (hE.kind _ h.2)

omit hend in
/-- **A bridge starts where the one before it ends.** -/
theorem vertexSetoid_across_back_iff (e h : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.across e)) (truncEquiv _ (.back h)) ↔
      h.1 = C.flip (C.glue e.1) := by
  have hn : C.next (C.glue e.1) = C.rot (C.flip (C.glue e.1)) := by
    rw [← C.next_flip (C.flip (C.glue e.1)), C.flip_flip]
  refine ⟨fun hv => ?_, fun he => ?_⟩
  · have hv' := Setoid.trans' _ (hE.vertexSetoid_old_across e)
      (Setoid.trans' _ hv (Setoid.symm' _ (hE.vertexSetoid_old_rot_back h)))
    rcases hC.eq_or_eq_of_vertexSetoid_old hE (hE.kind _ e.2) (hE.isSingle_old e.2)
      (hE.kind_rot_of_mem h.2) hv' with he | he
    · exact absurd (he ▸ e.2) (hE.rot_false h.2)
    · exact C.rot.injective (he.trans hn)
  · refine Setoid.trans' _ (Setoid.symm' _ (hE.vertexSetoid_old_across e))
      (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨?_, ?_⟩))
        (hE.vertexSetoid_old_rot_back h))
    · rw [truncateSeamed_kind]
      exact hE.kind _ e.2
    · rw [hE.next_glue_old (hE.kind _ e.2), hn, he]

/-- The disc at the tail of a short edge on the long edges. -/
theorem vertexLow_across_side (e h : {d // C.openBridge d = true}) :
    vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.across e)) (truncEquiv _ (.side h)) +
        vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.across e))
          ((C.truncateSeamed hE).next (truncEquiv _ (.side h))) =
      (if h.1 = C.glue e.1 then 1 else 0) + if h.1 = e.1 then 1 else 0 := by
  classical
  have hb := hE.vertexSetoid_back_flip_side (e := ⟨C.flip h.1, (hE.flip h.1).trans h.2⟩) rfl
  rw [hE.next_side]
  refine congrArg₂ (· + ·) ((vertexLow_congr _ hb).symm.trans (if_congr ?_ rfl rfl))
    (if_congr ?_ rfl rfl)
  · exact (hC.vertexSetoid_across_back_iff hE _ _).trans (C.flip.injective.eq_iff)
  · exact (hC.vertexSetoid_across_iff hE hend _ _).trans Subtype.ext_iff

/-- The disc at the tail of a short edge on the short edges. -/
theorem vertexLow_across_across (e h : {d // C.openBridge d = true}) :
    vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.across e)) (truncEquiv _ (.across h)) +
        vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.across e))
          ((C.truncateSeamed hE).next (truncEquiv _ (.across h))) =
      (if h.1 = e.1 then 1 else 0) + if h.1 = C.flip (C.glue e.1) then 1 else 0 := by
  classical
  rw [hE.next_across]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl)
    ((vertexLow_congr _ (hE.vertexSetoid_back_side h)).symm.trans (if_congr ?_ rfl rfl))
  · exact (hC.vertexSetoid_across_iff hE hend _ _).trans Subtype.ext_iff
  · exact hC.vertexSetoid_across_back_iff hE _ _

/-- The disc at the tail of a long edge on the long edges. -/
theorem vertexLow_side_side (u h : {d // C.openBridge d = true}) :
    vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.side u)) (truncEquiv _ (.side h)) +
        vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.side u))
          ((C.truncateSeamed hE).next (truncEquiv _ (.side h))) =
      (if h.1 = u.1 then 1 else 0) + if h.1 = C.glue u.1 then 1 else 0 := by
  classical
  set e : {d // C.openBridge d = true} := ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩
  have hb := hE.vertexSetoid_back_flip_side (e := ⟨C.flip h.1, (hE.flip h.1).trans h.2⟩) rfl
  have hx := Setoid.symm' _ (hE.vertexSetoid_back_flip_side (e := e) (h := u) rfl)
  rw [hE.next_side]
  refine congrArg₂ (· + ·)
    ((vertexLow_congr_left hx _).trans ((vertexLow_congr _ hb).symm.trans (if_congr ?_ rfl rfl)))
    ((vertexLow_congr_left hx _).trans (if_congr ?_ rfl rfl))
  · exact ((hC.vertexSetoid_back_iff hE hend _ _).trans Subtype.ext_iff).trans
      C.flip.injective.eq_iff
  · refine ⟨fun hv => ?_, fun he => Setoid.symm' _ ((hC.vertexSetoid_across_back_iff hE _ _).2 ?_)⟩
    · have := (hC.vertexSetoid_across_back_iff hE _ _).1 (Setoid.symm' _ hv)
      rw [← C.glue_glue h.1, ← C.flip.injective this]
    · show C.flip u.1 = _
      rw [he, C.glue_glue]

/-- The disc at the tail of a long edge on the short edges. -/
theorem vertexLow_side_across (u h : {d // C.openBridge d = true}) :
    vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.side u)) (truncEquiv _ (.across h)) +
        vertexLow (C := C.truncateSeamed hE) (truncEquiv _ (.side u))
          ((C.truncateSeamed hE).next (truncEquiv _ (.across h))) =
      (if h.1 = C.glue u.1 then 1 else 0) + if h.1 = C.flip u.1 then 1 else 0 := by
  classical
  set e : {d // C.openBridge d = true} := ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩
  have hx := Setoid.symm' _ (hE.vertexSetoid_back_flip_side (e := e) (h := u) rfl)
  rw [hE.next_across]
  refine congrArg₂ (· + ·) ((vertexLow_congr_left hx _).trans (if_congr ?_ rfl rfl))
    ((vertexLow_congr_left hx _).trans ((vertexLow_congr _ (hE.vertexSetoid_back_side h)).symm.trans
      (if_congr ?_ rfl rfl)))
  · refine ⟨fun hv => ?_, fun he => Setoid.symm' _ ((hC.vertexSetoid_across_back_iff hE _ _).2 ?_)⟩
    · have := (hC.vertexSetoid_across_back_iff hE _ _).1 (Setoid.symm' _ hv)
      rw [← C.glue_glue h.1, ← C.flip.injective this]
    · show C.flip u.1 = _
      rw [he, C.glue_glue]
  · exact (hC.vertexSetoid_back_iff hE hend _ _).trans Subtype.ext_iff

omit hend in
/-- The marks at the tail of a short edge: at most two, one of them the edge. -/
theorem exists_marks_across (e : {d // C.openBridge d = true}) :
    ∃ m, ∀ d, (C.truncateSeamed hE).mark d = true → (C.truncateSeamed hE).kind d = .lake →
      (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.across e)) d →
      d = truncEquiv _ (.across e) ∨ d = m := by
  refine ⟨(C.truncateSeamed hE).rot (truncEquiv _ (.old (C.next (C.glue e.1)))),
    fun d hd _ hv => ?_⟩
  have h := hC.eq_or_eq_of_mark_old hE (hE.kind _ e.2) (hE.isSingle_old e.2) hd
    (Setoid.trans' _ (hE.vertexSetoid_old_across e) hv)
  rw [show (C.truncateSeamed hE).rot (truncEquiv _ (.old e.1)) = truncEquiv _ (.across e) by
    rw [truncateSeamed_rot]; simp only [truncFlip, dif_pos e.2, truncNext]; rfl] at h
  exact h

omit hend in
/-- The marks at the tail of a long edge: at most two, one of them the short edge that ends
there. -/
theorem exists_marks_side (u : {d // C.openBridge d = true}) :
    ∃ m, ∀ d, (C.truncateSeamed hE).mark d = true → (C.truncateSeamed hE).kind d = .lake →
      (C.truncateSeamed hE).vertexSetoid (truncEquiv _ (.side u)) d →
      d = truncEquiv _ (.back ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩) ∨ d = m := by
  set e : {d // C.openBridge d = true} := ⟨C.flip u.1, (hE.flip u.1).trans u.2⟩
  refine ⟨(C.truncateSeamed hE).rot (truncEquiv _ (.old (C.next (C.glue (C.rot e.1))))),
    fun d hd _ hv => ?_⟩
  have h := hC.eq_or_eq_of_mark_old hE (hE.kind_rot_of_mem e.2) (hE.isSingle_old_rot e.2) hd
    (Setoid.trans' _ (Setoid.trans' _ (hE.vertexSetoid_old_rot_back e)
      (hE.vertexSetoid_back_flip_side (e := e) (h := u) rfl)) hv)
  rw [hE.rot_old_rot e.2] at h
  exact h

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
