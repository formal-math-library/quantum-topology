/-
The turns and sectors of the marks of a truncated opened complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Forms
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Sectors
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.TruncateFace

/-!
# Sectors of marks after truncation

A seam is a piece of the line of marks through the vertex whose corner it cuts off. So round a new
vertex at a seam there are two marks, and round an old vertex the sectors are the old ones.

## Main definitions

* `PatternedComplex.slideDart`, `PatternedComplex.slidePre`, `PatternedComplex.slidePost`: the old
  crossing of a mark for a new one, with the potentials before and after it.

## Main results

* `PatternedComplex.IsOpenedStage.eq_of_sector_seam`: a vertex at a seam has two marks.
* `PatternedComplex.IsOpenedStage.sector_old`: the sectors between old marks are old.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A mark two turns on, with none between. -/
theorem sector_of_turn_turn {x y : Fin C.size} (hx : C.mark x = true) (hy : C.mark y = true)
    (h₁ : C.mark (C.turn x) = false) (h₂ : C.turn (C.turn x) = y) : C.Sector x y :=
  ⟨hx, hy, 2, by omega, by rw [pow_two, Perm.mul_apply, h₂], fun i hi hi' => by
    obtain rfl : i = 1 := by omega
    rwa [pow_one]⟩

/-- The old crossing of the marks for a marked dart of the truncated complex: for a seam that of
the mark at the end of its fan. -/
noncomputable def slideDart : C.TruncDart C.openBridge → Fin C.size
  | .old x => x
  | .side e => e.1
  | .back e => C.rot (C.rot (C.chainLast e.1))
  | .across e => C.boundaryMate (C.rot (C.rot (C.chainLast e.1)))

/-- The potential from a marked dart of the truncated complex to its old crossing. -/
noncomputable def slidePre : C.TruncDart C.openBridge → C.FacePi
  | .old _ => 1
  | .side _ => 1
  | .back e =>
    C.faceCorner (C.rot (C.rot e.1)) * (C.faceCorner (C.rot (C.rot (C.chainLast e.1))))⁻¹
  | .across e => fanSide e.1 * (C.faceCorner (C.chainLast e.1))⁻¹

/-- The potential from the old crossing to the marked dart of the truncated complex. -/
noncomputable def slidePost : C.TruncDart C.openBridge → C.FacePi
  | .old _ => 1
  | .side _ => 1
  | .back e => C.faceCorner (C.chainLast e.1) * (fanSide e.1)⁻¹
  | .across e =>
    C.faceCorner (C.rot (C.rot (C.chainLast e.1))) * (C.faceCorner (C.rot (C.rot e.1)))⁻¹

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge) (hF : C.HasSeparateFans)
include hC

/-- The glued dart and the mark at the end of a fan. -/
theorem end_of_openBridge {e : Fin C.size} (he : C.openBridge e = true) :
    C.kind (C.chainLast e) ≠ .glued ∧ C.kind (C.flip (C.chainLast e)) = .glued ∧
      C.openBridge (C.glue (C.flip (C.chainLast e))) = true ∧
        C.mark (C.chainLast e) = false := by
  have h := hC.openBridge_glue_flip_chainLast he
  have hf := (C.kind_glue _).symm.trans (kind_of_openBridge h)
  exact ⟨kind_chainLast (hC.openBridge_iff_reaches.1 he).2.2, hf, h, hC.mark_eq_false_of_flip hf⟩

include hF

/-- The marks go on before the end of a fan. -/
theorem mark_rot_rot_chainLast {e : Fin C.size} (he : C.openBridge e = true) :
    C.mark (C.rot (C.rot (C.chainLast e))) = true := by
  obtain ⟨hz, hf, hb, -⟩ := hC.end_of_openBridge he
  set z := C.chainLast e
  have hd := (hF _ hb (by rwa [C.flip_flip])).2
  rw [C.next_flip] at hd
  have hr : C.kind (C.rot z) = .glued := (kind_rot z).trans hf
  have hn : C.next (C.glue (C.rot z)) = C.glue (C.flip z) := by
    have := C.next_glue_next _ hf
    rwa [C.flip_flip] at this
  have hm := hC.mark_across (C.rot z) hr
  rw [hn] at hm
  have ht : C.seamValue (C.glue (C.flip z)) = true := by
    simp [seamValue, kind_rot, (hC.openBridge_iff_reaches.1 hb).2.1]
  rw [ht] at hm
  simpa [seamValue, C.rot_rot_rot, hz, hd] using hm.symm

/-- The marks go on after the far end of a fan. -/
theorem mark_next_chainLast {e : Fin C.size} (he : C.openBridge e = true) :
    C.mark (C.next (C.chainLast e)) = true := by
  obtain ⟨hz, hf, hb, -⟩ := hC.end_of_openBridge he
  set z := C.chainLast e
  have hd := (hF _ hb (by rwa [C.flip_flip])).1
  have hm := hC.mark_across (C.flip z) hf
  have ht : C.seamValue (C.next (C.glue (C.flip z))) = true := by
    simp only [seamValue, Bool.or_eq_true, decide_eq_true_eq]
    refine Or.inl (Or.inr ?_)
    rw [next_apply, C.rot_rot_rot]
    exact (hC.openBridge_iff_reaches.1 hb).2.1
  rw [ht] at hm
  have hr : C.kind (C.rot (C.flip z)) ≠ .glued := by rw [kind_rot, C.flip_flip]; exact hz
  simp only [seamValue, hr, hd, decide_false, Bool.false_or] at hm
  rw [next_apply]
  exact hm.symm

/-- Beside a fan: the corner turns along it. -/
theorem turn_fan {g : Fin C.size} (hg : C.kind g = .glued)
    (hfan : C.openBridge g = true ∨ C.openBridge (C.glue g) = true) :
    C.kind (C.rot (C.rot g)) ≠ .glued ∧
      ¬ C.openBridge (C.glue (C.flip (C.rot (C.rot g)))) = true ∧
        C.mark (C.rot (C.rot g)) = false := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · by_cases hb : C.openBridge g = true
    · rw [hC.kind_third g hb]; decide
    · exact (hF g (hfan.resolve_left hb) fun h => hb (hC.openBridge_of_glued hg h
        (reachesBoundary_glue_iff.1
          (hC.openBridge_iff_reaches.1 (hfan.resolve_left hb)).2.2))).1
  · exact hC.not_isOnFan_rot_rot hF (d := g)
      (hfan.imp id Or.inl) (Or.inr (Or.inr h))
  · exact hC.mark_eq_false_of_flip (by rw [← kind_rot, C.rot_rot_rot, hg])

/-- Round a vertex from a fan to its end. -/
theorem exists_turn_fan {g : Fin C.size}
    (hfan : C.openBridge g = true ∨ C.openBridge (C.glue g) = true) :
    ∃ n, (C.turn ^ n) (C.rot (C.rot g)) = C.rot (C.rot (C.chainLast g)) ∧
      ∀ i < n, C.mark ((C.turn ^ i) (C.rot (C.rot g))) = false := by
  have hr : C.ReachesBoundary g := hC.reaches_of_isOnFan (hfan.imp id Or.inl)
  refine ReachesBoundary.induction (P := fun g => (C.kind g = .glued →
      C.openBridge g = true ∨ C.openBridge (C.glue g) = true) →
    ∃ n, (C.turn ^ n) (C.rot (C.rot g)) = C.rot (C.rot (C.chainLast g)) ∧
      ∀ i < n, C.mark ((C.turn ^ i) (C.rot (C.rot g))) = false) hr
    (fun z hz _ => ⟨0, by rw [pow_zero, Perm.one_apply, chainLast_of_ne hz], by simp⟩)
    (fun z hz hrz ih hzf => ?_) fun _ => hfan
  obtain ⟨hx, hn, hm⟩ := hC.turn_fan hF hz (hzf hz)
  obtain ⟨-, -, hturn⟩ := hC.turn_rot_rot hz hx hn
  obtain ⟨n, hn', hlt⟩ := ih fun hs => Or.inl (hC.openBridge_of_glued hs
    (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hz]) (reachesBoundary_edgeStep_iff.2 hrz))
  refine ⟨n + 1, ?_, fun i hi => ?_⟩
  · rw [pow_succ, Perm.mul_apply, hturn, hn', chainLast_edgeStep hz hrz]
  · rcases i with _ | i
    · simpa using hm
    · rw [pow_succ, Perm.mul_apply, hturn]
      exact hlt i (by omega)

/-- **The vertex at the end of a fan** has the two marks beside it and no other. -/
theorem sectors_end {e : Fin C.size} (he : C.openBridge e = true) :
    C.Sector (C.rot (C.rot (C.chainLast e))) (C.next (C.boundaryMate (C.chainLast e))) ∧
      C.Sector (C.next (C.boundaryMate (C.chainLast e))) (C.rot (C.rot (C.chainLast e))) ∧
        C.rot (C.rot (C.chainLast e)) ≠ C.next (C.boundaryMate (C.chainLast e)) ∧
          C.turn (C.rot (C.rot (C.chainLast e))) = C.chainLast e := by
  obtain ⟨hz, hzf, hzb, hzm⟩ := hC.end_of_openBridge he
  have hm : C.chainLast (C.flip e) = C.boundaryMate (C.chainLast e) := by
    rw [← hC.chainLast_glue_eq_flip he, chainLast_glue (kind_of_openBridge he)
      (hC.openBridge_iff_reaches.1 he).2.2]
  have hy := hC.mark_rot_rot_chainLast hF he
  have ht := hC.mark_next_chainLast hF (hC.openBridge_flip he)
  obtain ⟨hmk, hmf, hmb, -⟩ := hC.end_of_openBridge (hC.openBridge_flip he)
  rw [hm] at ht hmk hmf hmb
  set z := C.chainLast e with hz'
  have h₁ : C.turn (C.rot (C.rot z)) = z := by
    rw [turn_apply, hC.boundaryMate_of_mark hy, C.next_flip, C.rot_rot_rot]
  refine ⟨sector_of_turn_turn hy ht (by rwa [h₁]) (by rw [h₁, turn_apply]), ?_, ?_, h₁⟩
  · have h₂ : C.turn (C.next (C.boundaryMate z)) =
        C.rot (C.rot (C.flip (C.boundaryMate z))) := by
      rw [turn_apply, hC.boundaryMate_of_mark ht, C.next_flip, next_apply]
    obtain ⟨n, hn, hlt⟩ := hC.exists_turn_fan hF (Or.inr hmb)
    have hlast : C.chainLast (C.flip (C.boundaryMate z)) = z := by
      rw [← boundaryMate_eq_chainLast hmk, boundaryMate_boundaryMate]
    rw [hlast] at hn
    refine ⟨ht, hy, n + 1, by omega, by rw [pow_succ, Perm.mul_apply, h₂, hn], fun i hi hi' => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ, Perm.mul_apply, h₂]
    exact hlt j (by omega)
  · intro h
    refine hC.not_isOnFan_rot_rot hF (d := C.flip (C.boundaryMate z)) (Or.inr (Or.inl hmb)) ?_
    rw [next_apply] at h
    rw [← h, C.rot_rot_rot]
    exact Or.inr (Or.inr hzb)

include hE
omit hF

/-- The turn after a seam seen from the third region. -/
theorem turn_back (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).turn (seamDart hE (.back e)) =
      seamDart hE (.side ⟨C.flip e.1, (hE.flip _).trans e.2⟩) := by
  rw [turn_apply, hC.boundaryMate_back hE, seamDart_next]
  rfl

/-- The turn after a seam seen from the new lake. -/
theorem turn_across (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).turn (seamDart hE (.across e)) =
      seamDart hE (.old (C.rot (C.rot e.1))) := by
  rw [turn_apply, hC.boundaryMate_across hE, seamDart_next]
  rfl

include hF

/-- The turn after a dart in a new lake. -/
theorem turn_side_last {g : {d // C.openBridge d = true}}
    (hb : ¬ C.openBridge (C.glue g.1) = true) :
    (C.truncateSeamed hE).turn (seamDart hE (.side g)) =
      seamDart hE (.old (C.next (C.edgeStep g.1))) := by
  rw [turn_apply, hC.boundaryMate_side_last hE hb, seamDart_next, truncNext, dif_neg]
  rw [edgeStep_apply, C.next_flip]
  exact fun h => hC.not_isOnFan_rot_rot hF
    (Or.inr (Or.inl (show C.openBridge (C.glue (C.glue g.1)) = true by
      rw [C.glue_glue]; exact g.2))) (Or.inl h)

omit hF in
/-- The turn after a dart of a third region beside a fan. -/
theorem turn_old_fan {g : Fin C.size} (hg : C.kind g = .glued)
    (hx : C.kind (C.rot (C.rot g)) ≠ .glued)
    (hn : ¬ C.openBridge (C.glue (C.flip (C.rot (C.rot g)))) = true) :
    (C.truncateSeamed hE).turn (seamDart hE (.old (C.rot (C.rot g)))) =
      seamDart hE (if h : C.openBridge (C.edgeStep g) = true then .back ⟨_, h⟩
        else .old (C.rot (C.rot (C.edgeStep g)))) := by
  obtain ⟨-, hm, hturn⟩ := hC.turn_rot_rot hg hx hn
  rw [turn_apply] at hturn
  rw [turn_apply, hC.boundaryMate_seamDart_old hE hx hn, seamDart_next]
  congr 1
  simp only [truncNext]
  have e : C.rot (C.next (C.boundaryMate (C.rot (C.rot g)))) = C.edgeStep g := by
    rw [hturn, C.rot_rot_rot]
  by_cases h : C.openBridge (C.edgeStep g) = true
  · rw [dif_pos h, dif_pos (by rw [e]; exact h)]
    exact congrArg TruncDart.back (Subtype.ext e)
  · rw [dif_neg h, dif_neg (by rw [e]; exact h), hturn]

omit hF in
/-- The mate of a marked dart after truncation is the flipped one. -/
theorem boundaryMate_seamDart {u : C.TruncDart C.openBridge} (h : truncSeamMark u = true) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE u) = seamDart hE (truncFlip u) ∧
      slideDart (truncFlip u) = C.boundaryMate (slideDart u) ∧
        slidePre (truncFlip u) = (slidePost u)⁻¹ ∧ slidePost (truncFlip u) = (slidePre u)⁻¹ := by
  rcases u with x | e | e | e
  · have hm : C.mark x = true := h
    obtain ⟨h₁, h₂⟩ := hC.marksOnSeams x hm
    have hb : ¬ C.openBridge x = true := fun hb => by simp [kind_of_openBridge hb] at h₁
    rw [boundaryMate_truncate_old hE (by simp [h₁]) (by simp [h₂])]
    simp [truncFlip, hb, slideDart, slidePre, slidePost, hC.boundaryMate_of_mark hm]
  · simp [truncSeamMark] at h
  · refine ⟨hC.boundaryMate_across hE e, ?_, ?_, ?_⟩
    · simp [truncFlip, slideDart, boundaryMate_boundaryMate]
    · simp [truncFlip, slidePre, slidePost]
    · simp [truncFlip, slidePre, slidePost]
  · refine ⟨hC.boundaryMate_back hE e, ?_, ?_, ?_⟩
    · simp [truncFlip, slideDart]
    · simp [truncFlip, slidePre, slidePost]
    · simp [truncFlip, slidePre, slidePost]

omit hF in
/-- Seams are marked. -/
theorem mark_seam (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).mark (seamDart hE (.back e)) = true ∧
      (C.truncateSeamed hE).mark (seamDart hE (.across e)) = true := by
  simp [seamDart_mark, truncSeamMark, hC.kind_third _ e.2]

include hF

/-- The mark after a seam seen from the third region. -/
theorem sector_back {e : {d // C.openBridge d = true}} {v : Fin (C.truncateSeamed hE).size}
    (h : (C.truncateSeamed hE).Sector (seamDart hE (.back e)) v) :
    (∃ hg : C.openBridge (C.glue (C.flip e.1)) = true, v = seamDart hE (.across ⟨_, hg⟩)) ∨
      (¬ C.openBridge (C.glue (C.flip e.1)) = true ∧
        v = seamDart hE (.old (C.next (C.edgeStep (C.flip e.1))))) := by
  have h₁ := hC.turn_back hE e
  have hm₁ : (C.truncateSeamed hE).mark ((C.truncateSeamed hE).turn (seamDart hE (.back e))) =
      false := by rw [h₁, seamDart_mark]; rfl
  by_cases hg : C.openBridge (C.glue (C.flip e.1)) = true
  · refine Or.inl ⟨hg, h.unique (sector_of_turn_turn h.1 (hC.mark_seam hE _).2 hm₁ ?_)⟩
    rw [h₁, turn_apply, hC.boundaryMate_side hE hg, seamDart_next]
    rfl
  · refine Or.inr ⟨hg, h.unique (sector_of_turn_turn h.1 ?_ hm₁ ?_)⟩
    · rw [seamDart_mark]
      have hk : C.kind (C.edgeStep (C.flip e.1)) ≠ .glued := fun hk => hg
        (hC.openBridge_of_glued
          ((C.kind_glue _).trans (kind_of_openBridge (hC.openBridge_flip e.2)))
          hk (reachesBoundary_glue (hC.openBridge_iff_reaches.1 (hC.openBridge_flip e.2)).2.2))
      have := hC.mark_next_chainLast hF (hC.openBridge_flip e.2)
      rwa [← chainLast_edgeStep (kind_of_openBridge (hC.openBridge_flip e.2))
        (hC.openBridge_iff_reaches.1 (hC.openBridge_flip e.2)).2.2, chainLast_of_ne hk] at this
    · rw [h₁, hC.turn_side_last hE hF (g := ⟨C.flip e.1, (hE.flip _).trans e.2⟩) hg]

/-- The mark after a seam seen from the new lake. -/
theorem sector_across {e : {d // C.openBridge d = true}} {v : Fin (C.truncateSeamed hE).size}
    (h : (C.truncateSeamed hE).Sector (seamDart hE (.across e)) v) :
    (∃ hs : C.openBridge (C.edgeStep e.1) = true, v = seamDart hE (.back ⟨_, hs⟩)) ∨
      (¬ C.openBridge (C.edgeStep e.1) = true ∧ C.chainLast e.1 = C.edgeStep e.1 ∧
        v = seamDart hE (.old (C.rot (C.rot (C.edgeStep e.1))))) := by
  obtain ⟨hk, hn, hm⟩ := hC.turn_fan hF (kind_of_openBridge e.2) (Or.inl e.2)
  have h₁ := hC.turn_across hE e
  have hm₁ : (C.truncateSeamed hE).mark ((C.truncateSeamed hE).turn (seamDart hE (.across e))) =
      false := by rw [h₁, seamDart_mark]; exact hm
  have h₂ := hC.turn_old_fan hE (kind_of_openBridge e.2) hk hn
  by_cases hs : C.openBridge (C.edgeStep e.1) = true
  · refine Or.inl ⟨hs, h.unique (sector_of_turn_turn h.1 (hC.mark_seam hE _).1 hm₁ ?_)⟩
    rw [h₁, h₂, dif_pos hs]
  · have hr := (hC.openBridge_iff_reaches.1 e.2).2.2
    have hlast : C.chainLast e.1 = C.edgeStep e.1 := by
      rw [← chainLast_edgeStep (kind_of_openBridge e.2) hr]
      refine chainLast_of_ne fun hk' => hs (hC.openBridge_of_glued hk' ?_
        (reachesBoundary_edgeStep_iff.2 hr))
      rw [edgeStep_apply, C.flip_flip, C.kind_glue, kind_of_openBridge e.2]
    refine Or.inr ⟨hs, hlast, h.unique (sector_of_turn_turn h.1 ?_ hm₁ ?_)⟩
    · rw [seamDart_mark, ← hlast]
      exact hC.mark_rot_rot_chainLast hF e.2
    · rw [h₁, h₂, dif_neg hs]

/-- **A vertex at a seam has two marks.** -/
theorem eq_of_sector_seam {u : C.TruncDart C.openBridge} (hu : ∀ x, u ≠ .old x)
    {v w : Fin (C.truncateSeamed hE).size} (h₁ : (C.truncateSeamed hE).Sector (seamDart hE u) v)
    (h₂ : (C.truncateSeamed hE).Sector v w) : w = seamDart hE u := by
  rcases u with x | e | e | e
  · exact absurd rfl (hu x)
  · simpa [seamDart_mark, truncSeamMark] using h₁.1
  · rcases hC.sector_across hE hF h₁ with ⟨hs, rfl⟩ | ⟨hs, hlast, rfl⟩
    · rcases hC.sector_back hE hF h₂ with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
      · refine congrArg (fun d => seamDart hE (.across d)) (Subtype.ext ?_)
        show C.glue (C.flip (C.edgeStep e.1)) = e.1
        rw [edgeStep_apply, C.flip_flip, C.glue_glue]
      · refine absurd ?_ hg
        show C.openBridge (C.glue (C.flip (C.edgeStep e.1))) = true
        rw [edgeStep_apply, C.flip_flip, C.glue_glue]
        exact e.2
    · refine h₂.unique ?_
      set z := C.edgeStep e.1 with hz
      obtain ⟨hk, hf, -, hzm⟩ := hC.end_of_openBridge e.2
      rw [hlast] at hk hf hzm
      have hm := hC.mark_rot_rot_chainLast hF e.2
      rw [hlast] at hm
      have hback : C.glue (C.flip z) = e.1 := by rw [hz, edgeStep_apply, C.flip_flip, C.glue_glue]
      have hfan : C.IsOnFan z := Or.inr (Or.inr (by rw [hback]; exact e.2))
      have ht : (C.truncateSeamed hE).turn (seamDart hE (.old (C.rot (C.rot z)))) =
          seamDart hE (.old z) := by
        rw [turn_apply, boundaryMate_truncate_old hE (by rw [(hC.marksOnSeams _ hm).1]; decide)
          (by rw [(hC.marksOnSeams _ hm).2]; decide), seamDart_next, truncNext, dif_neg]
        · rw [C.next_flip, C.rot_rot_rot]
        · rw [C.next_flip, C.rot_rot_rot]
          exact fun h => hC.not_isOnFan_rot hF hfan (Or.inl h)
      have hb : C.openBridge (C.glue (C.flip z)) = true := by rw [hback]; exact e.2
      refine sector_of_turn_turn h₂.1 (hC.mark_seam hE e).2
        (by rw [ht, seamDart_mark]; exact hzm) ?_
      rw [ht, turn_apply, hC.boundaryMate_seamDart_old_bridge hE hk hb, seamDart_next]
      exact congrArg (fun d => seamDart hE (.across d)) (Subtype.ext hback)
  · rcases hC.sector_back hE hF h₁ with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
    · have he : C.edgeStep (C.glue (C.flip e.1)) = e.1 := edgeStep_glue_flip e.1
      rcases hC.sector_across hE hF h₂ with ⟨hs, rfl⟩ | ⟨hs, -, rfl⟩
      · exact congrArg (fun d => seamDart hE (.back d)) (Subtype.ext he)
      · exact absurd (by rw [he]; exact e.2) hs
    · refine h₂.unique ?_
      have hef := hC.openBridge_flip e.2
      have hr := (hC.openBridge_iff_reaches.1 hef).2.2
      have hk : C.kind (C.glue (C.flip e.1)) = .glued :=
        (C.kind_glue _).trans (kind_of_openBridge hef)
      obtain ⟨hx, hn, hxm⟩ := hC.turn_fan hF hk
        (Or.inr (by rw [C.glue_glue]; exact hef))
      have hm : C.mark (C.next (C.edgeStep (C.flip e.1))) = true := by
        have := h₁.2.1
        rwa [seamDart_mark] at this
      rw [edgeStep_apply, C.next_flip] at hm
      have ht : (C.truncateSeamed hE).turn
            (seamDart hE (.old (C.next (C.edgeStep (C.flip e.1))))) =
          seamDart hE (.old (C.rot (C.rot (C.glue (C.flip e.1))))) := by
        rw [edgeStep_apply, C.next_flip, turn_apply,
          boundaryMate_truncate_old hE (by rw [(hC.marksOnSeams _ hm).1]; decide)
          (by rw [(hC.marksOnSeams _ hm).2]; decide), seamDart_next, truncNext, dif_neg]
        · rw [C.next_flip]
        · rw [C.next_flip, C.rot_rot_rot]
          exact hg
      refine sector_of_turn_turn h₂.1 (hC.mark_seam hE e).1
        (by rw [ht, seamDart_mark]; exact hxm) ?_
      have he : C.edgeStep (C.glue (C.flip e.1)) = e.1 := edgeStep_glue_flip e.1
      rw [ht, hC.turn_old_fan hE hk hx hn, dif_pos (by rw [he]; exact e.2)]
      exact congrArg (fun d => seamDart hE (.back d)) (Subtype.ext he)

omit hF in
/-- An old dart that turns to no seam turns as in the old complex. -/
theorem turn_old {z : Fin C.size} (hz : C.kind z ≠ .glued)
    (h : ∀ v, (C.truncateSeamed hE).turn (seamDart hE (.old z)) = seamDart hE v →
      truncSeamMark v = true → ∃ y, v = .old y) :
    (C.truncateSeamed hE).turn (seamDart hE (.old z)) = seamDart hE (.old (C.turn z)) := by
  by_cases hb : C.openBridge (C.glue (C.flip z)) = true
  · obtain ⟨y, hy⟩ := h (.across ⟨_, hb⟩) (by
      rw [turn_apply, hC.boundaryMate_seamDart_old_bridge hE hz hb, seamDart_next]; rfl)
      (by simp [truncSeamMark, hC.kind_third _ hb])
    cases hy
  have e := hC.boundaryMate_seamDart_old hE hz hb
  by_cases hc : C.openBridge (C.rot (C.next (C.boundaryMate z))) = true
  · obtain ⟨y, hy⟩ := h (.back ⟨_, hc⟩) (by
      rw [turn_apply, e, seamDart_next, truncNext, dif_pos hc])
      (decide_eq_true (hC.kind_third _ hc))
    cases hy
  rw [turn_apply, e, seamDart_next, truncNext, dif_neg hc, turn_apply]

omit hF in
/-- **Marks that follow one another in the old regions** follow one another in the old complex. -/
theorem sector_old {x y : Fin C.size}
    (h : (C.truncateSeamed hE).Sector (seamDart hE (.old x)) (seamDart hE (.old y))) :
    C.Sector x y ∧ (C.truncateSeamed hE).turn (seamDart hE (.old x)) =
      seamDart hE (.old (C.turn x)) := by
  obtain ⟨hx, hy, n, hn, hny, hlt⟩ := h
  rw [seamDart_mark] at hx hy
  have hxk : C.kind x ≠ .glued := by rw [(hC.marksOnSeams x hx).1]; decide
  have key : ∀ i ≤ n, ((C.truncateSeamed hE).turn ^ i) (seamDart hE (.old x)) =
      seamDart hE (.old ((C.turn ^ i) x)) := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
      refine hC.turn_old hE ((kind_turn_pow_ne_iff x i).2 hxk) fun v hv hvm => ?_
      rw [← ih (by omega)] at hv
      change ((C.truncateSeamed hE).turn * (C.truncateSeamed hE).turn ^ i) _ = _ at hv
      rw [← pow_succ'] at hv
      rcases Nat.lt_or_eq_of_le hi with hi' | hi'
      · have := hlt (i + 1) (by omega) hi'
        rw [hv, seamDart_mark, hvm] at this
        exact Bool.noConfusion this
      · rw [hi', hny] at hv
        exact ⟨y, ((seamDart hE).injective hv).symm⟩
  have hpow : (C.turn ^ n) x = y := by
    have := (key n le_rfl).symm.trans hny
    exact TruncDart.old.inj ((seamDart hE).injective this)
  refine ⟨⟨hx, hy, n, hn, hpow, fun i hi hin => ?_⟩, by simpa using key 1 hn⟩
  have := hlt i hi hin
  rwa [key i hin.le, seamDart_mark] at this

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
