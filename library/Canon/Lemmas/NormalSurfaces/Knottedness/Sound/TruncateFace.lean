/-
Walks and face values in an opened complex and in its truncation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.TruncatePi

/-!
# Truncation and the groups of the faces

A walk of an opened complex gives one of the truncated complex with the same crossings of marks.
Back in the old faces a new lake is shrunk to the corner of the lake at one of the two ends of its
edge, the smaller one, and a seam to the corner that it cuts off. So the values in the faces of
the truncated complex give those in the old ones.

## Main definitions

* `PatternedComplex.fanSide`, `PatternedComplex.seamCorner`: the corners to which the new ones
  shrink, by their potentials.
* `PatternedComplex.IsOpenedStage.seamFace`: the homomorphism of the groups of the faces.

## Main results

* `PatternedComplex.IsOpenedStage.isWalk_truncPath`, `countP_truncPath`, `seamFace_faceValue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The potential in the old faces of the new lakes along the edge of a dart, seen at its tail:
that of the corner at the smaller end of the edge. -/
noncomputable def fanSide (e : Fin C.size) : C.FacePi :=
  if C.chainLast e < C.boundaryMate (C.chainLast e) then C.faceCorner (C.chainLast e)
  else C.faceCorner (C.turn (C.chainLast e))

/-- The potential in the old faces at a corner of the truncated complex. -/
noncomputable def seamCorner : C.TruncDart C.openBridge → C.FacePi
  | .old x => C.faceCorner x
  | .side e => fanSide (C.flip e.1)
  | .across e => fanSide e.1
  | .back e => C.faceCorner (C.rot (C.rot e.1))

namespace IsOpenedStage

variable (hC : C.IsOpenedStage) (hE : C.IsTruncatable C.openBridge)

/-- The potentials in the old faces on the darts of the truncated complex. -/
noncomputable def seamPotential (y : Fin (C.truncateSeamed hE).size) : C.FacePi :=
  seamCorner ((seamDart hE).symm y)

include hC hE

omit hC in
/-- The potential after an old dart. -/
theorem seamCorner_next_old (z : Fin C.size) :
    seamCorner (truncNext hE (.old z)) = C.faceCorner (C.next z) := by
  simp only [truncNext]
  split <;> simp only [seamCorner, C.rot_rot_rot]

omit hE in
/-- The two sides of a crossing have the same end at its tail. -/
theorem chainLast_glue_eq_flip {e : Fin C.size} (h : C.openBridge e = true) :
    C.chainLast (C.glue e) = C.chainLast (C.flip e) := by
  obtain ⟨h₁, -, h₃⟩ := hC.openBridge_iff_reaches.1 h
  rw [← chainLast_edgeStep ((C.kind_glue e).trans h₁) (reachesBoundary_glue h₃), edgeStep_apply,
    C.glue_glue]

omit hE in
/-- An edge with glued regions at it is unmarked. -/
theorem mark_eq_false_of_flip {x : Fin C.size} (h : C.kind (C.flip x) = .glued) :
    C.mark x = false :=
  Bool.eq_false_iff.2 fun hm => by simp [(hC.marksOnSeams x hm).2] at h

omit hE in
/-- A marked dart has the flipped one for its mate. -/
theorem boundaryMate_of_mark {x : Fin C.size} (h : C.mark x = true) :
    C.boundaryMate x = C.flip x :=
  boundaryMate_eq_flip (by rw [(hC.marksOnSeams x h).1]; decide)
    (by rw [(hC.marksOnSeams x h).2]; decide)

/-- Away from opened bridges the mate is the old one. -/
theorem boundaryMate_seamDart_old {x : Fin C.size} (hx : C.kind x ≠ .glued)
    (hb : ¬ C.openBridge (C.glue (C.flip x)) = true) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.old x)) =
      seamDart hE (.old (C.boundaryMate x)) := by
  by_cases hf : C.kind (C.flip x) = .glued
  · have hr : C.ReachesBoundary (C.flip x) :=
      reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hx)
    have hz : C.kind (C.edgeStep (C.flip x)) ≠ .glued := fun h =>
      hb (hC.openBridge_of_glued ((C.kind_glue _).trans hf) h (reachesBoundary_glue hr))
    rw [← hC.truncFlip_old_flip hx,
      hC.boundaryMate_truncFlip_old hE hf (Or.inr (by rwa [C.flip_flip])),
      boundaryMate_eq_chainLast hx, ← chainLast_edgeStep hf hr, chainLast_of_ne hz]
    exact congrArg (seamDart hE) (dif_neg hb)
  · rw [boundaryMate_truncate_old hE hx hf, boundaryMate_eq_flip hx hf]

/-- Beside an opened bridge the mate is in a new lake. -/
theorem boundaryMate_seamDart_old_bridge {x : Fin C.size} (hx : C.kind x ≠ .glued)
    (hb : C.openBridge (C.glue (C.flip x)) = true) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.old x)) =
      seamDart hE (.side ⟨_, hb⟩) := by
  have hf : C.kind (C.flip x) = .glued := (C.kind_glue _).symm.trans (kind_of_openBridge hb)
  rw [← hC.truncFlip_old_flip hx,
    hC.boundaryMate_truncFlip_old hE hf (Or.inr (by rwa [C.flip_flip]))]
  exact congrArg (seamDart hE) (dif_pos hb)

/-- Out of a new lake into the next one. -/
theorem boundaryMate_side {e : {d // C.openBridge d = true}}
    (hb : C.openBridge (C.glue e.1) = true) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.side e)) =
      seamDart hE (.side ⟨_, hb⟩) := by
  have := hC.boundaryMate_truncFlip_old hE (kind_of_openBridge e.2) (Or.inl e.2)
  simpa [truncFlip, e.2, hb] using this

/-- Out of the last new lake. -/
theorem boundaryMate_side_last {e : {d // C.openBridge d = true}}
    (hb : ¬ C.openBridge (C.glue e.1) = true) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.side e)) =
      seamDart hE (.old (C.edgeStep e.1)) := by
  have := hC.boundaryMate_truncFlip_old hE (kind_of_openBridge e.2) (Or.inl e.2)
  simpa [truncFlip, e.2, hb] using this

/-- A seam lies between two regions of one cell. -/
theorem boundaryMate_back (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.back e)) = seamDart hE (.across e) := by
  rw [boundaryMate_eq_flip (by simp [seamDart_kind, truncKind, hC.kind_third _ e.2]),
    seamDart_flip]
  · rfl
  · simp [seamDart_flip, seamDart_kind, truncFlip, truncKind]

/-- A seam lies between two regions of one cell. -/
theorem boundaryMate_across (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).boundaryMate (seamDart hE (.across e)) = seamDart hE (.back e) := by
  rw [← hC.boundaryMate_back hE e, boundaryMate_boundaryMate]

omit hC in
/-- A crossing by the potentials in the old faces. -/
theorem crossing_seamPotential {u v : C.TruncDart C.openBridge}
    (h : (C.truncateSeamed hE).boundaryMate (seamDart hE u) = seamDart hE v) :
    (C.truncateSeamed hE).crossing (seamPotential hE) (seamDart hE u) =
      seamCorner u * (seamCorner (truncNext hE v))⁻¹ := by
  rw [crossing, turn_apply, h, seamDart_next, seamPotential, seamPotential, symm_apply_apply,
    symm_apply_apply]

/-- Crossing into the new lakes and back. -/
theorem crossing_bridge {x : Fin C.size} (hx : C.kind x ≠ .glued)
    (hb : C.openBridge (C.glue (C.flip x)) = true) :
    (C.truncateSeamed hE).crossing (seamPotential hE) (seamDart hE (.side ⟨_, hb⟩)) *
      (C.truncateSeamed hE).crossing (seamPotential hE) (seamDart hE (.old x)) = 1 := by
  have hf : C.kind (C.flip x) = .glued := (C.kind_glue _).symm.trans (kind_of_openBridge hb)
  have hr : C.ReachesBoundary (C.flip x) :=
    reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hx)
  have hm := hC.boundaryMate_seamDart_old_bridge hE hx hb
  have hm' : (C.truncateSeamed hE).boundaryMate (seamDart hE (.side ⟨_, hb⟩)) =
      seamDart hE (.old x) := by rw [← hm, boundaryMate_boundaryMate]
  have h₁ : C.chainLast (C.glue (C.flip x)) = x := by
    rw [← chainLast_edgeStep (kind_of_openBridge hb) (reachesBoundary_glue hr), edgeStep_apply,
      C.glue_glue, C.flip_flip, chainLast_of_ne hx]
  have h₂ : C.chainLast (C.flip (C.glue (C.flip x))) = C.boundaryMate x := by
    rw [boundaryMate_eq_chainLast hx, ← chainLast_edgeStep hf hr, edgeStep_apply]
  rw [crossing_seamPotential hE hm', crossing_seamPotential hE hm, seamCorner_next_old]
  simp only [truncNext, seamCorner, fanSide, h₁, h₂, boundaryMate_boundaryMate]
  have hrel := C.faceCochain.crossing_mate x hx (hC.mark_eq_false_of_flip hf)
  simp only [crossing, turn_apply, boundaryMate_boundaryMate] at hrel
  rcases lt_or_gt_of_ne (boundaryMate_ne hx) with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]
    simp only [turn_apply, faceCorner]
    exact hrel
  · rw [if_neg (not_lt.2 h.le), if_pos h]
    simp only [turn_apply, faceCorner, boundaryMate_boundaryMate]
    group

/-- The two crossings of a seam are inverse. -/
theorem crossing_seam (e : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).crossing (seamPotential hE) (seamDart hE (.back e)) *
      (C.truncateSeamed hE).crossing (seamPotential hE) (seamDart hE (.across e)) = 1 := by
  rw [crossing_seamPotential hE (hC.boundaryMate_back hE e),
    crossing_seamPotential hE (hC.boundaryMate_across hE e)]
  simp only [truncNext, seamCorner, C.flip_flip]
  group

/-- The face cochain of the truncated complex in the old faces. -/
noncomputable def seamFaceCochain : (C.truncateSeamed hE).FaceCochain C.FacePi where
  corner := seamPotential hE
  crossing_mate y hy hm := by
    obtain ⟨u, rfl⟩ := (seamDart hE).surjective y
    rw [seamDart_kind] at hy
    rw [seamDart_mark] at hm
    rcases u with x | e | e | e
    · by_cases hb : C.openBridge (C.glue (C.flip x)) = true
      · rw [hC.boundaryMate_seamDart_old_bridge hE hy hb]
        exact hC.crossing_bridge hE hy hb
      · have hb' : ¬ C.openBridge (C.glue (C.flip (C.boundaryMate x))) = true := fun h => hb (by
          have h' := hC.openBridge_glue_flip_chainLast (hC.openBridge_flip h)
          rwa [show C.chainLast (C.flip (C.glue (C.flip (C.boundaryMate x)))) = x by
            rw [← edgeStep_apply, chainLast_edgeStep ((C.kind_glue _).symm.trans
              (kind_of_openBridge h)) (reachesBoundary_flip_iff.2
                (reachesBoundary_of_ne (kind_boundaryMate_ne hy))),
              ← boundaryMate_eq_chainLast (kind_boundaryMate_ne hy),
              boundaryMate_boundaryMate]] at h')
        have h₁ := hC.boundaryMate_seamDart_old hE hy hb
        have h₂ := hC.boundaryMate_seamDart_old hE (kind_boundaryMate_ne hy) hb'
        rw [boundaryMate_boundaryMate] at h₂
        rw [h₁, crossing_seamPotential hE h₁, crossing_seamPotential hE h₂, seamCorner_next_old,
          seamCorner_next_old]
        have := C.faceCochain.crossing_mate x hy hm
        simp only [crossing, turn_apply, boundaryMate_boundaryMate] at this
        simpa [seamCorner, faceCorner] using this
    · by_cases hb : C.openBridge (C.glue e.1) = true
      · have hb' : C.openBridge (C.glue (C.glue e.1)) = true := by rw [C.glue_glue]; exact e.2
        rw [hC.boundaryMate_side hE hb, crossing_seamPotential hE (hC.boundaryMate_side hE hb),
          crossing_seamPotential hE (hC.boundaryMate_side (e := ⟨_, hb⟩) hE hb')]
        simp only [truncNext, seamCorner, C.glue_glue, fanSide,
          ← hC.chainLast_glue_eq_flip e.2, ← hC.chainLast_glue_eq_flip hb]
        group
      · have hk : C.kind (C.edgeStep e.1) ≠ .glued := fun h => hb (hC.openBridge_of_glued
          ((C.kind_glue _).trans (kind_of_openBridge e.2)) h
          (reachesBoundary_glue (hC.openBridge_iff_reaches.1 e.2).2.2))
        have he : C.glue (C.flip (C.edgeStep e.1)) = e.1 := by
          rw [edgeStep_apply, C.flip_flip, C.glue_glue]
        have hs : C.openBridge (C.glue (C.flip (C.edgeStep e.1))) = true := by rw [he]; exact e.2
        rw [hC.boundaryMate_side_last hE hb, mul_eq_one_comm]
        have := hC.crossing_bridge hE hk hs
        rwa [show (⟨_, hs⟩ : {d // C.openBridge d = true}) = e from Subtype.ext he] at this
    · rw [hC.boundaryMate_across hE]
      exact hC.crossing_seam hE e
    · rw [hC.boundaryMate_back hE, mul_eq_one_comm]
      exact hC.crossing_seam hE e

/-- The homomorphism from the faces of the truncated complex to the old ones. -/
noncomputable def seamFace : (C.truncateSeamed hE).FacePi →* C.FacePi :=
  (hC.seamFaceCochain hE).hom

/-- The homomorphism at a corner. -/
@[simp]
theorem seamFace_faceCorner (u : C.TruncDart C.openBridge) :
    hC.seamFace hE ((C.truncateSeamed hE).faceCorner (seamDart hE u)) = seamCorner u :=
  (FaceCochain.hom_corner _ _).trans (congrArg seamCorner (Equiv.symm_apply_apply _ u))

/-- Along the new lakes the values telescope. -/
theorem walkValue_chainList {z : Fin C.size} (hz : C.openBridge z = true) :
    (C.truncateSeamed hE).walkValue (seamPotential hE)
        ((C.chainList z).map fun x => seamDart hE (truncFlip (.old x))) =
      fanSide (C.flip z) * (C.faceCorner (C.next (C.chainLast z)))⁻¹ := by
  refine ReachesBoundary.induction (P := fun z => C.openBridge z = true →
    (C.truncateSeamed hE).walkValue (seamPotential hE)
        ((C.chainList z).map fun x => seamDart hE (truncFlip (.old x))) =
      fanSide (C.flip z) * (C.faceCorner (C.next (C.chainLast z)))⁻¹)
    (hC.openBridge_iff_reaches.1 hz).2.2 (fun z h h' => absurd (kind_of_openBridge h') h)
    (fun z hk hr ih hb => ?_) hz
  have hside : truncFlip (E := C.openBridge) (.old z) = .side ⟨z, hb⟩ := dif_pos hb
  rw [chainList_of_glued hk hr, List.map_cons, walkValue_cons, ← chainLast_edgeStep hk hr, hside]
  by_cases hg : C.openBridge (C.glue z) = true
  · have hs : C.openBridge (C.edgeStep z) = true := hC.openBridge_flip hg
    rw [ih hs, crossing_seamPotential hE (hC.boundaryMate_side (e := ⟨z, hb⟩) hE hg)]
    simp only [truncNext, seamCorner, fanSide, edgeStep_apply, C.flip_flip,
      hC.chainLast_glue_eq_flip hb]
    group
  · have hs : C.kind (C.edgeStep z) ≠ .glued := fun h => hg (hC.openBridge_of_glued
      ((C.kind_glue _).trans hk) h (reachesBoundary_glue hr))
    rw [chainList_of_ne hs, List.map_nil, walkValue_nil, mul_one, chainLast_of_ne hs,
      crossing_seamPotential hE (hC.boundaryMate_side_last (e := ⟨z, hb⟩) hE hg),
      seamCorner_next_old]
    rfl

/-- A crossing and its path have one value in the old faces. -/
theorem walkValue_seamPotential {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.truncateSeamed hE).walkValue (seamPotential hE) (truncPath hE d) =
      C.crossing C.faceCorner d := by
  rw [truncPath, walkValue_cons]
  have hr : C.ReachesBoundary (C.flip d) := reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hd)
  by_cases hb : C.openBridge (C.glue (C.flip d)) = true
  · have hf : C.kind (C.flip d) = .glued := (C.kind_glue _).symm.trans (kind_of_openBridge hb)
    rw [chainList_of_glued hf hr, List.tail_cons, edgeStep_apply,
      hC.walkValue_chainList hE (hC.openBridge_flip hb), C.flip_flip,
      ← edgeStep_apply (C := C), chainLast_edgeStep hf hr, ← boundaryMate_eq_chainLast hd,
      crossing_seamPotential hE (hC.boundaryMate_seamDart_old_bridge hE hd hb)]
    simp only [truncNext, seamCorner, crossing, turn_apply]
    group
  · have ht : (C.chainList (C.flip d)).tail = [] := by
      by_cases hf : C.kind (C.flip d) = .glued
      · rw [chainList_of_glued hf hr, List.tail_cons]
        exact chainList_of_ne fun h => hb (hC.openBridge_of_glued ((C.kind_glue _).trans hf) h
          (reachesBoundary_glue hr))
      · rw [chainList_of_ne hf, List.tail_nil]
    rw [ht, List.map_nil, walkValue_nil, mul_one,
      crossing_seamPotential hE (hC.boundaryMate_seamDart_old hE hd hb), seamCorner_next_old]
    rfl

/-- **The values in the faces** of a walk and of its truncation agree. -/
theorem seamFace_faceValue {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued) :
    hC.seamFace hE ((C.truncateSeamed hE).faceValue (l.flatMap (truncPath hE))) =
      C.faceValue l := by
  have hmap : ∀ m, hC.seamFace hE ((C.truncateSeamed hE).faceValue m) =
      (C.truncateSeamed hE).walkValue (seamPotential hE) m := fun m => by
    simp only [seamFace, faceValue, map_walkValue, FaceCochain.hom_corner]
    rfl
  rw [hmap]
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.flatMap_cons, walkValue_append, ih hl.2, hC.walkValue_seamPotential hE hl.1]
    exact (walkValue_cons _ d l).symm

omit hC in
/-- The new lake at a truncated edge. -/
theorem sameRegion_side (g : {d // C.openBridge d = true}) :
    (C.truncateSeamed hE).SameRegion (seamDart hE (.side g))
      (seamDart hE (truncFlip (.old (C.flip g.1)))) := by
  have hg : C.openBridge (C.flip g.1) = true := (hE.flip g.1).trans g.2
  refine ⟨((2 : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, pow_two, Perm.mul_apply, seamDart_next, seamDart_next]
  simp [truncFlip, truncNext, hg]

omit hC in
/-- The old regions stay together. -/
theorem sameRegion_old {a b : Fin C.size} (h : C.SameRegion a b) :
    (C.truncateSeamed hE).SameRegion (seamDart hE (.old a)) (seamDart hE (.old b)) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ', Perm.mul_apply]
    generalize (C.next ^ n) a = z
    by_cases hb : C.openBridge (C.rot (C.next z)) = true
    · refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, seamDart_next, seamDart_next, truncNext,
        dif_pos hb, truncNext, C.rot_rot_rot]
    · refine ⟨((1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_one, seamDart_next, truncNext, dif_neg hb]

/-- The path through the new lakes. -/
theorem isPath_chainList {z : Fin C.size} (hz : C.openBridge z = true) :
    (C.truncateSeamed hE).IsPath (seamDart hE (truncFlip (.old z)))
      ((C.chainList z).map fun x => seamDart hE (truncFlip (.old x)))
      (seamDart hE (.old (C.chainLast z))) := by
  refine ReachesBoundary.induction (P := fun z => C.openBridge z = true →
    (C.truncateSeamed hE).IsPath (seamDart hE (truncFlip (.old z)))
      ((C.chainList z).map fun x => seamDart hE (truncFlip (.old x)))
      (seamDart hE (.old (C.chainLast z))))
    (hC.openBridge_iff_reaches.1 hz).2.2 (fun z h h' => absurd (kind_of_openBridge h') h)
    (fun z hk hr ih hb => ?_) hz
  rw [chainList_of_glued hk hr, List.map_cons, ← chainLast_edgeStep hk hr]
  refine ⟨Perm.SameCycle.refl _ _, ?_⟩
  rw [hC.boundaryMate_truncFlip_old hE hk (Or.inl hb)]
  by_cases hg : C.openBridge (C.glue z) = true
  · refine (ih (hC.openBridge_flip hg)).congr_left ?_
    rw [show truncFlip (E := C.openBridge) (.old (C.glue z)) = .side ⟨_, hg⟩ from dif_pos hg]
    exact sameRegion_side hE ⟨_, hg⟩
  · have hs : C.kind (C.edgeStep z) ≠ .glued := fun h => hg (hC.openBridge_of_glued
      ((C.kind_glue _).trans hk) h (reachesBoundary_glue hr))
    rw [chainList_of_ne hs, chainLast_of_ne hs,
      show truncFlip (E := C.openBridge) (.old (C.glue z)) = .old (C.edgeStep z) from dif_neg hg]
    exact Perm.SameCycle.refl _ _

/-- A crossing as a path. -/
theorem isPath_truncPath {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.truncateSeamed hE).IsPath (seamDart hE (.old d)) (truncPath hE d)
      (seamDart hE (.old (C.boundaryMate d))) := by
  have hr : C.ReachesBoundary (C.flip d) := reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hd)
  refine ⟨Perm.SameCycle.refl _ _, ?_⟩
  by_cases hb : C.openBridge (C.glue (C.flip d)) = true
  · have hf : C.kind (C.flip d) = .glued := (C.kind_glue _).symm.trans (kind_of_openBridge hb)
    rw [boundaryMate_eq_chainLast hd, ← chainLast_edgeStep hf hr, chainList_of_glued hf hr,
      List.tail_cons, hC.boundaryMate_seamDart_old_bridge hE hd hb]
    exact (hC.isPath_chainList hE (hC.openBridge_flip hb)).congr_left (sameRegion_side hE ⟨_, hb⟩)
  · have ht : (C.chainList (C.flip d)).tail = [] := by
      by_cases hf : C.kind (C.flip d) = .glued
      · rw [chainList_of_glued hf hr, List.tail_cons]
        exact chainList_of_ne fun h => hb (hC.openBridge_of_glued ((C.kind_glue _).trans hf) h
          (reachesBoundary_glue hr))
      · rw [chainList_of_ne hf, List.tail_nil]
    rw [ht, hC.boundaryMate_seamDart_old hE hd hb]
    exact Perm.SameCycle.refl _ _

/-- **A walk gives a walk** of the truncated complex. -/
theorem isWalk_truncPath {l : List (Fin C.size)} (hl : C.IsWalk l) :
    (C.truncateSeamed hE).IsWalk (l.flatMap (truncPath hE)) := by
  obtain ⟨hk, hp⟩ := isWalk_iff.1 hl
  have hne : ∀ d ∈ l, C.kind d ≠ .glued := fun d hd => by
    rw [hk d hd]; exact RegionKind.noConfusion
  refine isWalk_iff.2 ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    simp only [truncPath, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · rw [seamDart_kind]; exact hk d hd
    · have hr : C.ReachesBoundary (C.flip d) :=
        reachesBoundary_flip_iff.2 (reachesBoundary_of_ne (hne d hd))
      by_cases hf : C.kind (C.flip d) = .glued
      · rw [chainList_of_glued hf hr, List.tail_cons] at hx
        have hb := hC.openBridge_of_mem_chainList
          (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hf])
          (reachesBoundary_edgeStep_iff.2 hr) hx
        simp [seamDart_kind, truncFlip, hb, truncKind]
      · simp [chainList_of_ne hf] at hx
  · rcases hp with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    refine Or.inr ⟨seamDart hE (.old x), ?_⟩
    suffices ∀ l : List (Fin C.size), ∀ x y, (∀ d ∈ l, C.kind d ≠ .glued) → C.IsPath x l y →
        (C.truncateSeamed hE).IsPath (seamDart hE (.old x)) (l.flatMap (truncPath hE))
          (seamDart hE (.old y)) from this l x x hne hx
    intro l
    induction l with
    | nil => exact fun a b _ h => sameRegion_old hE h
    | cons d l ih =>
      intro a b hl h
      rw [List.forall_mem_cons] at hl
      rw [List.flatMap_cons]
      exact ((hC.isPath_truncPath hE hl.1).congr_left (sameRegion_old hE h.1)).append
        (ih _ _ hl.2 h.2)

/-- The marks on the path of a crossing are those of the crossing. -/
theorem mark_truncPath {d : Fin C.size} (hd : C.kind d ≠ .glued)
    {y : Fin (C.truncateSeamed hE).size} (hy : y ∈ truncPath hE d)
    (hm : (C.truncateSeamed hE).mark y = true) :
    y = seamDart hE (.old d) ∧ C.mark d = true ∧ truncPath hE d = [seamDart hE (.old d)] := by
  have hr : C.ReachesBoundary (C.flip d) := reachesBoundary_flip_iff.2 (reachesBoundary_of_ne hd)
  simp only [truncPath, List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | ⟨x, hx, rfl⟩
  · rw [seamDart_mark] at hm
    refine ⟨rfl, hm, ?_⟩
    rw [truncPath, chainList_of_ne (d := C.flip d) (by rw [(hC.marksOnSeams d hm).2]; decide)]
    rfl
  · by_cases hf : C.kind (C.flip d) = .glued
    · rw [chainList_of_glued hf hr, List.tail_cons] at hx
      have hb := hC.openBridge_of_mem_chainList
        (by rw [edgeStep_apply, C.flip_flip, C.kind_glue, hf])
        (reachesBoundary_edgeStep_iff.2 hr) hx
      simp [seamDart_mark, truncFlip, hb, truncSeamMark] at hm
    · simp [chainList_of_ne hf] at hx

/-- **A walk and its truncation** cross the marks equally often. -/
theorem countP_truncPath {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued) :
    (l.flatMap (truncPath hE)).countP (C.truncateSeamed hE).mark = l.countP C.mark := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.flatMap_cons, List.countP_append, ih hl.2, List.countP_cons, add_comm]
    congr 1
    cases hm : C.mark d with
    | false =>
      refine List.countP_eq_zero.2 fun y hy hy' => ?_
      have := (hC.mark_truncPath hE hl.1 hy hy').2.1
      simp [hm] at this
    | true =>
      have h₀ : (C.truncateSeamed hE).mark (seamDart hE (.old d)) = true := by
        rw [seamDart_mark]; exact hm
      rw [(hC.mark_truncPath hE hl.1 (List.mem_cons_self ..) h₀).2.2]
      simp [h₀]

end IsOpenedStage

end NormalSurfaces.Knottedness.PatternedComplex
