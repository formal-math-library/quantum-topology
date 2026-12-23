/-
Trivial walks of a thickened complex seen in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenWalk
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Truncate

/-!
# Potentials of a complex on the thickened one

A face cochain of the thickened complex in the universal group of the complex gives the old corners
their potentials and the corners at the sides of a band potentials by which a crossing of the old
edge and the far one of the side is crossing the edge.

## Main definitions

* `PatternedComplex.IsThickenable.thickRetract`: the potentials of the complex on the thickened
  one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

/-- The dart before a glued one, seen from the corner where it is glued. -/
theorem flip_rot_rot_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    C.flip (C.rot (C.rot (C.glue d))) = C.glue (C.next d) :=
  C.next.injective ((next_flip_rot_rot _).trans (C.next_glue_next d hd).symm)

/-- The dart before a dart, seen from its corner. -/
theorem flip_rot_rot_next (d : Fin C.size) : C.flip (C.rot (C.rot (C.next d))) = d :=
  C.next.injective (next_flip_rot_rot _)

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- The potential of the side of a band at one of its two ends. -/
noncomputable def sideValue (x : {d // d ∈ W}) : C.FacePi :=
  if x.1 < C.glue x.1 then C.faceCorner (C.rot x.1) else C.faceCorner (C.flip (C.glue x.1))

/-- The potentials at the corners of the thickened complex in the group of the faces. -/
noncomputable def thickCorner : C.ThickDart W → C.FacePi
  | .old d => C.faceCorner d
  | .quad x => sideValue x
  | .post x => sideValue (h.glued x)
  | _ => 1

/-- The two potentials of a side are apart by the edge of the band. -/
theorem sideValue_glued_mul (hs : C.HasSteadyBridges) (x : {d // d ∈ W})
    (hx : ¬ C.IsPinchDart W x.1) :
    sideValue x = sideValue (h.glued x) * ((C.faceCorner (C.flip x.1))⁻¹ *
      C.faceCorner (C.rot x.1)) := by
  have hg := h.isUngluable.kind _ x.2
  have hd : C.kind (C.flip x.1) ≠ .glued := fun e => hx ⟨x.2, e⟩
  have hd' : C.kind (C.flip (C.glue x.1)) ≠ .glued := (hs _ hg).trans_ne hd
  have key := C.faceCochain.crossing_mate (C.flip x.1) hd
    (by rw [C.mark_flip]; exact h.mark_eq _ x.2)
  simp only [crossing, hs.boundaryMate_eq_flip_glue_flip hd ((C.flip_flip _).symm ▸ hg),
    hs.turn_eq_rot_glue hd ((C.flip_flip _).symm ▸ hg),
    hs.turn_eq_rot_glue hd' (by rw [C.flip_flip, C.kind_glue, hg]), C.flip_flip, C.glue_glue]
    at key
  have hne : C.glue x.1 ≠ x.1 := (C.glue_ne_iff _).2 hg
  simp only [sideValue, coe_glued, C.glue_glue, faceCorner]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [if_neg hlt.asymm, if_pos hlt]
    rw [mul_inv_eq_iff_eq_mul.1 (eq_inv_of_mul_eq_one_left key)]
    group
  · rw [if_pos hlt, if_neg hlt.asymm]
    group

/-- An edge that misses the set is crossed as in the complex. -/
theorem crossing_thickCorner_old (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) (hW : C.flip d ∉ W) :
    (C.thicken h).crossing (fun i => h.thickCorner ((thickEquiv h).symm i))
      (thickEquiv h (.old d)) = C.crossing C.faceCochain.corner d := by
  rw [crossing, h.turn_thicken_old hs hd hW, symm_apply_apply, symm_apply_apply]
  rfl

/-- Crossing into the side of a band. -/
theorem crossing_thickCorner_old_mem {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hW : C.flip d ∈ W) :
    (C.thicken h).crossing (fun i => h.thickCorner ((thickEquiv h).symm i))
      (thickEquiv h (.old d)) =
        C.faceCorner d * (sideValue (h.glued ⟨C.flip d, hW⟩))⁻¹ := by
  rw [crossing, h.turn_thicken_old_mem hd hW, symm_apply_apply, symm_apply_apply]
  rfl

/-- Crossing out of the side of a band. -/
theorem crossing_thickCorner_quad {x : {d // d ∈ W}} (hx : ¬ C.IsPinchDart W x.1) :
    (C.thicken h).crossing (fun i => h.thickCorner ((thickEquiv h).symm i))
      (thickEquiv h (.quad x)) = sideValue x * (C.faceCorner (C.rot x.1))⁻¹ := by
  rw [crossing, h.turn_thicken_quad hx, symm_apply_apply, symm_apply_apply]
  rfl

/-- An edge that misses the set has both its darts so. -/
theorem flip_boundaryMate_not_mem (h : C.IsThickenable W) (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) (hW : C.flip d ∉ W) : C.flip (C.boundaryMate d) ∉ W := by
  by_cases hf : C.kind (C.flip d) = .glued
  · rw [hs.boundaryMate_eq_flip_glue_flip hd hf, C.flip_flip, h.isUngluable.glue_mem_iff]
    exact hW
  · rw [boundaryMate_eq_flip hd hf, C.flip_flip]
    exact h.isUngluable.not_mem hd

variable (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)

/-- The potentials of the complex on the thickened one. -/
noncomputable def thickRetract : (C.thicken h).FaceCochain C.FacePi where
  corner i := h.thickCorner ((thickEquiv h).symm i)
  crossing_mate i hi hm := by
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [thicken_kind] at hi
    rw [thicken_mark] at hm
    rcases u with d | x | x | x | x | x | x
    · replace hi : C.kind d ≠ .glued := hi
      by_cases hW : C.flip d ∈ W
      · rw [h.boundaryMate_thicken_old_mem hi hW, h.crossing_thickCorner_old_mem hi hW,
          h.crossing_thickCorner_quad (not_pinch_flip hi),
          h.sideValue_glued_mul hs _ (not_pinch_flip hi)]
        simp only [C.flip_flip]
        group
      · rw [h.boundaryMate_thicken_old hs hi hW, h.crossing_thickCorner_old hs hi hW,
          h.crossing_thickCorner_old hs (kind_boundaryMate_ne hi)
            (h.flip_boundaryMate_not_mem hs hi hW)]
        exact C.faceCochain.crossing_mate d hi hm
    · exact absurd rfl hi
    · have hx : ¬ C.IsPinchDart W x.1 := fun e => hi (if_pos e)
      have hd : C.kind (C.flip x.1) ≠ .glued := fun e => hx ⟨x.2, e⟩
      have hW : C.flip (C.flip x.1) ∈ W := by rw [C.flip_flip]; exact x.2
      rw [h.boundaryMate_thicken_quad hx, h.crossing_thickCorner_old_mem hd hW,
        h.crossing_thickCorner_quad hx, h.sideValue_glued_mul hs x hx]
      simp only [C.flip_flip]
      group
    · have hx : ¬ C.IsPinchDart W x.1 := fun e => hi (if_pos e)
      by_cases hn : C.IsPinchDart W (C.next x.1)
      · rw [h.boundaryMate_thicken_post_pinch hx hn]
        simp only [crossing, h.turn_thicken_post_pinch hx hn, h.turn_thicken_cover hc,
          symm_apply_apply]
        simp only [thickCorner, inv_one, mul_one, one_mul]
        rw [show h.after ⟨(h.pinchGlued ⟨C.next x.1, hn⟩).1, (h.pinchGlued _).2.1⟩ = h.glued x from
          h.after_glued_after x, inv_mul_cancel]
      · rw [h.boundaryMate_thicken_post hx hn]
        have hn' : ¬ C.IsPinchDart W (C.next (h.glued (h.after x)).1) := by
          rw [← h.coe_after, h.after_glued_after]
          exact h.not_pinch_glue hx
        simp only [crossing, h.turn_thicken_post hx hn,
          h.turn_thicken_post (h.not_pinch_glue hn) hn', symm_apply_apply]
        simp only [thickCorner, h.glued_glued, h.after_glued_after]
        group
    · exact absurd rfl hi
    · exact absurd rfl hi
    · set y := x
      have hx : ¬ C.IsPinchDart W (h.glued (h.after ⟨y.1, y.2.1⟩)).1 :=
        h.not_pinch_glue (h.not_pinch_next hc y.2)
      have hn : C.IsPinchDart W (C.next (h.glued (h.after ⟨y.1, y.2.1⟩)).1) := by
        rw [← h.coe_after, h.after_glued_after]
        exact h.glue_pinch _ y.2
      rw [h.boundaryMate_thicken_cover hc]
      simp only [crossing, h.turn_thicken_post_pinch hx hn, h.turn_thicken_cover hc,
        symm_apply_apply]
      simp only [thickCorner, h.glued_glued, inv_one, mul_one, one_mul, mul_inv_cancel]

/-- The retraction at a corner. -/
theorem thickRetract_hom (i : Fin (C.thicken h).size) :
    (h.thickRetract hc hs).hom ((C.thicken h).faceCorner i) =
      h.thickCorner ((thickEquiv h).symm i) :=
  (h.thickRetract hc hs).hom_corner i

/-- A walk that follows has the value of the walk in the faces. -/
theorem hom_faceValue_thickWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d = .lake) :
    (h.thickRetract hc hs).hom ((C.thicken h).faceValue (h.thickWalk l)) = C.faceValue l := by
  rw [faceValue, map_walkValue]
  simp only [FaceCochain.hom_corner]
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have hd : C.kind d ≠ .glued := by rw [hl.1]; exact RegionKind.noConfusion
    rw [thickWalk_cons, walkValue_append, ih hl.2, faceValue_cons]
    congr 1
    rw [faceValue, walkValue_cons, walkValue_nil, mul_one, thickCrossing, walkValue_cons]
    show (C.thicken h).crossing (fun i => h.thickCorner ((thickEquiv h).symm i)) _ *
      (C.thicken h).walkValue (fun i => h.thickCorner ((thickEquiv h).symm i)) _ = _
    by_cases hW : C.flip d ∈ W
    · rw [dif_pos hW, walkValue_cons, walkValue_nil, mul_one,
        h.crossing_thickCorner_old_mem hd hW,
        h.crossing_thickCorner_quad (h.not_pinch_glue (not_pinch_flip hd)), crossing,
        hs.turn_eq_rot_glue hd (h.isUngluable.kind _ hW)]
      simp only [coe_glued, faceCorner]
      group
    · rw [dif_neg hW, walkValue_nil, mul_one, h.crossing_thickCorner_old hs hd hW]

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
