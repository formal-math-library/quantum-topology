/-
Thickening regions of a stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenSheets

/-!
# Thickening a stage

In a stage with steady bridges and closed marks every set of regions that may be unglued and
meets no cap may be thickened, and the thickened complex has steady bridges and separate caps.

## Main results

* `PatternedComplex.IsThickenable.of_isUngluable`.
* `PatternedComplex.IsThickenable.hasSeparateCaps_thicken`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

/-- **Glued regions of a stage that meet no cap may be thickened.** -/
theorem IsThickenable.of_isUngluable (hW : C.IsUngluable W)
    (hs : C.HasSteadyBridges) (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) : C.IsThickenable W where
  isUngluable := hW
  glue_pinch d hd := ⟨hW.glue_mem _ hd.1, (hs d (hW.kind _ hd.1)).trans hd.2⟩
  mate_pinch d hd := by
    obtain ⟨(x : Fin C.size), ⟨hxk, hfk⟩, hxe⟩ := exists_apply_eq_chainEnd (C.unglue hW).flip_flip
      (C.unglue hW).flip_ne (C.unglue hW).glue_glue
      (glue_eq_self_iff.2 (show (C.unglue hW).kind d ≠ .glued by
        rw [kind_unglue_of_mem _ hd.1]; exact RegionKind.noConfusion))
      (P := fun x : Fin C.size => C.kind x = .glued ∧ C.kind (C.flip x) = .glued) ⟨hW.kind _ hd.1,
        hd.2⟩
      fun (x : Fin C.size) hx hne => by
        have e : (C.unglue hW).glue (C.flip x) = C.glue (C.flip x) := by
          refine (glue_unglue hW _).trans (if_neg fun hxW => hne ?_)
          exact (glue_unglue hW _).trans (if_pos hxW)
        have hk : C.kind (C.glue (C.flip x)) = .glued := (C.kind_glue _).trans hx.2
        exact e.symm ▸ ⟨hk, (hs _ hx.2).trans (by rw [C.flip_flip]; exact hx.1)⟩
    change C.flip x = (C.unglue hW).boundaryMate d at hxe
    rw [← hxe]
    refine ⟨by_contra fun hxW => ?_, by rw [C.flip_flip]; exact hxk⟩
    have := kind_boundaryMate_ne (C := C.unglue hW) (d := d)
      (by rw [kind_unglue_of_mem _ hd.1]; exact RegionKind.noConfusion)
    rw [← hxe] at this
    exact this ((kind_unglue_of_not_mem hW hxW).trans hfk)
  mark_eq d hd := by
    cases hm' : C.mark d
    · rfl
    · have := (hseam d hm').1
      rw [hW.kind d hd] at this
      cases this
  mark_corner d hd := by
    obtain ⟨-, htwo⟩ := (hs.hasClosedMarks_iff hseam fun _ => hsep.kind_flip_ne_cap).1 hm
    have key : ∀ x, C.kind x = .glued → C.mark (C.rot x) = true →
        C.mark (C.rot (C.next (C.glue x))) = true := fun x hx hmx => by
      refine htwo x hx ?_ ?_ hmx
      · rw [← kind_rot]; exact (hseam _ hmx).1
      · rw [kind_rot]; exact (hseam _ hmx).2
    have hn : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hW.kind d hd]
    refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
    · have := key _ hn h
      exact (congrArg (fun z => C.mark (C.rot z)) (C.next_glue_next _ (hW.kind d hd))).symm.trans
          this
    · have := key _ ((C.kind_glue d).trans (hW.kind d hd)) h
      rwa [C.glue_glue] at this
  mark_pinch d hd := by
    cases hm' : C.mark (C.rot (C.next d))
    · rfl
    · have := (hseam _ hm').2
      rw [← kind_rot, next_apply, C.rot_rot_rot, hd.2] at this
      cases this

namespace IsThickenable

variable (h : C.IsThickenable W) (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)
  (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap)
include hc hs hcap

/-- The thickened complex has steady bridges. -/
theorem hasSteadyBridges_thicken : (C.thicken h).HasSteadyBridges := by
  intro i hi
  obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
  simp only [thicken_kind, thicken_glue, thicken_flip] at hi ⊢
  rcases u with d | x | x | x | x | x | x
  · by_cases hd : d ∈ W
    · simp only [thickGlue, dif_pos hd, thickFlip, thickKind]
      split_ifs with hp
      · exact hp.2.symm
      · exact (kind_eq_lake_of_ne (fun e => hp ⟨hd, e⟩) (hcap d hd)).symm
    · simp only [thickGlue, dif_neg hd, thickFlip, thickKind]
      exact hs d hi
  · simp only [thickGlue, thickFlip, thickKind]
    split_ifs with hp
    · exact hp.2
    · exact kind_eq_lake_of_ne (fun e => hp ⟨x.2, e⟩) (hcap x.1 x.2)
  · by_cases hp : C.IsPinchDart W x.1
    · simp [thickGlue, thickFlip, thickKind, hp]
    · simp [thickKind, hp] at hi
  · by_cases hp : C.IsPinchDart W x.1
    · have hn : ¬ C.IsPinchDart W (C.glue (C.next x.1)) := fun e =>
        h.not_pinch_next hc hp (C.glue_glue (C.next x.1) ▸ h.glue_pinch _ e)
      simp [thickGlue, thickFlip, thickKind, hp, hn, -next_apply]
    · simp [thickKind, hp] at hi
  · simp [thickGlue, thickFlip, thickKind]
  · have hn : ¬ C.IsPinchDart W (C.glue (C.next x.1)) := fun e =>
      h.not_pinch_next hc x.2 (C.glue_glue (C.next x.1) ▸ h.glue_pinch _ e)
    simp [thickGlue, thickFlip, thickKind, hn, -next_apply]
  · simp [thickKind] at hi

/-- The thickened complex has separate caps. -/
theorem hasSeparateCaps_thicken (hlc : ∀ d, C.kind d = .lake → C.kind (C.flip d) ≠ .cap) :
    (C.thicken h).HasSeparateCaps := by
  refine (h.hasSteadyBridges_thicken hc hs hcap).hasSeparateCaps fun i hi => ?_
  obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
  simp only [thicken_kind, thicken_flip] at hi ⊢
  rcases u with d | x | x | x | x | x | x <;> simp only [thickKind, thickFlip] at hi ⊢
  · exact hlc d hi
  all_goals first
    | exact RegionKind.noConfusion
    | (split_ifs <;> exact RegionKind.noConfusion)

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex

