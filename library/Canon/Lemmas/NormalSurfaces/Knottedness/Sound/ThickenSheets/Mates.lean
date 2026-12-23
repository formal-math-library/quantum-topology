/-
The bands of a thickened complex meet the old cells in a proper surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Thicken
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Unglue

/-!
# The mates in the surface of a thickened complex

The regions of the set and the bands glued to them make a surface in the thickened complex, the
old cells on one side. This file defines it and finds the mate of each of its corners.

## Main definitions

* `PatternedComplex.IsThickenable.sheets`: the surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

namespace ThickDart

/-- Whether a dart is of the surface. -/
def isSheet : C.ThickDart W → Bool
  | .old d => decide (d ∈ W)
  | .band _ => true
  | _ => false

/-- Whether a dart is old. -/
def isOld : C.ThickDart W → Bool
  | .old _ => true
  | _ => false

end ThickDart

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- At no corner does the rim of a region go from one bridge to another. -/
theorem not_pinch_next (h : C.IsThickenable W) (hc : C.IsVertexCapped) {d : Fin C.size} (hd :
    C.IsPinchDart W d) :
    ¬ C.IsPinchDart W (C.next d) := fun hn => by
  rcases hc (C.next d) with e | e | e
  · exact e (h.isUngluable.kind _ hn.1)
  · exact e (by rw [kind_rot]; exact hn.2)
  · exact e (by rw [next_apply, C.rot_rot_rot]; exact hd.2)

/-- The surface of the thickened complex: the regions of the set and the bands. -/
noncomputable def sheets : (C.thicken h).Sheets where
  carrier := Finset.univ.filter fun i => ((thickEquiv h).symm i).isSheet = true
  isUngluable := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
      obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, symm_apply_apply, thicken_next,
        thicken_glue, thicken_kind] at hi ⊢ <;>
      rcases u with d | x | x | x | x | x | x <;>
      simp_all [ThickDart.isSheet, thickNext, thickGlue, thickKind, h.isUngluable.next_mem_iff,
        h.isUngluable.kind, -next_apply]
  side i := ((thickEquiv h).symm i).isOld
  side_next i hi := by
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [thicken_next, symm_apply_apply, symm_apply_apply]
    rcases u with d | x | x | x | x | x | x <;> rfl
  side_glue i hi := by
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, symm_apply_apply] at hi
    rw [thicken_glue, symm_apply_apply, symm_apply_apply]
    rcases u with d | x | x | x | x | x | x <;>
      simp_all [ThickDart.isSheet, ThickDart.isOld, thickGlue]

/-- The darts of the surface. -/
@[simp]
theorem sheets_mem (u : C.ThickDart W) : h.sheets.mem (thickEquiv h u) = u.isSheet := by
  simp [Sheets.mem, sheets]

/-- The side of a dart. -/
@[simp]
theorem sheets_side (u : C.ThickDart W) : h.sheets.side (thickEquiv h u) = u.isOld := by
  simp [sheets]

/-- An edge of a thickened cell in the open complex. -/
theorem circle_thickFlip (u : C.ThickDart W) :
    circleSetoid h.sheets.unglue.flip h.sheets.unglue.glue (thickEquiv h u)
      (thickEquiv h (h.thickFlip u)) :=
  thicken_flip h u ▸ circleSetoid_left h.sheets.unglue.flip h.sheets.unglue.glue (thickEquiv h u)

/-- A gluing of the open complex. -/
theorem circle_thickGlue {u : C.ThickDart W} (hu : u.isSheet = false) :
    circleSetoid h.sheets.unglue.flip h.sheets.unglue.glue (thickEquiv h u)
      (thickEquiv h (h.thickGlue u)) := by
  have e : h.sheets.unglue.glue (thickEquiv h u) = thickEquiv h (h.thickGlue u) :=
    (h.sheets.glue_of_not_mem ((h.sheets_mem u).trans hu)).trans (thicken_glue h u)
  exact e ▸ circleSetoid_right h.sheets.unglue.flip h.sheets.unglue.glue (thickEquiv h u)

/-- The darts in the boundary of the open complex. -/
theorem kind_open_ne {u : C.ThickDart W} (hu : u.isSheet = true ∨ h.thickKind u ≠ .glued) :
    h.sheets.unglue.kind (thickEquiv h u) ≠ .glued := by
  cases hs : u.isSheet
  · rw [h.sheets.kind_of_not_mem ((h.sheets_mem u).trans hs), thicken_kind]
    exact hu.resolve_left (by simp [hs])
  · exact h.sheets.kind_unglue_ne_glued ((h.sheets_mem u).trans hs)

/-- The other dart in the boundary is found on the edge. -/
theorem openMate_eq {u v : C.ThickDart W} (hu : u.isSheet = true ∨ h.thickKind u ≠ .glued)
    (hv : v.isSheet = true ∨ h.thickKind v ≠ .glued) (hne : v ≠ u)
    (hc : circleSetoid h.sheets.unglue.flip h.sheets.unglue.glue (thickEquiv h u)
      (thickEquiv h v)) :
    h.sheets.openMate (thickEquiv h u) = thickEquiv h v :=
  ((eq_or_eq_boundaryMate (C := h.sheets.unglue) (h.kind_open_ne hu) (h.kind_open_ne hv)
    hc).resolve_left fun e => hne ((thickEquiv h).injective e)).symm

/-- The old darts are paired as in the complex cut open along the set. -/
theorem openMate_old (d : Fin C.size) :
    h.sheets.openMate (thickEquiv h (.old d)) =
      thickEquiv h (.old ((C.unglue h.isUngluable).boundaryMate d)) := by
  have hk : ∀ x : Fin C.size, (C.unglue h.isUngluable).kind x ≠ .glued →
      (ThickDart.old x : C.ThickDart W).isSheet = true ∨ h.thickKind (.old x) ≠ .glued := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl (decide_eq_true hxW)
    · exact Or.inr (by rwa [kind_unglue_of_not_mem _ hxW] at hx)
  by_cases hd : (C.unglue h.isUngluable).kind d = .glued
  · have hdW : d ∉ W := fun hdW => by rw [kind_unglue_of_mem _ hdW] at hd; cases hd
    rw [boundaryMate_of_glued hd]
    refine boundaryMate_of_glued (C := h.sheets.unglue) ?_
    rw [h.sheets.kind_of_not_mem ((h.sheets_mem (.old d)).trans (decide_eq_false hdW)),
        thicken_kind]
    exact (kind_unglue_of_not_mem _ hdW).symm.trans hd
  refine h.openMate_eq (hk d hd) (hk _ (kind_boundaryMate_ne hd))
    (fun e => boundaryMate_ne (C := C.unglue h.isUngluable) hd
      (ThickDart.old.inj (C := C) e)) ?_
  refine circleSetoid_le (α := ⇑(C.unglue h.isUngluable).flip) (τ := ⇑(C.unglue h.isUngluable).glue)
    (r := Setoid.comap (fun z : Fin C.size => thickEquiv h (.old z))
      (circleSetoid h.sheets.unglue.flip h.sheets.unglue.glue))
    (fun x => h.circle_thickFlip (.old x)) (fun x => ?_) (circleSetoid_boundaryMate (C :=
      C.unglue h.isUngluable) d)
  change Fin C.size at x
  change circleSetoid _ _ (thickEquiv h (.old x)) (thickEquiv h (.old (h.isUngluable.keptGlue x)))
  rw [IsUngluable.keptGlue_apply]
  split_ifs with hx
  · exact Setoid.refl' _ _
  · have := h.circle_thickGlue (u := .old x) (decide_eq_false hx)
    rwa [thickGlue, dif_neg hx] at this

/-- Turning at an old corner. -/
theorem openTurn_old (d : Fin C.size) :
    h.sheets.openTurn (thickEquiv h (.old d)) =
      thickEquiv h (.old (C.next ((C.unglue h.isUngluable).boundaryMate d))) := by
  rw [Sheets.openTurn_apply, openMate_old, thicken_next]
  rfl

/-- Off the bridges the edge of a region of the set leads to the region beyond. -/
theorem boundaryMate_flip {d : Fin C.size} (hd : d ∈ W) (hp : ¬ C.IsPinchDart W d) :
    (C.unglue h.isUngluable).boundaryMate d = C.flip d := by
  have hf : C.kind (C.flip d) ≠ .glued := fun e => hp ⟨hd, e⟩
  refine ((eq_or_eq_boundaryMate (C := C.unglue h.isUngluable) (e := C.flip d) ?_ ?_
    (circleSetoid_left _ _ d)).resolve_left (C.flip_ne d)).symm
  · rw [kind_unglue_of_mem _ hd]; exact RegionKind.noConfusion
  · rwa [kind_unglue_of_not_mem _ (h.isUngluable.not_mem hf)]

/-- Across a bridge a band leads to the band at the other end. -/
theorem openMate_band_pinch (x : {d // C.IsPinchDart W d}) :
    h.sheets.openMate (thickEquiv h (.band ⟨x.1, x.2.1⟩)) =
      thickEquiv h (.band ⟨h.pinchMate x, (h.pinchMate x).2.1⟩) := by
  set m := h.pinchMate x
  refine h.openMate_eq (Or.inl rfl) (Or.inl rfl)
    (fun e => h.pinchMate_ne x (Subtype.ext
      (congrArg (Subtype.val : {d // d ∈ W} → _) (ThickDart.band.inj e)))) ?_
  have h₁ := h.circle_thickFlip (.band ⟨x.1, x.2.1⟩)
  have h₂ := h.circle_thickGlue (u := .quad ⟨x.1, x.2.1⟩) rfl
  have h₃ := h.circle_thickFlip (.hub x)
  have h₄ := h.circle_thickGlue (u := .hub m) rfl
  have h₅ := h.circle_thickFlip (.quad ⟨m.1, m.2.1⟩)
  rw [thickGlue, dif_pos x.2] at h₂
  exact Setoid.trans' _ h₁ (Setoid.trans' _ h₂ (Setoid.trans' _ h₃ (Setoid.trans' _ h₄ h₅)))

/-- Off the bridges a band leads to its quad. -/
theorem openMate_band_of_not_pinch (x : {d // d ∈ W}) (hp : ¬ C.IsPinchDart W x.1) :
    h.sheets.openMate (thickEquiv h (.band x)) = thickEquiv h (.quad x) :=
  h.openMate_eq (Or.inl rfl) (Or.inr (by simp [thickKind, hp]))
    (by simp) (h.circle_thickFlip (.band x))

/-- Off the bridges a quad leads to its band. -/
theorem openMate_quad_of_not_pinch (x : {d // d ∈ W}) (hp : ¬ C.IsPinchDart W x.1) :
    h.sheets.openMate (thickEquiv h (.quad x)) = thickEquiv h (.band x) := by
  rw [← h.openMate_band_of_not_pinch x hp, Sheets.openMate_openMate]

/-- Off the bridges an upright leads to the one behind it. -/
theorem openMate_post_of_not_pinch (x : {d // d ∈ W}) (hx : ¬ C.IsPinchDart W x.1)
    (hn : ¬ C.IsPinchDart W (C.next x.1)) :
    h.sheets.openMate (thickEquiv h (.post x)) =
      thickEquiv h (.post (h.glued (h.after x))) := by
  refine h.openMate_eq (Or.inr (by simp [thickKind, hx]))
    (Or.inr ?_) (h.thickFlip_ne (.post x)) (h.circle_thickFlip (.post x))
  have : ¬ C.IsPinchDart W (C.glue (C.next x.1)) := fun e => hn
    (C.glue_glue (C.next x.1) ▸ h.glue_pinch _ e)
  simp [thickKind, this, -next_apply]

/-- At a bridge an upright leads to the end of the hub. -/
theorem openMate_post_of_pinch (x : {d // d ∈ W}) (hx : ¬ C.IsPinchDart W x.1)
    (hn : C.IsPinchDart W (C.next x.1)) :
    h.sheets.openMate (thickEquiv h (.post x)) =
      thickEquiv h (.cover (h.pinchGlued ⟨C.next x.1, hn⟩)) := by
  set y := h.pinchGlued ⟨C.next x.1, hn⟩
  refine h.openMate_eq (Or.inr (by simp [thickKind, hx]))
    (Or.inr (by simp [thickKind])) (by simp) ?_
  have h₁ := h.circle_thickFlip (.post x)
  have h₂ := h.circle_thickGlue (u := .post (h.glued (h.after x))) rfl
  have h₃ := h.circle_thickFlip (.hubPost y)
  rw [thickGlue, dif_pos (show C.IsPinchDart W (h.glued (h.after x)).1 from y.2)] at h₂
  exact Setoid.trans' _ h₁ (Setoid.trans' _ h₂ h₃)

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
