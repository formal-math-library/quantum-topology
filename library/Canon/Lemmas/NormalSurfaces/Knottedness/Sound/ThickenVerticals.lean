/-
The verticals of the bands and hubs of a thickened complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Parts
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenOld
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenSheets

/-!
# The verticals of bands and hubs

When the regions of the set are four-sided with verticals among their darts, the bands and hubs of
the thickened complex cut open along its surface are products with full ends, their verticals
being those of the set and all those of the hubs.

## Main definitions

* `PatternedComplex.IsThickenable.IsVerticalSet`: what is asked of the verticals of the set.
* `PatternedComplex.IsThickenable.verticals`: the verticals of the bands and hubs.

## Main results

* `PatternedComplex.IsThickenable.isProductSet_verticals`,
  `PatternedComplex.IsThickenable.hasFullEnds_verticals`: a product part with full ends.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

namespace ThickDart

/-- Whether a dart is a vertical of a band or a hub, for given verticals of the set. -/
def isVertical (T : Finset (Fin C.size)) : C.ThickDart W → Bool
  | .band x => decide (x.1 ∈ T)
  | .quad x => decide (x.1 ∈ T)
  | .hub _ => true
  | _ => false

/-- Whether a dart is at an end edge of a band or a hub off its surface. -/
def isEndEdge : C.ThickDart W → Bool
  | .post _ => true
  | .hubPost _ => true
  | .cover _ => true
  | _ => false

end ThickDart

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- The verticals of the set: every region has two opposite ones, they hold the bridges, at lakes
the ends are marked, and the gluing changes the side of a bridge. -/
structure IsVerticalSet (h : C.IsThickenable W) (T : Finset (Fin C.size)) : Prop where
  /-- They are in the set. -/
  subset : ∀ d ∈ T, d ∈ W
  /-- The glued dart of a vertical is one. -/
  glue_mem : ∀ d ∈ T, C.glue d ∈ T
  /-- The regions have four sides. -/
  rim : ∀ d ∈ T, C.next (C.next (C.next (C.next d))) = d
  /-- Opposite edges are verticals together. -/
  next_next_mem : ∀ d ∈ T, C.next (C.next d) ∈ T
  /-- The two verticals of a region are different. -/
  next_next_ne : ∀ d ∈ T, C.next (C.next d) ≠ d
  /-- The other two edges are no verticals. -/
  next_not_mem : ∀ d ∈ T, C.next d ∉ T
  /-- Each region has verticals. -/
  next_mem_or : ∀ d ∈ W, d ∈ T ∨ C.next d ∈ T
  /-- The bridges are verticals. -/
  pinch_mem : ∀ d, C.IsPinchDart W d → d ∈ T
  /-- At a lake the end is marked. -/
  mark_lake : ∀ d ∈ T, ¬ C.IsPinchDart W d → C.mark (C.rot (C.next d)) = true
  /-- The gluing does not lead to the other end of a bridge. -/
  mate_ne_glue : ∀ d, C.IsPinchDart W d →
    (C.unglue h.isUngluable).boundaryMate d ≠ C.glue d

variable {h} {T : Finset (Fin C.size)}

variable (h) in
/-- The verticals of the bands and hubs. -/
noncomputable def verticals (T : Finset (Fin C.size)) : Finset (Fin h.sheets.unglue.size) :=
  Finset.univ.filter fun i => ((thickEquiv h).symm i).isVertical T = true

/-- A vertical, in names. -/
theorem mem_verticals {u : C.ThickDart W} :
    thickEquiv h u ∈ h.verticals T ↔ u.isVertical T = true := by
  simp [verticals]

/-- A vertical has a name. -/
theorem exists_of_mem_verticals {i : Fin h.sheets.unglue.size} (hi : i ∈ h.verticals T) :
    ∃ u, thickEquiv h u = i ∧ u.isVertical T = true :=
  ⟨(thickEquiv h).symm i, (thickEquiv h).apply_symm_apply i, (Finset.mem_filter.1 hi).2⟩

variable (h) in
/-- The flip of the open complex, in names. -/
theorem sheets_unglue_flip (u : C.ThickDart W) :
    h.sheets.unglue.flip (thickEquiv h u) = thickEquiv h (h.thickFlip u) :=
  thicken_flip h u

variable (h) in
/-- The rim of the open complex, in names. -/
theorem sheets_unglue_next (u : C.ThickDart W) :
    h.sheets.unglue.next (thickEquiv h u) = thickEquiv h (h.thickNext u) :=
  thicken_next h u

variable (h) in
/-- The rotation of the open complex, in names. -/
theorem sheets_unglue_rot (u : C.ThickDart W) :
    h.sheets.unglue.rot (thickEquiv h u) = thickEquiv h (h.thickNext (h.thickFlip u)) :=
  thicken_rot h u

variable (h) in
/-- The gluing of the open complex, in names. -/
theorem sheets_unglue_glue (u : C.ThickDart W) : h.sheets.unglue.glue (thickEquiv h u) =
    thickEquiv h (if u.isSheet = true then u else h.thickGlue u) := by
  cases hu : u.isSheet
  · exact (h.sheets.glue_of_not_mem ((h.sheets_mem u).trans hu)).trans (thicken_glue h u)
  · exact glue_eq_self (C := h.sheets.unglue)
      (h.sheets.kind_unglue_ne_glued ((h.sheets_mem u).trans hu))

variable (h) in
/-- The kinds of the open complex, in names. -/
theorem sheets_unglue_kind (u : C.ThickDart W) : h.sheets.unglue.kind (thickEquiv h u) =
    if u.isSheet = true then .lake else h.thickKind u := by
  cases hu : u.isSheet
  · exact (h.sheets.kind_of_not_mem ((h.sheets_mem u).trans hu)).trans (thicken_kind h u)
  · exact h.sheets.kind_of_mem_unglue ((h.sheets_mem u).trans hu)

variable (hT : h.IsVerticalSet T)
include hT

/-- Two steps back along a band are two steps forward. -/
theorem before_before {x : {d // d ∈ W}} (hx : x.1 ∈ T) :
    h.before (h.before x) = h.after (h.after x) := by
  refine Subtype.ext ?_
  simp only [coe_before, coe_after]
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  exact (hT.rim _ hx).symm

/-- The dart before a vertical is none, and is at a lake. -/
theorem before_not_mem {x : {d // d ∈ W}} (hx : x.1 ∈ T) :
    (h.before x).1 ∉ T ∧ ¬ C.IsPinchDart W (h.before x).1 := by
  have h₁ : (h.before x).1 ∉ T := fun hb => by
    have := hT.next_not_mem _ hb
    rw [coe_before, Equiv.apply_symm_apply] at this
    exact this hx
  exact ⟨h₁, mt (hT.pinch_mem _) h₁⟩

/-- The glued dart of the dart after a vertical is none, and is at a lake. -/
theorem glued_after_not_mem {x : {d // d ∈ W}} (hx : x.1 ∈ T) :
    ¬ C.IsPinchDart W (C.glue (C.next x.1)) := fun hp => by
  have := hT.glue_mem _ (hT.pinch_mem _ hp)
  rw [C.glue_glue] at this
  exact hT.next_not_mem _ hx this

/-- The opposite vertical of the glued region. -/
theorem after_after_glued {x : {d // d ∈ W}} (hx : x.1 ∈ T) :
    h.after (h.after (h.glued x)) = h.glued (h.after (h.after x)) := by
  refine Subtype.ext ?_
  simp only [coe_after, coe_glued]
  have h₁ : C.next (C.glue (C.next x.1)) = C.glue x.1 :=
    C.next_glue_next _ (h.isUngluable.kind _ x.2)
  have h₂ : C.next (C.glue (C.next (C.next x.1))) = C.glue (C.next x.1) :=
    C.next_glue_next _ (h.isUngluable.kind _ (h.after x).2)
  have hr := hT.rim _ (hT.glue_mem _ (hT.next_next_mem _ hx))
  rwa [h₂, h₁] at hr

omit hT in
/-- The flip keeps the verticals. -/
theorem isVertical_thickFlip {u : C.ThickDart W} (hu : u.isVertical T = true) :
    (h.thickFlip u).isVertical T = true := by
  rcases u with d | x | x | x | x | x | x <;>
    simp_all [ThickDart.isVertical, thickFlip]

/-- The gluing of the open complex keeps the verticals. -/
theorem isVertical_openGlue {u : C.ThickDart W} (hu : u.isVertical T = true) :
    (if u.isSheet = true then u else h.thickGlue u).isVertical T = true := by
  rcases u with d | x | x | x | x | x | x <;>
    simp_all [ThickDart.isVertical, ThickDart.isSheet, thickGlue]
  · by_cases hp : C.IsPinchDart W x.1 <;> simp [hp, hu]
  · exact hT.pinch_mem _ x.2

/-- The rims at the verticals. -/
theorem rim_spec {u : C.ThickDart W} (hu : u.isVertical T = true) :
    h.thickNext (h.thickNext (h.thickNext (h.thickNext u))) = u ∧
      (h.thickNext (h.thickNext u)).isVertical T = true ∧
      h.thickNext (h.thickNext u) ≠ u ∧ (h.thickNext u).isVertical T = false := by
  rcases u with d | x | x | x | x | x | x <;>
    simp [ThickDart.isVertical] at hu
  · have hb := before_before hT hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [thickNext]
      rw [hb, before_after, before_after]
    · simp only [thickNext, hb, ThickDart.isVertical, coe_after]
      exact decide_eq_true (hT.next_next_mem _ hu)
    · simp only [thickNext, hb, ne_eq, ThickDart.band.injEq]
      exact fun e => hT.next_next_ne _ hu (congrArg Subtype.val e)
    · simpa [thickNext, ThickDart.isVertical] using
        decide_eq_false (before_not_mem hT hu).1
  · refine ⟨?_, ?_, ?_, rfl⟩
    · simp [thickNext]
    · exact decide_eq_true (hT.glue_mem _ hu)
    · simp only [thickNext, ne_eq, ThickDart.quad.injEq]
      exact fun e => (C.glue_ne_iff _).2 (h.isUngluable.kind _ x.2) (congrArg Subtype.val e)
  · refine ⟨?_, rfl, ?_, rfl⟩
    · simp [thickNext]
    · simp only [thickNext, ne_eq, ThickDart.hub.injEq]
      exact fun e => (C.glue_ne_iff _).2 (h.isUngluable.kind _ x.2.1) (congrArg Subtype.val e)

/-- Beside a vertical the ends are lakes. -/
theorem end_spec {u : C.ThickDart W} (hu : u.isVertical T = true) :
    (h.thickFlip (h.thickNext u)).isSheet = false ∧
      h.thickKind (h.thickFlip (h.thickNext u)) = .lake := by
  rcases u with d | x | x | x | x | x | x <;>
    simp [ThickDart.isVertical] at hu
  · exact ⟨rfl, by simp [thickNext, thickFlip, thickKind, (before_not_mem hT hu).2,
      -coe_before]⟩
  · refine ⟨rfl, ?_⟩
    simp only [thickNext, thickFlip, thickKind, coe_glued, coe_after]
    exact if_neg (glued_after_not_mem hT hu)
  · exact ⟨rfl, rfl⟩

/-- The gluing keeps the verticals of the bands and hubs. -/
theorem glue_mem_verticals : ∀ i ∈ h.verticals T, h.sheets.unglue.glue i ∈ h.verticals T := by
  intro i hi
  obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
  rw [sheets_unglue_glue, mem_verticals]
  exact isVertical_openGlue hT hu

/-- **The bands and hubs are a product part.** -/
theorem isProductSet_verticals : h.sheets.unglue.IsProductSet (h.verticals T) where
  flip_mem i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_flip, mem_verticals]
    exact isVertical_thickFlip hu
  rim i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_next, sheets_unglue_next, sheets_unglue_next, sheets_unglue_next]
    exact congrArg _ (rim_spec hT hu).1
  next_next_mem i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_next, sheets_unglue_next, mem_verticals]
    exact (rim_spec hT hu).2.1
  next_next_ne i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_next, sheets_unglue_next]
    exact fun e => (rim_spec hT hu).2.2.1 ((thickEquiv h).injective e)
  next_not_mem i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_next, mem_verticals, (rim_spec hT hu).2.2.2]
    exact Bool.false_ne_true
  kind_end i hi := by
    obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
    rw [sheets_unglue_next, sheets_unglue_flip, sheets_unglue_kind,
      if_neg (by simp [(end_spec hT hu).1])]
    exact (end_spec hT hu).2
  glue_mem i hi _ := glue_mem_verticals hT i hi

omit hT in
/-- A band off the bridges meets its quad in a seam of the open complex. -/
theorem mark_band {x : {d // d ∈ W}} (hp : ¬ C.IsPinchDart W x.1) :
    h.sheets.unglue.mark (thickEquiv h (.band x)) = true := by
  refine (mark_unglue _ _).2 (Or.inr ⟨thickEquiv h (.band x), thickEquiv h (.quad x),
    Setoid.refl' _ _, ?_, of_decide_eq_true (h.sheets_mem (.band x)),
    of_decide_eq_false (h.sheets_mem (.quad x)), ?_⟩)
  · exact h.circle_thickFlip (.band x)
  · exact (thicken_kind h _).trans (if_neg hp)

omit hT in
/-- The ends of bands and hubs off the surface keep their marks. -/
theorem mark_endEdge {u : C.ThickDart W} (hu : u.isEndEdge = true) :
    h.sheets.unglue.mark (thickEquiv h u) = h.thickMark u := by
  rw [Bool.eq_iff_iff]
  refine (mark_unglue _ _).trans ⟨?_, fun hm => Or.inl ((thicken_mark h u).trans hm)⟩
  rintro (hm | ⟨a, b, ha, -, haW, -, -⟩)
  · rwa [thicken_mark] at hm
  · have key : ∀ i, (((thickEquiv h).symm (h.sheets.unglue.flip i)).isEndEdge =
        ((thickEquiv h).symm i).isEndEdge) ∧
        (((thickEquiv h).symm (h.sheets.unglue.glue i)).isEndEdge =
          ((thickEquiv h).symm i).isEndEdge) := fun i => by
      obtain ⟨v, rfl⟩ := (thickEquiv h).surjective i
      rw [sheets_unglue_flip, sheets_unglue_glue]
      simp only [symm_apply_apply]
      rcases v with d | x | x | x | x | x | x
      · refine ⟨rfl, ?_⟩
        by_cases hd : d ∈ W <;> simp [ThickDart.isSheet, thickGlue, hd, ThickDart.isEndEdge]
      all_goals refine ⟨rfl, ?_⟩
      all_goals simp only [ThickDart.isSheet, thickGlue]
      all_goals split_ifs <;> rfl
    have e := (circleSetoid_le (r := Setoid.ker fun i => ((thickEquiv h).symm i).isEndEdge)
      (fun i => (key i).1.symm) (fun i => (key i).2.symm)) ha
    change ((thickEquiv h).symm (thickEquiv h u)).isEndEdge =
      ((thickEquiv h).symm a).isEndEdge at e
    obtain ⟨v, rfl⟩ := (thickEquiv h).surjective a
    rw [symm_apply_apply, symm_apply_apply, hu] at e
    have hs : v.isSheet = true := (h.sheets_mem v).symm.trans (decide_eq_true haW)
    rcases v with d | x | x | x | x | x | x <;>
      simp [ThickDart.isEndEdge, ThickDart.isSheet] at e hs

/-- **The ends of the bands and hubs are full.** -/
theorem hasFullEnds_verticals : h.sheets.unglue.HasFullEnds (h.verticals T) := by
  intro i hi
  obtain ⟨u, rfl, hu⟩ := exists_of_mem_verticals hi
  rw [sheets_unglue_next, sheets_unglue_kind]
  rcases u with d | x | x | x | x | x | x <;>
    simp [ThickDart.isVertical] at hu
  · simp only [thickNext]
    rw [mark_band (before_not_mem hT hu).2]
    simp [ThickDart.isSheet]
  · simp only [thickNext]
    rw [mark_endEdge (u := .post x) rfl]
    by_cases hp : C.IsPinchDart W x.1
    · simp [thickMark, thickKind, ThickDart.isSheet, hp, h.mark_pinch _ hp, -next_apply]
    · simp [thickMark, thickKind, ThickDart.isSheet, hp, hT.mark_lake _ hu hp, -next_apply]
  · simp only [thickNext]
    rw [mark_endEdge (u := .hubPost (h.pinchGlued x)) rfl]
    simp [thickMark, thickKind, ThickDart.isSheet]

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
