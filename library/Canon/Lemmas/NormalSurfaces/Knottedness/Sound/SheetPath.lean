/-
Paths inside the copies of a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Unglue

/-!
# Paths in the sheets

A path in one copy of the surface crosses inner edges only. The gluing carries it to a path in the
other copy, whose value in the open complex is that of the mirrored potentials. Where closed paths
in the sheets that are null in the open complex are null in the faces, both ways into the group of
the open complex are injective on the values of closed paths.

## Main definitions

* `PatternedComplex.Sheets.IsSheetPath`, `PatternedComplex.Sheets.loopValues`,
  `PatternedComplex.Sheets.IsProper.mirrorHom`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- The gluing carries regions to regions. -/
theorem SameRegion.glue {x y : Fin C.size} (h : C.SameRegion x y) :
    C.SameRegion (C.glue x) (C.glue y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine (ih ⟨n, by simp⟩).trans ?_
    rw [pow_succ', Perm.mul_apply]
    set z := (C.next ^ n) x
    by_cases hz : C.kind z = .glued
    · refine Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one]
      exact C.next_glue_next z hz
    · have hz' : C.kind (C.next z) ≠ .glued := (kind_next_ne_iff z).2 hz
      rw [C.glue_eq_self hz, C.glue_eq_self hz']
      exact ⟨1, by simp⟩

namespace Sheets

variable (S : C.Sheets)

/-- A path that stays in the surface. -/
def IsSheetPath (x : Fin C.size) (l : List (Fin C.size)) (y : Fin C.size) : Prop :=
  S.unglue.IsPath x l y ∧ ∀ d ∈ l, S.mem d = true ∧ S.mem (S.openMate d) = true

variable {S}

/-- A path in the surface from a region to itself. -/
theorem isSheetPath_nil {x y : Fin C.size} (h : C.SameRegion x y) : S.IsSheetPath x [] y :=
  ⟨h, by simp⟩

/-- One crossing of an inner edge. -/
theorem isSheetPath_single {x : Fin C.size} (hx : S.mem x = true)
    (hx' : S.mem (S.openMate x) = true) : S.IsSheetPath x [x] (S.openMate x) :=
  ⟨⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩, by simp [hx, hx']⟩

/-- Paths in the surface one after the other. -/
theorem IsSheetPath.append {x y z : Fin C.size} {l m : List (Fin C.size)}
    (hl : S.IsSheetPath x l y) (hm : S.IsSheetPath y m z) : S.IsSheetPath x (l ++ m) z :=
  ⟨hl.1.append hm.1, fun d hd => (List.mem_append.1 hd).elim (hl.2 d) (hm.2 d)⟩

/-- The end may be moved in its region. -/
theorem IsSheetPath.congr_right {x y y' : Fin C.size} {l : List (Fin C.size)}
    (h : C.SameRegion y y') (hl : S.IsSheetPath x l y) : S.IsSheetPath x l y' :=
  ⟨hl.1.congr_right (C := S.unglue) h, hl.2⟩

/-- A path in the surface backwards. -/
theorem IsSheetPath.reverse {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsSheetPath x l y) : S.IsSheetPath y (S.unglue.revPath l) x := by
  refine ⟨hl.1.reverse, fun d hd => ?_⟩
  simp only [revPath, List.mem_reverse, List.mem_map] at hd
  obtain ⟨e, he, rfl⟩ := hd
  refine ⟨(hl.2 e he).2, ?_⟩
  change S.mem (S.openMate (S.openMate e)) = true
  rw [S.openMate_openMate]
  exact (hl.2 e he).1

/-- The value of a path in the surface backwards. -/
theorem IsProper.faceValue_revPath (hS : S.IsProper) {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsSheetPath x l y) :
    S.unglue.faceValue (S.unglue.revPath l) = (S.unglue.faceValue l)⁻¹ :=
  walkValue_revPath _ fun d hd => S.unglue.faceCochain.crossing_mate d
    (S.kind_unglue_ne_glued (hl.2 d hd).1) (hS.mark_inner d (hl.2 d hd).1 (hl.2 d hd).2)

/-- Closed paths in the surface are walks without marks. -/
theorem IsProper.isWalk_of_isSheetPath (hS : S.IsProper) {x : Fin C.size}
    {l : List (Fin C.size)} (hl : S.IsSheetPath x l x) :
    S.unglue.IsWalk l ∧ ∀ d ∈ l, S.unglue.mark d = false :=
  ⟨isWalk_iff.2 ⟨fun d hd => S.kind_of_mem_unglue (hl.2 d hd).1, Or.inr ⟨x, hl.1⟩⟩,
    fun d hd => hS.mark_inner d (hl.2 d hd).1 (hl.2 d hd).2⟩

/-- The gluing carries paths in the surface to the other copy. -/
theorem IsSheetPath.glue (hS : S.IsProper) {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsSheetPath x l y) : S.IsSheetPath (C.glue x) (l.map C.glue) (C.glue y) := by
  induction l generalizing x with
  | nil => exact isSheetPath_nil (SameRegion.glue hl.1)
  | cons d l ih =>
    obtain ⟨⟨hxd, hpath⟩, hin⟩ := hl
    rw [List.forall_mem_cons] at hin
    obtain ⟨⟨hd, hd'⟩, hin⟩ := hin
    have hm := ih (x := S.openMate d) ⟨hpath, hin⟩
    rw [← hS.mate_glue d hd hd'] at hm
    refine ⟨⟨SameRegion.glue (C := C) hxd, hm.1⟩, ?_⟩
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨⟨(S.mem_glue d).trans hd, (hS.mem_openMate_glue d hd).trans hd'⟩, hm.2⟩

/-- The gluing twice keeps a list. -/
theorem map_glue_map_glue (l : List (Fin C.size)) : (l.map C.glue).map C.glue = l := by
  simp [Function.comp_def, C.glue_glue]

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- The homomorphism from the group of the faces that mirrors the surface. -/
noncomputable def mirrorHom : S.unglue.FacePi →* S.unglue.Pi :=
  (S.mirror hS S.unglue.piCochain.toFaceCochain).hom

/-- Mirroring sends the value of a path to that of the glued path. -/
theorem hom_mirror_faceValue {H : Type*} [Group H] (c : S.unglue.FaceCochain H) {x y : Fin C.size}
    {l : List (Fin C.size)} (hl : S.IsSheetPath x l y) :
    (S.mirror hS c).hom (S.unglue.faceValue l) = S.unglue.walkValue c.corner (l.map C.glue) := by
  rw [faceValue, map_walkValue]
  simp only [FaceCochain.hom_corner, walkValue, List.map_map]
  congr 1
  exact List.map_congr_left fun d hd => crossing_mirrorCorner hS c (hl.2 d hd).1 (hl.2 d hd).2

/-- The mirrored value of a path is the value of the glued path. -/
theorem mirrorHom_faceValue {x y : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsSheetPath x l y) :
    hS.mirrorHom (S.unglue.faceValue l) = S.unglue.piValue (l.map C.glue) :=
  hS.hom_mirror_faceValue _ hl

/-- The values of the closed paths in the surface at a region. -/
noncomputable def loopValues (x : Fin C.size) : Subgroup S.unglue.FacePi where
  carrier := {P | ∃ l, S.IsSheetPath x l x ∧ S.unglue.faceValue l = P}
  one_mem' := ⟨[], isSheetPath_nil (Perm.SameCycle.refl _ _), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨l ++ m, hl.append hm, faceValue_append (C := S.unglue) l m⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨_, hl.reverse, hS.faceValue_revPath hl⟩

/-- A closed path in the surface that is null in the open complex is null in the faces. -/
theorem faceValue_eq_one (hD : S.unglue.IsPiUseful) {x : Fin C.size} {l : List (Fin C.size)}
    (hl : S.IsSheetPath x l x) (h : S.unglue.piValue l = 1) : S.unglue.faceValue l = 1 := by
  obtain ⟨hw, hm⟩ := hS.isWalk_of_isSheetPath hl
  have h0 : l.countP S.unglue.mark = 0 :=
    List.countP_eq_zero.2 fun d hd => by rw [hm d hd]; exact Bool.false_ne_true
  cases hD l hw (by omega) h with
  | null _ hv => exact hv
  | @line n d _ _ _ _ _ he hd _ _ _ _ _ =>
    have hmem : d ∈ l.rotate n := by rw [he]; simp
    exact absurd ((hm d (List.mem_rotate.1 hmem)).symm.trans hd) Bool.false_ne_true
  | tripod n d _ _ _ _ he hd _ _ _ =>
    have hmem : d 0 ∈ l.rotate n := by rw [he]; simp
    exact absurd ((hm (d 0) (List.mem_rotate.1 hmem)).symm.trans (hd 0)) Bool.false_ne_true

/-- The group of closed paths goes injectively to the open complex. -/
theorem injective_piOfFace (hD : S.unglue.IsPiUseful) (x : Fin C.size) :
    Function.Injective (S.unglue.piOfFace.comp (hS.loopValues x).subtype) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨_, l, hl, rfl⟩ h
  refine Subtype.ext (hS.faceValue_eq_one hD hl ?_)
  rw [← piOfFace_faceValue]
  exact h

/-- So it does through the mirror. -/
theorem injective_mirrorHom (hD : S.unglue.IsPiUseful) (x : Fin C.size) :
    Function.Injective (hS.mirrorHom.comp (hS.loopValues x).subtype) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨_, l, hl, rfl⟩ h
  refine Subtype.ext ?_
  have hm := hS.faceValue_eq_one hD (hl.glue hS) ((hS.mirrorHom_faceValue hl).symm.trans h)
  have := congrArg (S.mirror hS S.unglue.faceCochain).hom hm
  rw [hS.hom_mirror_faceValue _ (hl.glue hS), map_glue_map_glue, map_one] at this
  exact this

end IsProper

end Sheets

end NormalSurfaces.Knottedness.PatternedComplex
