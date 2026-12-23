/-
Ungluing regions of a patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.ChainEnd
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex

/-!
# Ungluing regions

A set of glued regions that holds with each region the one glued to it is unglued: its regions
become lakes. An edge is split where the cells round it are no longer glued. An edge of the new
complex is marked when it was marked or when a new lake meets an old one at it.

## Main definitions

* `PatternedComplex.IsUngluable`: the sets of darts that may be unglued.
* `PatternedComplex.unglue`: the complex with these regions unglued.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex)

/-- The kinds after the regions of a set become lakes. -/
def unglueKind (W : Finset (Fin C.size)) (d : Fin C.size) : RegionKind :=
  if d ∈ W then .lake else C.kind d

/-- A set of darts that consists of whole glued regions and holds with each the glued one. -/
structure IsUngluable (W : Finset (Fin C.size)) : Prop where
  /-- The regions are glued. -/
  kind : ∀ d ∈ W, C.kind d = .glued
  /-- The regions are whole. -/
  next_mem : ∀ d ∈ W, C.next d ∈ W
  /-- The partners are in the set. -/
  glue_mem : ∀ d ∈ W, C.glue d ∈ W

namespace IsUngluable

variable {C} {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
include hW

/-- A dart is in the set exactly when its partner is. -/
theorem glue_mem_iff (d : Fin C.size) : C.glue d ∈ W ↔ d ∈ W :=
  ⟨fun h => C.glue_glue d ▸ hW.glue_mem _ h, hW.glue_mem d⟩

/-- A dart is in the set exactly when the next one along its rim is. -/
theorem next_mem_iff (d : Fin C.size) : C.next d ∈ W ↔ d ∈ W := by
  refine ⟨fun h => ?_, hW.next_mem d⟩
  obtain ⟨n, hn⟩ := (Perm.SameCycle.refl C.next d).apply_left.exists_nat_pow_eq
  have key : ∀ m, (C.next ^ m) (C.next d) ∈ W := fun m => by
    induction m with
    | zero => exact h
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hW.next_mem _ ih
  exact hn ▸ key n

/-- The gluing off the set. -/
def keptGlue : Perm (Fin C.size) :=
  Function.Involutive.toPerm (fun d => if d ∈ W then d else C.glue d) fun d => by
    by_cases h : d ∈ W
    · simp [h]
    · simp [h, hW.glue_mem_iff, C.glue_glue]

/-- The gluing off the set, spelt out. -/
theorem keptGlue_apply (d : Fin C.size) : hW.keptGlue d = if d ∈ W then d else C.glue d :=
  rfl

/-- The gluing off the set fixes exactly what was fixed and the set. -/
theorem keptGlue_eq_self_iff (d : Fin C.size) :
    hW.keptGlue d = d ↔ d ∈ W ∨ C.kind d ≠ .glued := by
  rw [keptGlue_apply]
  by_cases h : d ∈ W
  · simp [h]
  · simp [h, ← C.glue_ne_iff]

/-- Two darts are of one edge of the unglued complex. -/
def splitEdgeSetoid : Setoid (Fin C.size) :=
  circleSetoid C.flip hW.keptGlue

/-- Applying the gluing off the set twice does nothing. -/
theorem keptGlue_keptGlue (d : Fin C.size) : hW.keptGlue (hW.keptGlue d) = d := by
  simp only [keptGlue_apply]
  by_cases h : d ∈ W
  · simp [h]
  · simp [h, hW.glue_mem_iff, C.glue_glue]

/-- An edge is marked after ungluing when it was, or when a new lake meets an old one at it. -/
def IsUnglueMarked (d : Fin C.size) : Prop :=
  C.mark d = true ∨ ∃ x y, hW.splitEdgeSetoid d x ∧ hW.splitEdgeSetoid d y ∧
    x ∈ W ∧ y ∉ W ∧ C.kind y = .lake

/-- The marks belong to the edges of the unglued complex. -/
theorem isUnglueMarked_congr {d e : Fin C.size} (h : hW.splitEdgeSetoid d e)
    (hm : C.mark e = C.mark d) : hW.IsUnglueMarked e ↔ hW.IsUnglueMarked d := by
  simp only [IsUnglueMarked, hm]
  exact or_congr_right ⟨fun ⟨x, y, hx, hy, r⟩ => ⟨x, y, hW.splitEdgeSetoid.trans' h hx,
      hW.splitEdgeSetoid.trans' h hy, r⟩, fun ⟨x, y, hx, hy, r⟩ => ⟨x, y,
      hW.splitEdgeSetoid.trans' (hW.splitEdgeSetoid.symm' h) hx,
      hW.splitEdgeSetoid.trans' (hW.splitEdgeSetoid.symm' h) hy, r⟩⟩

/-- A cap meets no new lake that meets an old one. -/
theorem not_isUnglueMarked_cap {d : Fin C.size} (hd : C.kind d = .cap) :
    ¬ hW.IsUnglueMarked d := by
  have hdW : d ∉ W := fun h => by simp [hW.kind d h] at hd
  rintro (h | ⟨x, y, hdx, hdy, hx, hy, hk⟩)
  · exact C.kind_ne_cap_of_mark d h hd
  · have hf : hW.keptGlue d = d := (hW.keptGlue_eq_self_iff d).2 (.inr (by simp [hd]))
    have hfg := hW.keptGlue_keptGlue
    obtain rfl := (eq_or_eq_chainEnd C.flip_flip C.flip_ne hfg hf
      ((hW.keptGlue_eq_self_iff x).2 (.inl hx)) hdx).resolve_left (fun e => hdW (e ▸ hx))
    rcases eq_or_eq_chainEnd C.flip_flip C.flip_ne hfg hf
      ((hW.keptGlue_eq_self_iff y).2 (.inr (by simp [hk]))) hdy with rfl | rfl
    · simp [hd] at hk
    · exact hy hx

end IsUngluable

open scoped Classical in
/-- The complex with the regions of an ungluable set turned into lakes. -/
noncomputable def unglue {W : Finset (Fin C.size)} (hW : C.IsUngluable W) : PatternedComplex where
  size := C.size
  rot := C.rot
  flip := C.flip
  kind := C.unglueKind W
  glue := hW.keptGlue
  mark d := decide (hW.IsUnglueMarked d)
  rot_rot_rot := C.rot_rot_rot
  rot_ne := C.rot_ne
  flip_flip := C.flip_flip
  flip_ne := C.flip_ne
  kind_next d := by
    have h : C.rot (C.flip d) ∈ W ↔ d ∈ W := hW.next_mem_iff d
    simp only [unglueKind, h, C.kind_next]
  glue_glue := hW.keptGlue_keptGlue
  glue_ne_iff d := by
    rw [ne_eq, hW.keptGlue_eq_self_iff]
    by_cases h : d ∈ W <;> simp [unglueKind, h]
  kind_glue d := by
    by_cases h : d ∈ W <;>
      simp [unglueKind, IsUngluable.keptGlue_apply, h, hW.glue_mem_iff, C.kind_glue]
  next_glue_next d hd := by
    by_cases h : d ∈ W
    · simp [unglueKind, h] at hd
    · have h' : C.rot (C.flip d) ∉ W := fun e => h ((hW.next_mem_iff d).1 e)
      simp only [IsUngluable.keptGlue_apply, h, h', if_false]
      exact C.next_glue_next d (by simpa [unglueKind, h] using hd)
  glue_not_sameCycle d hd := by
    by_cases h : d ∈ W
    · simp [unglueKind, h] at hd
    · simp only [IsUngluable.keptGlue_apply, h, if_false]
      exact C.glue_not_sameCycle d (by simpa [unglueKind, h] using hd)
  mark_flip d := by
    simp only [decide_eq_decide]
    exact hW.isUnglueMarked_congr (circleSetoid_left _ _ d) (C.mark_flip d)
  mark_glue d := by
    simp only [decide_eq_decide]
    refine hW.isUnglueMarked_congr (circleSetoid_right _ _ d) ?_
    rw [hW.keptGlue_apply]
    split_ifs
    exacts [rfl, C.mark_glue d]
  kind_ne_cap_of_mark d hd hc := by
    simp only [decide_eq_true_eq] at hd
    refine hW.not_isUnglueMarked_cap ?_ hd
    by_cases h : d ∈ W
    · simp [unglueKind, h] at hc
    · simpa [unglueKind, h] using hc

section unglue

variable {C} {W : Finset (Fin C.size)} (hW : C.IsUngluable W)

/-- The darts of the unglued regions are lakes. -/
theorem kind_unglue_of_mem {d : Fin C.size} (h : d ∈ W) : (C.unglue hW).kind d = .lake :=
  if_pos h

/-- The other darts keep their kinds. -/
theorem kind_unglue_of_not_mem {d : Fin C.size} (h : d ∉ W) :
    (C.unglue hW).kind d = C.kind d :=
  if_neg h

/-- The gluing after ungluing. -/
theorem glue_unglue (d : Fin C.size) :
    (C.unglue hW).glue d = if d ∈ W then d else C.glue d :=
  rfl

open scoped Classical in
/-- The marks after ungluing. -/
theorem mark_unglue (d : Fin C.size) :
    (C.unglue hW).mark d = true ↔ hW.IsUnglueMarked d :=
  decide_eq_true_iff

/-- Old marks stay. -/
theorem mark_unglue_of_mark {d : Fin C.size} (h : C.mark d = true) :
    (C.unglue hW).mark d = true :=
  (mark_unglue hW d).2 (.inl h)

end unglue

end NormalSurfaces.Knottedness.PatternedComplex
