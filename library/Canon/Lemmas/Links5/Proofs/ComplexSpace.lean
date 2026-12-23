/-
The space of a patterned complex, and how near its points are to a set of regions.
-/
import Canon.Lemmas.Links5.Proofs.FlagLevel
import Canon.Lemmas.NormalSurfaces.Knottedness.Pushoff

/-!
# The space of a patterned complex

The flags of a patterned complex, a corner, an edge, a region and a cell, are its darts with one of
their ends. So the complex is a space glued from tetrahedra, in which the regions of every cell make
up its boundary. A set of regions that glued regions see alike is a subcomplex.

## Main definitions

* `Links5.dartChanges`: the changes of the cells of a flag.
* `Links5.ComplexSpace`: the space of a patterned complex.
* `Links5.regionLevel`: the number of cells of a flag on a set of regions.

## Main results

* `Links5.SeesAlike.isLevel`: a set of regions as a subcomplex.
-/

open Equiv
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Links5

variable {C : PatternedComplex}

variable (C) in
/-- The changes of the cells of a flag. A flag is an edge of a cell seen from one of its regions,
a dart, with one of its ends, `true` for the head; the cells are glued along `g`. -/
def dartChanges (g : Perm (Fin C.size)) : Fin 4 → Perm (Fin C.size × Bool) :=
  ![{ toFun := fun x => (x.1, !x.2)
      invFun := fun x => (x.1, !x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp },
    { toFun := fun x => if x.2 then (C.next x.1, false) else (C.next⁻¹ x.1, true)
      invFun := fun x => if x.2 then (C.next x.1, false) else (C.next⁻¹ x.1, true)
      left_inv := fun ⟨d, e⟩ => by cases e <;> simp [-next_apply]
      right_inv := fun ⟨d, e⟩ => by cases e <;> simp [-next_apply] },
    { toFun := fun x => (C.flip x.1, !x.2)
      invFun := fun x => (C.flip x.1, !x.2)
      left_inv := fun x => by simp [C.flip_flip]
      right_inv := fun x => by simp [C.flip_flip] },
    { toFun := fun x => if g x.1 = x.1 then x else (g x.1, !x.2)
      invFun := fun x => if g x.1 = x.1 then x else (g.symm x.1, !x.2)
      left_inv := fun x => by
        by_cases h : g x.1 = x.1 <;> simp [h]
      right_inv := fun x => by
        by_cases h : g x.1 = x.1 <;> simp [h, eq_symm_apply] }]

/-- Cells are changed in pairs. -/
theorem dartChanges_dartChanges {g : Perm (Fin C.size)} (hg : ∀ d, g (g d) = d) (i : Fin 4)
    (x : Fin C.size × Bool) : dartChanges C g i (dartChanges C g i x) = x := by
  match i with
  | 0 => exact Prod.ext rfl (Bool.not_not _)
  | 1 => exact (dartChanges C g 1).left_inv x
  | 2 => exact (dartChanges C g 2).left_inv x
  | 3 =>
    by_cases h : g x.1 = x.1
    · have e : dartChanges C g 3 x = x := if_pos h
      rw [e, e]
    · have e : dartChanges C g 3 x = (g x.1, !x.2) := if_neg h
      rw [e]
      refine (if_neg fun e => h (g.injective e)).trans ?_
      simp [hg]

variable (C) in
/-- The space of a patterned complex. -/
abbrev ComplexSpace : Type :=
  FlagSpace (dartChanges C C.glue)

/-- The number of cells of a flag that lie on a set of regions. -/
def regionLevel (L : Finset (Fin C.size)) (x : Fin C.size × Bool) : ℕ :=
  if x.1 ∈ L then 3 else if C.flip x.1 ∈ L then 2 else
    if C.flip (if x.2 then C.next x.1 else C.next⁻¹ x.1) ∈ L then 1 else 0

/-- Regions glued along `g` see the regions of `L` alike. -/
structure SeesAlike (g : Perm (Fin C.size)) (L : Finset (Fin C.size)) : Prop where
  /-- Regions are glued in pairs. -/
  invol : ∀ d, g (g d) = d
  /-- The gluing reverses the rims. -/
  next_inv : ∀ d, g d ≠ d → C.next⁻¹ (g d) = g (C.next d)
  /-- The set consists of whole regions. -/
  next_mem : ∀ d, C.next d ∈ L ↔ d ∈ L
  /-- It is kept by the gluing. -/
  mem : ∀ d, g d ∈ L ↔ d ∈ L
  /-- So are the regions beside it. -/
  flip_mem : ∀ d, C.flip (g d) ∈ L ↔ C.flip d ∈ L

variable {L : Finset (Fin C.size)}

/-- The vertices on a set of regions. -/
theorem zero_lt_regionLevel {x : Fin C.size × Bool} : 0 < regionLevel L x ↔
    x.1 ∈ L ∨ C.flip x.1 ∈ L ∨ C.flip (if x.2 then C.next x.1 else C.next⁻¹ x.1) ∈ L := by
  rw [regionLevel]
  split_ifs <;> simp_all

/-- The edges on a set of regions. -/
theorem one_lt_regionLevel {x : Fin C.size × Bool} :
    1 < regionLevel L x ↔ x.1 ∈ L ∨ C.flip x.1 ∈ L := by
  rw [regionLevel]
  split_ifs <;> simp_all

/-- The regions of a set. -/
theorem two_lt_regionLevel {x : Fin C.size × Bool} : 2 < regionLevel L x ↔ x.1 ∈ L := by
  rw [regionLevel]
  split_ifs <;> simp_all

/-- No cell lies on a set of regions. -/
theorem regionLevel_le (x : Fin C.size × Bool) : regionLevel L x ≤ 3 := by
  rw [regionLevel]
  split_ifs <;> simp

/-- A set of regions is a subcomplex. -/
theorem SeesAlike.isLevel {g : Perm (Fin C.size)} (h : SeesAlike g L) :
    IsLevel (dartChanges C g) (regionLevel L) := by
  have hprev : ∀ d, C.next⁻¹ d ∈ L ↔ d ∈ L := fun d => by
    rw [← h.next_mem, show C.next (C.next⁻¹ d) = d from C.next.apply_symm_apply d]
  rintro i j ⟨d, e⟩ hji
  match i, j, hji with
  | 0, 0, hji | 1, 1, hji | 2, 2, hji | 3, 3, hji => exact absurd rfl hji
  | 0, 3, _ | 1, 3, _ | 2, 3, _ =>
    exact iff_of_false (regionLevel_le _).not_gt (regionLevel_le _).not_gt
  | 0, 1, _ =>
    show 1 < regionLevel L (d, !e) ↔ 1 < regionLevel L (d, e)
    rw [one_lt_regionLevel, one_lt_regionLevel]
  | 0, 2, _ =>
    show 2 < regionLevel L (d, !e) ↔ 2 < regionLevel L (d, e)
    rw [two_lt_regionLevel, two_lt_regionLevel]
  | 1, 0, _ =>
    refine zero_lt_regionLevel.trans (Iff.trans ?_ zero_lt_regionLevel.symm)
    cases e
    · show C.next⁻¹ d ∈ L ∨ C.flip (C.next⁻¹ d) ∈ L ∨ C.flip (C.next (C.next⁻¹ d)) ∈ L ↔
        d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next⁻¹ d) ∈ L
      rw [hprev, show C.next (C.next⁻¹ d) = d from C.next.apply_symm_apply d,
        or_comm (a := C.flip _ ∈ L)]
    · show C.next d ∈ L ∨ C.flip (C.next d) ∈ L ∨ C.flip (C.next⁻¹ (C.next d)) ∈ L ↔
        d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next d) ∈ L
      rw [h.next_mem, show C.next⁻¹ (C.next d) = d from C.next.symm_apply_apply d,
        or_comm (a := C.flip _ ∈ L)]
  | 1, 2, _ =>
    refine two_lt_regionLevel.trans (Iff.trans ?_ two_lt_regionLevel.symm)
    cases e
    · exact hprev d
    · exact h.next_mem d
  | 2, 0, _ =>
    refine zero_lt_regionLevel.trans (Iff.trans ?_ zero_lt_regionLevel.symm)
    cases e
    · show C.flip d ∈ L ∨ C.flip (C.flip d) ∈ L ∨ C.flip (C.next (C.flip d)) ∈ L ↔
        d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next⁻¹ d) ∈ L
      have := flip_next_inv_flip (C.flip d)
      rw [C.flip_flip] at this
      rw [this, h.next_mem, C.flip_flip]
      tauto
    · show C.flip d ∈ L ∨ C.flip (C.flip d) ∈ L ∨ C.flip (C.next⁻¹ (C.flip d)) ∈ L ↔
        d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next d) ∈ L
      rw [flip_next_inv_flip, h.next_mem, C.flip_flip]
      tauto
  | 2, 1, _ =>
    refine one_lt_regionLevel.trans (Iff.trans ?_ one_lt_regionLevel.symm)
    show C.flip d ∈ L ∨ C.flip (C.flip d) ∈ L ↔ d ∈ L ∨ C.flip d ∈ L
    rw [C.flip_flip, or_comm]
  | 3, j, hji =>
    show j.1 < regionLevel L (if g d = d then (d, e) else (g d, !e)) ↔ _
    split_ifs with hd
    · exact Iff.rfl
    match j, hji with
    | 3, hji => exact absurd rfl hji
    | 0, _ =>
      refine zero_lt_regionLevel.trans (Iff.trans ?_ zero_lt_regionLevel.symm)
      cases e
      · show g d ∈ L ∨ C.flip (g d) ∈ L ∨ C.flip (C.next (g d)) ∈ L ↔
          d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next⁻¹ d) ∈ L
        have := h.next_inv (g d) (by rw [h.invol]; exact Ne.symm hd)
        rw [h.invol] at this
        rw [this, h.mem, h.flip_mem, h.flip_mem]
      · show g d ∈ L ∨ C.flip (g d) ∈ L ∨ C.flip (C.next⁻¹ (g d)) ∈ L ↔
          d ∈ L ∨ C.flip d ∈ L ∨ C.flip (C.next d) ∈ L
        rw [h.next_inv d hd, h.mem, h.flip_mem, h.flip_mem]
    | 1, _ =>
      refine one_lt_regionLevel.trans (Iff.trans ?_ one_lt_regionLevel.symm)
      show g d ∈ L ∨ C.flip (g d) ∈ L ↔ d ∈ L ∨ C.flip d ∈ L
      rw [h.mem, h.flip_mem]
    | 2, _ =>
      show 2 < regionLevel L (g d, !e) ↔ 2 < regionLevel L (d, e)
      rw [two_lt_regionLevel, two_lt_regionLevel, h.mem]

/-- Regions that can be pushed off are seen alike. -/
theorem seesAlike_glue (h : C.IsPushable L) : SeesAlike C.glue L where
  invol := C.glue_glue
  next_inv d hd := next_inv_glue ((C.glue_ne_iff d).1 hd)
  next_mem := h.next_mem
  mem d := by
    by_cases hk : C.kind d = .glued
    · exact iff_of_false (fun e => h.not_glued _ e ((C.kind_glue d).trans hk)) fun e =>
        h.not_glued _ e hk
    · rw [C.glue_eq_self hk]
  flip_mem := h.flip_glue_mem

end Links5
