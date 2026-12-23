/-
The surface parallel to a set of boundary regions, as a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern

/-!
# Pushing regions off into the complex

A set `L` of regions that carry no gluing, such as the two copies left by cutting along a surface
and along a disc on it, has a parallel surface just inside the complex.  At every corner with
exactly one region of `L` this surface has a point on the edge leaving `L`, near the corner, and
in every other region an arc runs along each maximal run of edges beside `L`.  This is the surface
that a compression or an exchange of discs leaves; no planarity of the regions is used.

## Main definitions

* `PatternedComplex.IsPushable`: what a set of darts needs for the parallel surface.
* `PatternedComplex.pushoff`: the parallel surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- What a set of darts needs so that a surface can run parallel to its regions: it is a set of
whole regions without gluing, away from the caps, and glued regions see it on both sides alike. -/
structure IsPushable (L : Finset (Fin C.size)) : Prop where
  /-- The set consists of whole regions. -/
  next_mem : ∀ d, C.next d ∈ L ↔ d ∈ L
  /-- Its regions are not glued. -/
  not_glued : ∀ d ∈ L, C.kind d ≠ .glued
  /-- It does not touch the caps. -/
  flip_notMem_of_cap : ∀ d, C.kind d = .cap → C.flip d ∉ L
  /-- Glued regions see it on both sides alike. -/
  flip_glue_mem : ∀ d, C.flip (C.glue d) ∈ L ↔ C.flip d ∈ L

variable {C} {L : Finset (Fin C.size)}

/-- A pushed surface has a point near the tail of the dart. -/
def IsTailMark (L : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∉ L ∧ C.flip d ∉ L ∧ C.flip (C.next⁻¹ d) ∈ L

/-- A pushed surface has a point near the head of the dart. -/
def IsHeadMark (L : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∉ L ∧ C.flip d ∉ L ∧ C.flip (C.next d) ∈ L

/-- The head of a dart is the tail of its flip. -/
theorem IsPushable.isTailMark_flip (h : C.IsPushable L) (d : Fin C.size) :
    IsTailMark L (C.flip d) ↔ IsHeadMark L d := by
  rw [IsTailMark, IsHeadMark, C.flip_flip, flip_next_inv_flip, h.next_mem, and_left_comm]

/-- The tail of a dart is the head of its flip. -/
theorem IsPushable.isHeadMark_flip (h : C.IsPushable L) (d : Fin C.size) :
    IsHeadMark L (C.flip d) ↔ IsTailMark L d := by
  rw [← h.isTailMark_flip, C.flip_flip]

/-- The head of a glued dart is the tail of its partner. -/
theorem IsPushable.isTailMark_glue (h : C.IsPushable L) {d : Fin C.size} (hd : C.kind d = .glued) :
    IsTailMark L (C.glue d) ↔ IsHeadMark L d := by
  rw [IsTailMark, IsHeadMark, next_inv_glue hd, h.flip_glue_mem, h.flip_glue_mem]
  simp only [show d ∉ L from fun hL => h.not_glued d hL hd,
    show C.glue d ∉ L from fun hL => h.not_glued _ hL (by rw [C.kind_glue, hd])]

/-- The tail of a glued dart is the head of its partner. -/
theorem IsPushable.isHeadMark_glue (h : C.IsPushable L) {d : Fin C.size} (hd : C.kind d = .glued) :
    IsHeadMark L (C.glue d) ↔ IsTailMark L d := by
  rw [← h.isTailMark_glue (d := C.glue d) (by rw [C.kind_glue, hd]), C.glue_glue]

/-- Off a set of whole regions one stays off it along rims. -/
theorem IsPushable.pow_next_notMem (h : C.IsPushable L) {d : Fin C.size} (hd : d ∉ L) (j : ℕ) :
    (C.next ^ j) d ∉ L := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rwa [pow_succ', Perm.mul_apply, h.next_mem]

/-- Off a set of whole regions one stays off it backwards along rims. -/
theorem IsPushable.pow_next_inv_notMem (h : C.IsPushable L) {d : Fin C.size} (hd : d ∉ L) (j : ℕ) :
    (C.next⁻¹ ^ j) d ∉ L := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply]
    intro hm
    exact ih (by simpa using (h.next_mem _).2 hm)

variable (h : C.IsPushable L)

include h in
/-- The run that starts at a head ends at a tail. -/
theorem IsPushable.isTailMark_firstReturn {d : Fin C.size} (hd : IsHeadMark L d) :
    IsTailMark L (firstReturn C.next (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).1 := by
  refine ⟨h.pow_next_notMem hd.1 _,
    (firstReturn C.next (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).2, ?_⟩
  show C.flip (C.next⁻¹ ((C.next ^ (returnTime _ _ _ + 1)) d)) ∈ L
  rw [pow_succ', Perm.mul_apply, show ∀ x, C.next⁻¹ (C.next x) = x from C.next.symm_apply_apply]
  set k := returnTime C.next (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩ with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hspec := (firstReturn C.next (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).2
    simp only [firstReturn, ← hk, h0, zero_add, pow_one] at hspec
    exact absurd hd.2.2 hspec
  · exact not_not.1 (not_mem_of_le_returnTime hpos hk.le)

include h in
/-- The run that ends at a tail starts at a head. -/
theorem IsPushable.isHeadMark_firstReturn {d : Fin C.size} (hd : IsTailMark L d) :
    IsHeadMark L (firstReturn C.next⁻¹ (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).1 := by
  refine ⟨h.pow_next_inv_notMem hd.1 _,
    (firstReturn C.next⁻¹ (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).2, ?_⟩
  show C.flip (C.next ((C.next⁻¹ ^ (returnTime _ _ _ + 1)) d)) ∈ L
  rw [pow_succ', Perm.mul_apply, show ∀ x, C.next (C.next⁻¹ x) = x from C.next.apply_symm_apply]
  set k := returnTime C.next⁻¹ (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩ with hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hspec := (firstReturn C.next⁻¹ (fun e => C.flip e ∉ L) ⟨d, hd.2.1⟩).2
    simp only [firstReturn, ← hk, h0, zero_add, pow_one] at hspec
    exact absurd hd.2.2 hspec
  · exact not_not.1 (not_mem_of_le_returnTime hpos hk.le)

include h in
/-- The marks beside a set of regions: the band is the edges beside it. -/
theorem IsPushable.isRunMarking :
    C.IsRunMarking (fun d => C.flip d ∈ L) (IsTailMark L) (IsHeadMark L) where
  not_band_of_tail hd := hd.2.1
  not_band_of_head hd := hd.2.1
  tail_firstReturn hd := h.isTailMark_firstReturn hd
  head_firstReturn hd := h.isHeadMark_firstReturn hd
  tail_flip d := h.isTailMark_flip d
  tail_glue hd := h.isTailMark_glue hd
  band_glue d := h.flip_glue_mem d
  not_tail_of_cap {d} hd ht :=
    h.flip_notMem_of_cap (C.next⁻¹ d)
      (by rw [← hd, ← C.kind_next (C.next⁻¹ d), ← next_apply]; simp) ht.2.2
  not_head_of_cap {d} hd hh :=
    h.flip_notMem_of_cap (C.next d) (by rw [next_apply, C.kind_next, hd]) hh.2.2

/-- **The surface parallel to a set of regions.** -/
noncomputable def pushoff : C.Pattern :=
  runPattern h.isRunMarking

end NormalSurfaces.Knottedness.PatternedComplex
