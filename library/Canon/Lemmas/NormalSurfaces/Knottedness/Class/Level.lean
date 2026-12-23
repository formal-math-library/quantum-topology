/-
Levels on a patterned complex: the classes of two-sided surfaces.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Levels

A two-sided surface gives every corner of a cell a height in the frame of that cell, constant
round caps, that differs from the height in the cell across a glued region by one number for the
region.  Such heights are levels.  The class of the surface is zero when these numbers are the
differences of one number for each cell.  The signed numbers of points on the darts are a cocycle,
and each cocycle avoiding the caps is that of a level.

## Main definitions

* `PatternedComplex.levelJump`: the change of the height into the cell across a glued region.
* `PatternedComplex.IsLevel`, `PatternedComplex.IsClosedLevel`: levels, and levels of closed
  surfaces.
* `PatternedComplex.HasZeroClass`: the class is zero.
* `PatternedComplex.IsExact`: closed surfaces have zero class.
* `PatternedComplex.IsCocycle`: signed numbers of points, summing to zero round every region.

## Main results

* `PatternedComplex.IsLevel.isCocycle`: signed numbers of points are cocycles.
* `PatternedComplex.IsCocycle.exists_level`: cocycles avoiding the caps have levels.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex) {A : Type*} [AddCommGroup A]

/-- The height at the tail of a dart in the cell across its glued region less the height in its
own cell. -/
def levelJump (h : Fin C.size → A) (d : Fin C.size) : A :=
  if C.kind d = .glued then h (C.next (C.glue d)) - h d else 0

/-- A height of the corners of each cell, constant round caps, with one jump for each glued
region. -/
structure IsLevel (h : Fin C.size → A) : Prop where
  /-- One height at a corner. -/
  apply_rot : ∀ d, h (C.rot d) = h d
  /-- One jump for a glued region. -/
  jump_next : ∀ d, C.kind d = .glued → C.levelJump h (C.next d) = C.levelJump h d
  /-- Caps are avoided. -/
  apply_next_cap : ∀ d, C.kind d = .cap → h (C.next d) = h d

/-- The level of a closed surface: constant round lakes too. -/
structure IsClosedLevel (h : Fin C.size → A) : Prop extends C.IsLevel h where
  /-- Lakes are avoided. -/
  apply_next_lake : ∀ d, C.kind d = .lake → h (C.next d) = h d

/-- A function of the cells. -/
def IsCellFunction {B : Type*} (φ : Fin C.size → B) : Prop :=
  ∀ d, φ (C.rot d) = φ d ∧ φ (C.flip d) = φ d

/-- The jumps of a level are those of a function of the cells. -/
def HasZeroClass (h : Fin C.size → A) : Prop :=
  ∃ φ : Fin C.size → A, C.IsCellFunction φ ∧ C.levelJump h = C.levelJump φ

/-- Every closed surface has zero class, with numbers in `G`. -/
def IsExact (G : Type*) [AddCommGroup G] : Prop :=
  ∀ h : Fin C.size → G, C.IsClosedLevel h → C.HasZeroClass h

open scoped Classical in
/-- The darts along the rim of the region of a dart. -/
noncomputable def regionDarts (d : Fin C.size) : Finset (Fin C.size) :=
  {e | C.SameRegion d e}

/-- Signed numbers of points on the darts: opposite on the two darts of an edge of a cell and on
glued darts, in sum none round a region. -/
structure IsCocycle (z : Fin C.size → A) : Prop where
  /-- The other direction has the opposite value. -/
  flip : ∀ d, z (C.flip d) = -z d
  /-- The glued dart has the opposite value. -/
  glue : ∀ d, C.kind d = .glued → z (C.glue d) = -z d
  /-- The values round a region sum to zero. -/
  rim : ∀ d, ∑ e ∈ C.regionDarts d, z e = 0

variable {C}

/-- Membership of a rim is being of one region. -/
@[simp]
theorem mem_regionDarts {d e : Fin C.size} : e ∈ C.regionDarts d ↔ C.SameRegion d e := by
  simp [regionDarts]

/-- The jump off glued regions is none. -/
theorem levelJump_of_ne {h : Fin C.size → A} {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    C.levelJump h d = 0 :=
  if_neg hd

/-- The jump of a glued region. -/
theorem levelJump_of_glued {h : Fin C.size → A} {d : Fin C.size} (hd : C.kind d = .glued) :
    C.levelJump h d = h (C.next (C.glue d)) - h d :=
  if_pos hd

/-- Jumps subtract. -/
theorem levelJump_sub (h k : Fin C.size → A) :
    C.levelJump (h - k) = C.levelJump h - C.levelJump k := by
  funext d
  simp only [levelJump, Pi.sub_apply]
  split
  · abel
  · rw [sub_zero]

/-- Jumps commute with homomorphisms. -/
theorem levelJump_comp {B : Type*} [AddCommGroup B] (f : A →+ B) (h : Fin C.size → A)
    (d : Fin C.size) : C.levelJump (fun e => f (h e)) d = f (C.levelJump h d) := by
  by_cases hd : C.kind d = .glued <;> simp [levelJump, hd]

namespace IsLevel

variable {h k : Fin C.size → A}

/-- The flipped dart starts at the next corner of the region. -/
theorem apply_flip (hh : C.IsLevel h) (d : Fin C.size) : h (C.flip d) = h (C.next d) :=
  (hh.apply_rot (C.flip d)).symm

/-- Along glued darts the heights change oppositely. -/
theorem sub_glue (hh : C.IsLevel h) {d : Fin C.size} (hd : C.kind d = .glued) :
    h (C.next (C.glue d)) - h (C.glue d) = -(h (C.next d) - h d) := by
  have hd' : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd]
  have e := hh.jump_next d hd
  rw [levelJump_of_glued hd', levelJump_of_glued hd,
    show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd] at e
  rw [eq_add_of_sub_eq e]
  abel

/-- The partner region jumps oppositely. -/
theorem levelJump_glue (hh : C.IsLevel h) (d : Fin C.size) :
    C.levelJump h (C.glue d) = -C.levelJump h d := by
  by_cases hd : C.kind d = .glued
  · rw [levelJump_of_glued ((C.kind_glue d).trans hd), levelJump_of_glued hd, C.glue_glue]
    have := hh.sub_glue hd
    rw [eq_add_of_sub_eq this]
    abel
  · rw [C.glue_eq_self hd, levelJump_of_ne hd, neg_zero]

/-- Levels map. -/
theorem map {B : Type*} [AddCommGroup B] (hh : C.IsLevel h) (f : A →+ B) :
    C.IsLevel fun d => f (h d) where
  apply_rot d := by simp only [hh.apply_rot]
  jump_next d hd := by rw [levelJump_comp, levelJump_comp, hh.jump_next d hd]
  apply_next_cap d hd := by simp only [hh.apply_next_cap d hd]

/-- The changes of a level along the darts are a cocycle. -/
theorem isCocycle (hh : C.IsLevel h) : C.IsCocycle fun d => h (C.next d) - h d where
  flip d := by rw [next_flip, hh.apply_rot, hh.apply_flip, neg_sub]
  glue d hd := hh.sub_glue hd
  rim d := by
    simp only [Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_equiv C.next (fun e => by simp [SameRegion, -next_apply]) fun e _ => rfl

end IsLevel

namespace IsCellFunction

variable {B : Type*} {φ : Fin C.size → B}

/-- The next dart of a region is of the same cell. -/
theorem apply_next (hφ : C.IsCellFunction φ) (d : Fin C.size) : φ (C.next d) = φ d :=
  (hφ (C.flip d)).1.trans (hφ d).2

/-- Functions of the cells are closed levels. -/
theorem isClosedLevel {φ : Fin C.size → A} (hφ : C.IsCellFunction φ) : C.IsClosedLevel φ where
  apply_rot d := (hφ d).1
  jump_next d hd := by
    have hd' : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd]
    rw [levelJump_of_glued hd', levelJump_of_glued hd,
      show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd, hφ.apply_next,
      hφ.apply_next]
  apply_next_cap d _ := hφ.apply_next d
  apply_next_lake d _ := hφ.apply_next d

end IsCellFunction

/-- A level that changes nowhere within a cell is a function of the cells. -/
theorem isCellFunction_of_forall_next {B : Type*} {f : Fin C.size → B}
    (hrot : ∀ d, f (C.rot d) = f d) (hnext : ∀ d, f (C.next d) = f d) : C.IsCellFunction f :=
  fun d => ⟨hrot d, by rw [← hrot (C.flip d), ← next_apply, hnext]⟩

/-- A height whose changes along the darts are a cocycle avoiding the caps is a level. -/
theorem isLevel_of_isCocycle {f w : Fin C.size → A} (hw : C.IsCocycle w)
    (hcap : ∀ d, C.kind d = .cap → w d = 0)
    (hrot : ∀ d, f (C.rot d) = f d) (hnext : ∀ d, f (C.next d) = f d + w d) : C.IsLevel f where
  apply_rot := hrot
  jump_next d hd := by
    have hd' : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd]
    rw [levelJump_of_glued hd', levelJump_of_glued hd,
      show C.next (C.glue (C.next d)) = C.glue d from C.next_glue_next d hd, hnext d,
      hnext (C.glue d), hw.glue d hd]
    abel
  apply_next_cap d hd := by rw [hnext, hcap d hd, add_zero]

/-- Values summing to zero round every region are changes of a function along the rims. -/
theorem exists_rimPrimitive_of_sum {w : Fin C.size → A}
    (hrim : ∀ d, ∑ e ∈ C.regionDarts d, w e = 0) :
    ∃ g : Fin C.size → A, ∀ d, g (C.next d) = g d + w d := by
  classical
  let root : Fin C.size → Fin C.size := fun d =>
    (Quotient.mk (Perm.SameCycle.setoid C.next) d).out
  let part : Fin C.size → ℕ → A := fun r k => ∑ j ∈ Finset.range k, w (C.next^[j] r)
  refine ⟨fun d => part (root d) (dartDist (root d) d), fun d => ?_⟩
  have hr : C.SameRegion (root d) d := Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d
  have hroot : root (C.next d) = root d := congrArg Quotient.out
    (Quotient.sound (s := Perm.SameCycle.setoid C.next) (Perm.SameCycle.symm ⟨1, by simp⟩))
  have hr' : C.SameRegion (root d) (C.next d) := hroot ▸
    Quotient.mk_out (s := Perm.SameCycle.setoid C.next) (C.next d)
  obtain ⟨hlt, hk⟩ := dartDist_spec hr
  obtain ⟨hlt', hk'⟩ := dartDist_spec hr'
  set m := Function.minimalPeriod C.next (root d)
  set k := dartDist (root d) d
  have hstep : part (root d) (k + 1) = part (root d) k + w d := by
    simp only [part, Finset.sum_range_succ, hk]
  have hsucc : C.next^[k + 1] (root d) = C.next d := by rw [Function.iterate_succ_apply', hk]
  simp only [hroot]
  rcases Nat.lt_or_ge (k + 1) m with h | h
  · rw [Function.iterate_injOn_Iio_minimalPeriod hlt' h (hk'.trans hsucc.symm), hstep]
  · have hm : k + 1 = m := by omega
    have h0 : C.next d = root d := by rw [← hsucc, hm]; exact Function.iterate_minimalPeriod
    rw [show dartDist (root d) (C.next d) = 0 by rw [h0]; exact dartDist_self _, ← hstep]
    rw [show part (root d) 0 = 0 from Finset.sum_range_zero _, hm]
    refine (hrim (root d)).symm.trans (Finset.sum_nbij (fun j => C.next^[j] (root d))
      (fun j _ => mem_regionDarts.2 ⟨j, by rw [zpow_natCast, Perm.coe_pow]⟩) (fun a ha b hb e => ?_)
      (fun e he => ?_) fun j _ => rfl).symm
    · exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 (Finset.mem_coe.1 ha))
        (Finset.mem_range.1 (Finset.mem_coe.1 hb)) e
    · obtain ⟨j, hj, hje⟩ := exists_iterate_next_eq (mem_regionDarts.1 (Finset.mem_coe.1 he))
      exact ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 hj), hje⟩

/-- A cocycle has a primitive along the rims. -/
theorem IsCocycle.exists_rimPrimitive {w : Fin C.size → A} (hw : C.IsCocycle w) :
    ∃ g : Fin C.size → A, ∀ d, g (C.next d) = g d + w d :=
  exists_rimPrimitive_of_sum hw.rim

/-- **Levels exist.** On spherical cells cocycles avoiding the caps are the changes of a level. -/
theorem IsCocycle.exists_level (hC : C.IsSpherical) {w : Fin C.size → ℤ} (hw : C.IsCocycle w)
    (hcap : ∀ d, C.kind d = .cap → w d = 0) :
    ∃ h, C.IsLevel h ∧ ∀ d, h (C.next d) = h d + w d := by
  obtain ⟨f, hrot, hnext⟩ := hC.exists_cornerPotential hw.flip hw.exists_rimPrimitive
  exact ⟨f, isLevel_of_isCocycle hw hcap hrot hnext, hnext⟩

/-- Cocycles add. -/
theorem IsCocycle.add {v w : Fin C.size → A} (hv : C.IsCocycle v) (hw : C.IsCocycle w) :
    C.IsCocycle (v + w) where
  flip d := by simp [hv.flip, hw.flip, add_comm]
  glue d hd := by simp [hv.glue d hd, hw.glue d hd, add_comm]
  rim d := by simp [Finset.sum_add_distrib, hv.rim d, hw.rim d]

end NormalSurfaces.Knottedness.PatternedComplex
