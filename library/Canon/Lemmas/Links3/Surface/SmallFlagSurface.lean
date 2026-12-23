import Canon.Lemmas.Links3.Surface.FlagSurface
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Bool

/-!
# Three closed surfaces with four flags

* `Published3.SmallFlagSurface.projectivePlane`: a polygon with two sides, glued by the antipodal
  map; it has one vertex, one edge and one face.
* `Published3.SmallFlagSurface.segment`: the sphere cut along a segment, with two vertices, one edge
  and one face.
* `Published3.SmallFlagSurface.loop`: the sphere cut along a loop, with one vertex, one edge and two
  faces.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.SmallFlagSurface

/-- The projective plane, glued from a polygon with two sides.  A flag is a side with an end. -/
def projectivePlane : FlagSurface (Bool × Bool) where
  switch := ![(Equiv.refl _).prodCongr Equiv.boolNot, Equiv.boolNot.prodCongr Equiv.boolNot,
    Equiv.boolNot.prodCongr (Equiv.refl _)]
  switch_switch := by decide
  switch_comm := by decide
  switch_zero_ne := by decide
  switch_one_ne := by decide
  switch_two_ne := by decide

/-- The sphere cut along a segment, glued from a polygon with two sides.  A flag is a side with an
end. -/
def segment : FlagSurface (Bool × Bool) where
  switch := ![(Equiv.refl _).prodCongr Equiv.boolNot, Equiv.boolNot.prodCongr Equiv.boolNot,
    Equiv.boolNot.prodCongr Equiv.boolNot]
  switch_switch := by decide
  switch_comm := by decide
  switch_zero_ne := by decide
  switch_one_ne := by decide
  switch_two_ne := by decide

/-- The sphere cut along a loop, glued from two polygons with one side.  A flag is a polygon with an
end of its side. -/
def loop : FlagSurface (Bool × Bool) where
  switch := ![(Equiv.refl _).prodCongr Equiv.boolNot, (Equiv.refl _).prodCongr Equiv.boolNot,
    Equiv.boolNot.prodCongr (Equiv.refl _)]
  switch_switch := by decide
  switch_comm := by decide
  switch_zero_ne := by decide
  switch_one_ne := by decide
  switch_two_ne := by decide

/-- The projective plane has one cell in every dimension. -/
theorem cellOf_projectivePlane (k : Fin 3) (x y : Bool × Bool) :
    projectivePlane.cellOf k x = projectivePlane.cellOf k y := by
  obtain ⟨i, j, hi, hj, h⟩ : ∃ i j, i ≠ k ∧ j ≠ k ∧ ∀ x y, y = x ∨ y = projectivePlane.switch i x ∨
      y = projectivePlane.switch j x ∨
      y = projectivePlane.switch i (projectivePlane.switch j x) := by
    revert k
    decide
  obtain rfl | rfl | rfl | rfl := h x y
  · rfl
  · exact (FlagSurface.cellOf_switch hi _).symm
  · exact (FlagSurface.cellOf_switch hj _).symm
  · rw [FlagSurface.cellOf_switch hi, FlagSurface.cellOf_switch hj]

/-- The segment has one edge and one face. -/
theorem cellOf_segment {k : Fin 3} (hk : k ≠ 0) (x y : Bool × Bool) :
    segment.cellOf k x = segment.cellOf k y := by
  obtain ⟨j, hj, h⟩ : ∃ j, j ≠ k ∧ ∀ x y, y = x ∨ y = segment.switch 0 x ∨
      y = segment.switch j x ∨ y = segment.switch 0 (segment.switch j x) := by
    revert k
    decide
  obtain rfl | rfl | rfl | rfl := h x y
  · rfl
  · exact (FlagSurface.cellOf_switch hk.symm _).symm
  · exact (FlagSurface.cellOf_switch hj _).symm
  · rw [FlagSurface.cellOf_switch hk.symm, FlagSurface.cellOf_switch hj]

/-- The two vertices of the segment. -/
theorem cellOf_segment_zero {x y : Bool × Bool} :
    segment.cellOf 0 x = segment.cellOf 0 y ↔ (x.1 == x.2) = (y.1 == y.2) := by
  refine ⟨fun h => FlagSurface.eq_of_cellOf_eq (f := fun x : Bool × Bool => x.1 == x.2)
    (by decide) h, fun h => ?_⟩
  obtain rfl | rfl : y = x ∨ y = segment.switch 1 x := by
    revert x y
    decide
  exacts [rfl, (FlagSurface.cellOf_switch (by decide) _).symm]

/-- The loop has one vertex and one edge. -/
theorem cellOf_loop {k : Fin 3} (hk : k ≠ 2) (x y : Bool × Bool) :
    loop.cellOf k x = loop.cellOf k y := by
  obtain ⟨j, hj, h⟩ : ∃ j, j ≠ k ∧ ∀ x y, y = x ∨ y = loop.switch 2 x ∨ y = loop.switch j x ∨
      y = loop.switch 2 (loop.switch j x) := by
    revert k
    decide
  obtain rfl | rfl | rfl | rfl := h x y
  · rfl
  · exact (FlagSurface.cellOf_switch hk.symm _).symm
  · exact (FlagSurface.cellOf_switch hj _).symm
  · rw [FlagSurface.cellOf_switch hk.symm, FlagSurface.cellOf_switch hj]

/-- The two faces of the loop. -/
theorem cellOf_loop_two {x y : Bool × Bool} :
    loop.cellOf 2 x = loop.cellOf 2 y ↔ x.1 = y.1 := by
  refine ⟨fun h => FlagSurface.eq_of_cellOf_eq (f := fun x : Bool × Bool => x.1) (by decide) h,
    fun h => ?_⟩
  obtain rfl | rfl : y = x ∨ y = loop.switch 1 x := by
    revert x y
    decide
  exacts [rfl, (FlagSurface.cellOf_switch (by decide) _).symm]

end Published3.SmallFlagSurface
