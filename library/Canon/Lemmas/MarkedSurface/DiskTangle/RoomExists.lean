/-
The lens of a sweep has room.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Room
import Canon.Lemmas.MarkedSurface.DiskTangle.Thickening

/-!
# Existence of room

The lens of a sweep lies in a larger disc whose boundary circle meets the boundary of the lens
exactly in the two corners: the thickening of a disc (`MarkedSurface.IsDisk.exists_thickening`)
applies, since the points of a diagram have charts of the surface.

## Main results

* `MarkedSurface.IsSweep.exists_isRoom`: the lens of a sweep has room.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- The lens of a sweep has room. -/
theorem IsSweep.exists_isRoom (hM : M.Finite) {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) : ∃ D C : Set S, IsRoom M D C B (α ∪ β) {a, b} :=
  h.exists_isRoom_of_thickening fun hflat hcorner =>
    h.disk.exists_thickening hM h.isOpen (toFinite _)
      (pair_subset (Or.inl h.left.left_mem) (Or.inl h.left.right_mem))
      (fun x hx hxF => ⟨(hflat x hx hxF).1, (hflat x hx hxF).2.imp fun _ he => he.1⟩) hcorner

end MarkedSurface
