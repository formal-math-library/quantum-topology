/-
Line charts of a diagram off the marked points.
-/
import Canon.MarkedSurface.CurveDiagram

/-!
# Line charts of a diagram

* `MarkedSurface.IsLineChart M L ψ`: the planar chart `ψ` is a *line chart* of the set `L` off
  the marked points: no marked point lies in its domain, and in it `L` is the real axis.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The planar chart `ψ` is a *line chart* of the set `L` off the marked points `M`: no marked
point lies in its domain, and the chart carries the part of `L` in its domain onto the part of
the real axis in its image. -/
def IsLineChart (M L : Set S) (ψ : OpenPartialHomeomorph S ℂ) : Prop :=
  ψ.source ∩ M = ∅ ∧ ψ '' (L ∩ ψ.source) = {z : ℂ | z.im = 0} ∩ ψ.target

variable {M L : Set S} {ψ : OpenPartialHomeomorph S ℂ}

/-- In a line chart the points of the set have real coordinates. -/
theorem IsLineChart.im_eq_zero (h : IsLineChart M L ψ) {y : S} (hy : y ∈ L)
    (hys : y ∈ ψ.source) : (ψ y).im = 0 := by
  have h1 : ψ y ∈ {z : ℂ | z.im = 0} ∩ ψ.target := by
    rw [← h.2]
    exact mem_image_of_mem _ ⟨hy, hys⟩
  exact h1.1

end MarkedSurface
