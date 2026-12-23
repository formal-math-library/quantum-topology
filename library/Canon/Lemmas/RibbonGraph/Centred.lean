/-
Centred boundaries of ribbon diagrams.
-/
import Canon.RibbonGraph.Monoidal

/-!
# Centred boundaries

A boundary of ribbon diagrams over the square is centred when its points lie on the centre line
`x = 1 / 2` of the square and are framed by the first coordinate direction, which points to the
viewer. The end points of a tangle in a box are of this kind, and every boundary is isotopic to a
centred one.

* `RibbonGraphB.Boundary.IsCentred`: the points lie on the line `x = 1 / 2`, framed by `(1, 0)`.
* `RibbonGraphB.Boundary.isCentred_of_pts_eq_singleton`: a single point on the centre line, framed
  by the first coordinate direction, is a centred boundary.
* `RibbonGraphB.Boundary.IsCentred.tensor`: the tensor product of centred boundaries is centred.
-/

namespace RibbonGraphB

variable {C : Type*}

/-- A boundary is centred: its points lie on the centre line `x = 1 / 2` of the square and are
framed by the first coordinate direction, which points to the viewer. These are the boundaries
whose points are the end points of tangles. -/
def Boundary.IsCentred (A : Boundary C) : Prop :=
  ∀ a ∈ A.pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0)

/-- A boundary with one point on the centre line, framed by the first coordinate direction, is
centred. -/
theorem Boundary.isCentred_of_pts_eq_singleton {P : Boundary C} {y : ℝ} {X : C} {d : Bool}
    (h : P.pts = {((1 / 2, y), (1, 0), X, d)}) : P.IsCentred := by
  intro a ha
  rw [h] at ha
  obtain rfl := ha
  exact ⟨rfl, rfl⟩

/-- The tensor product of two centred boundaries is centred. -/
theorem Boundary.IsCentred.tensor {A A' : Boundary C} (hA : A.IsCentred) (hA' : A'.IsCentred) :
    (A.tensor A').IsCentred := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · obtain ⟨h1, h2⟩ := hA a ha
    simp only [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, h1, h2]
    norm_num
  · obtain ⟨h1, h2⟩ := hA' a ha
    simp only [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, h1, h2]
    norm_num

end RibbonGraphB
