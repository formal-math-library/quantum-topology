import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Skein.BoundaryTangle

/-!
# Thickening a framed tangle along its framing

`Canon.Skein.StatedTangle` records a stated tangle over a surface by loops and arcs with a vector
field along them; the published notion `Skein.StatedTangle` records it by the union of embedded
annuli and rectangles.  The two are compared by thickening: the bands have the loops and arcs as
cores, and across the cores they point in the direction of the vector field.

## Main definitions

* `Published3.Links.Tangles.IsAlong loop arc c a`: the bands `c i` and `a j` run along the framed
  loops and arcs.
* `Published3.Links.Tangles.IsThickening α T`: the stated tangle `T`, given by bands, is a
  thickening of the stated tangle `α`, given by framed curves.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

open Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The maps `c i` and `a j` are bands *along* the framed loops and arcs: at the point `(t, 0)` of
its core, the differential of a band takes a vector `(0, κ)` across the band, `κ > 0`, to the
framing vector at the parameter `t`.  In particular the cores are the given loops and arcs. -/
structure IsAlong {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
    (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  /-- The annuli run along the loops. -/
  loop : ∀ i t, ∃ κ : ℝ, 0 < κ ∧
    tangentMap 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) ⟨(t, 0), ((0 : ℝ), κ)⟩ = loop i t
  /-- The rectangles run along the arcs. -/
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧
    tangentMapWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) Skein.bandRect ⟨(t, 0), ((0 : ℝ), κ)⟩ =
      arc j t

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The stated tangle `T`, the set of points of embedded annuli and rectangles with labelled ends,
is a *thickening* of the stated tangle `α`, which consists of framed loops and arcs with signs at
the ends of the arcs: `T` has bands along the loops and arcs of `α`, one for each of them, and the
same signs at the same ends. -/
def IsThickening (α : Canon.Skein.StatedTangle F)
    (T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) : Prop :=
  ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
      T.1 = (Skein.bandSystemSet c a, Skein.bandEnds a fun j b => α.state (j, b)) ∧
      IsAlong α.loop α.arc c a

end Published3.Links.Tangles
