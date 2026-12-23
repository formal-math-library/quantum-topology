/-
The two right edges of the bigon without a point of its right edge, and the tangles of this
surface that are tangles of the bigon.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange

/-!
# Filling the removed point of the model triangle

The model triangle `Skein.BigonTriangle.surface` is the strip `[0, 1] × ℝ` without the point
`(1, 1/2)` of its right edge.  The right edge of the strip is cut by the removed point into the
lower right edge `D`, where `y < 1/2`, and the upper right edge `U`, where `y > 1/2`; each of
them is a connected component of the boundary of the surface.

A stated tangle of the triangle is a stated tangle of the strip as soon as its ends on the two
right edges have distinct heights.  This holds in particular for the *separated* tangles, in
which all the ends on the upper right edge are higher than all the ends on the lower right edge.

## Main definitions

* `Skein.BigonTriangle.lowerEdge`, `Skein.BigonTriangle.upperEdge`: the two right edges.
* `Skein.BigonTriangle.IsSeparated T`: the ends of `T` on the upper right edge are higher than
  its ends on the lower right edge.
* `Skein.BigonTriangle.IsFill T T'`: the stated tangle `T'` of the strip is the stated tangle
  `T` of the triangle, read in the strip.

## Main statements

* `Skein.BigonTriangle.lowerEdge_boundaryComponent`,
  `Skein.BigonTriangle.upperEdge_boundaryComponent`: the two right edges are connected
  components of the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-! ### The two right edges -/

/-- The lower right edge `D` of the model triangle: the part `y < 1/2` of the right edge of the
strip. -/
def lowerEdge : Set surface :=
  {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2}

/-- The upper right edge `U` of the model triangle: the part `y > 1/2` of the right edge of the
strip. -/
def upperEdge : Set surface :=
  {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2}

/-- A point lies on the lower right edge when its first coordinate is `1` and its second
coordinate is less than `1/2`. -/
theorem mem_lowerEdge_iff (z : surface) :
    z ∈ lowerEdge ↔
      ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 :=
  Iff.rfl

/-- A point lies on the upper right edge when its first coordinate is `1` and its second
coordinate is greater than `1/2`. -/
theorem mem_upperEdge_iff (z : surface) :
    z ∈ upperEdge ↔
      ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 :=
  Iff.rfl

/-- **The lower right edge is a boundary edge.**  Every point of the lower right edge is a
boundary point of the surface, and its connected component in the boundary is the lower right
edge. -/
theorem lowerEdge_boundaryComponent : ∀ x ∈ lowerEdge,
    x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface ∧
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x = lowerEdge := by
  intro x hx
  have hxB : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (mem_boundary_iff x).2 (Or.inr hx.1)
  refine ⟨hxB, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hyB := connectedComponentIn_subset _ _ hy
    obtain ⟨e1, e2⟩ := ends_of_connectedComponentIn_eq hxB hyB (connectedComponentIn_eq hy)
    have hy1 : ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := e1 ▸ hx.1
    refine ⟨hy1, lt_of_le_of_ne (not_lt.1 fun h => ?_) ((mem_surface_iff _).1 y.2 hy1)⟩
    exact absurd ((e2 hx.1).2 h) (not_lt.2 hx.2.le)
  · have hyB : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
      (mem_boundary_iff y).2 (Or.inr hy.1)
    rw [(connectedComponentIn_eq_iff hxB hyB).2 ⟨hx.1.trans hy.1.symm, fun _ =>
      ⟨fun h => absurd h (not_lt.2 hx.2.le), fun h => absurd h (not_lt.2 hy.2.le)⟩⟩]
    exact mem_connectedComponentIn hyB

/-- **The upper right edge is a boundary edge.**  Every point of the upper right edge is a
boundary point of the surface, and its connected component in the boundary is the upper right
edge. -/
theorem upperEdge_boundaryComponent : ∀ x ∈ upperEdge,
    x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface ∧
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x = upperEdge := by
  intro x hx
  have hxB : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (mem_boundary_iff x).2 (Or.inr hx.1)
  refine ⟨hxB, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hyB := connectedComponentIn_subset _ _ hy
    obtain ⟨e1, e2⟩ := ends_of_connectedComponentIn_eq hxB hyB (connectedComponentIn_eq hy)
    exact ⟨e1 ▸ hx.1, (e2 hx.1).1 hx.2⟩
  · have hyB : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
      (mem_boundary_iff y).2 (Or.inr hy.1)
    rw [(connectedComponentIn_eq_iff hxB hyB).2 ⟨hx.1.trans hy.1.symm, fun _ =>
      ⟨fun _ => hy.2, fun _ => hx.2⟩⟩]
    exact mem_connectedComponentIn hyB

/-! ### Separated tangles and their fillings -/

/-- All the ends of the stated tangle on the upper right edge are higher than all its ends on
the lower right edge. -/
def IsSeparated (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface) : Prop :=
  ∀ p ∈ T.1.1, ∀ p' ∈ T.1.1, ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
    ((p'.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 → (p.1 : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 →
    1 / 2 < (p'.1 : Icc (0 : ℝ) 1 × ℝ).2 → p.2 < p'.2

/-- The stated tangle `T'` of the strip is the stated tangle `T` of the triangle read in the
strip: it has the same points and the same ends with the same states. -/
def IsFill (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface)
    (T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) : Prop :=
  T'.1.1 = incl '' T.1.1 ∧ ∀ l, T'.1.2 l = incl '' T.1.2 l

end BigonTriangle

end Skein
