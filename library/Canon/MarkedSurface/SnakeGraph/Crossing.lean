/-
The triangles that an arc runs through and the arcs that it crosses.
-/
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# Crossing sequences

An arc that meets the arcs of an ideal triangulation transversally runs through a sequence of
triangles, leaving each through one side and entering the next through the side glued to it.
Sides are kept apart even when they lie on one arc, as the two inner sides of a self-folded
triangle do.

## Main definitions

* `MarkedSurface.CrossingPath.PassesThrough`: a curve runs through the triangles of a path.
* `MarkedSurface.CrossingPath.Follows`: a representative of an arc runs along such a path.
* `MarkedSurface.CrossingPath.IsCrossingSequence`: it does so with the fewest crossings.
-/

open Set Surface
open scoped Manifold

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

namespace CrossingPath

variable {R : Realisation o T} {d : ℕ}

/-- The point `x` of the plane of barycentric coordinates lies on the open side `k` of the
triangle: its coordinate opposite that side is zero and the other two are positive. -/
def OnSide (k : Fin 3) (x : Fin 3 → ℝ) : Prop :=
  x (k + 2) = 0 ∧ 0 < x k ∧ 0 < x (k + 1)

/-- The parametrised curve `g` *passes through* the triangles of the path `c`, cut by the times
`0 = t 0 < ⋯ < t (d + 1) = 1` and given on `[t j, t (j + 1)]` by the curve `h j` in the closed
triangle `face j`: strictly in between `h j` is inside the open triangle and `g` is its image, and
at `t (j + 1)` it is on the side `exit j` and `h (j + 1)` on the side `entry j`. So `g` crosses the
arcs of the triangulation exactly at the times `t 1, …, t d`. -/
def PassesThrough (c : CrossingPath R.triangulation.side d) (g : ℝ → S) (t : Fin (d + 2) → ℝ)
    (h : Fin (d + 1) → ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (d + 1)) = 1 ∧
    (∀ j : Fin (d + 1), ContinuousOn (h j) (Icc (t j.castSucc) (t j.succ))) ∧
    (∀ j : Fin (d + 1), ∀ s ∈ Ioo (t j.castSucc) (t j.succ), ∃ hx : h j s ∈ idealTriangle,
      (∀ i, 0 < h j s i) ∧ (R.triangulation.faceMap (c.face j) ⟨h j s, hx⟩).1 = g s) ∧
    ∀ j : Fin d, OnSide (c.exit j) (h j.castSucc (t j.castSucc.succ)) ∧
      OnSide (c.entry j) (h j.succ (t j.succ.castSucc))

/-- A representative of the arc `γ` *runs along* the path `c`: a simple parametrisation of it,
between marked points, passes through the triangles of `c` in their order, leaving each open
triangle through the side `exit j` into the next one through the side `entry j`.

See more: msw-positivity-cluster-algebras p.15
Convention: transversality is expressed by the representative passing from one open triangle into the next through an open side; curves are only continuous. -/
def Follows (c : CrossingPath R.triangulation.side d) (γ : Arc (𝓡∂ 2) M) : Prop :=
  ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
    c.PassesThrough g t h ∧ γ.IsRepresentative (g '' Icc 0 1) ∧
    InjOn g (Ico 0 1) ∧ InjOn g (Ioc 0 1) ∧ g 0 ∈ M ∧ g 1 ∈ M

/-- The path `c` is a *crossing sequence* of the arc `γ`: a representative of `γ` runs along `c`,
and none runs along a path with fewer crossings. So it lists the triangles and the crossed arcs
met by `γ`, isotoped to meet the arcs of `T` transversally and minimally.

See more: msw-positivity-cluster-algebras p.15
See more: msw-positivity-cluster-algebras p.19
Convention: the direction of `γ` is that of the path, so the reversed path is another crossing sequence. -/
def IsCrossingSequence (c : CrossingPath R.triangulation.side d) (γ : Arc (𝓡∂ 2) M) : Prop :=
  c.Follows γ ∧ ∀ (d' : ℕ) (c' : CrossingPath R.triangulation.side d'), c'.Follows γ → d ≤ d'

end CrossingPath

end MarkedSurface
