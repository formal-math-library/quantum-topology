/-
Essential loops of a marked surface and the triangles that they run through.
-/
import Canon.MarkedSurface.BandGraph.GoodMatching
import Canon.MarkedSurface.SnakeGraph.Crossing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Essential loops

An essential loop is a simple closed curve in the interior of the surface, off the marked
points, that is not contractible in their complement, up to isotopy. A closed loop, which may
cross itself, is a continuous map of the circle into the complement of the marked points, up to
homotopy there. Cut at a point inside a triangle, a loop in transverse position runs along a path
of triangles whose first and last triangle are one.

## Main definitions

* `MarkedSurface.IsEssentialLoopCurve I M L`: the set `L` represents an essential loop.
* `MarkedSurface.EssentialLoop I M`: the essential loops.
* `MarkedSurface.CrossingPath.FollowsLoop`: a closed loop runs through a closed path of triangles.
* `MarkedSurface.CrossingPath.IsLoopCrossingSequence`: the crossing sequence of a closed loop.
-/

open Set
open scoped Manifold

noncomputable section

namespace MarkedSurface

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (M : Finset S)

/-- The subset `L` of `S` *represents an essential loop* of `(S, M)`: it is the image of an
injective continuous map of the circle into the interior of `S`, off the marked points, which is
not homotopic to a constant map in the complement of the marked points. So a loop around
punctures is essential, while in a surface without punctures this is contractibility in `S`.

See more: msw-bases-cluster-algebras p.4
Convention: contractible in `(S, M)` means contractible in `S` minus the marked points, homotopies crossing no puncture; a loop parallel to a boundary circle is allowed. -/
def IsEssentialLoopCurve (L : Set S) : Prop :=
  ∃ f : C(Circle, S), Function.Injective f ∧ range f = L ∧
    (∀ z, f z ∉ M ∧ f z ∉ I.boundary S) ∧
    ∀ g : C(Circle, ↥((↑M : Set S)ᶜ)), (∀ z, (g z : S) = f z) → ¬ g.Nullhomotopic

/-- The *essential loops* of `(S, M)`: the simple closed curves that are not
contractible in `S` minus the marked points, up to isotopy of `S` fixing the marked points.

See more: msw-bases-cluster-algebras p.4
Convention: isotopy is ambient, as for `MarkedSurface.Arc`; loops carry no direction. -/
def EssentialLoop : Type _ :=
  Quot fun L L' : {L : Set S // IsEssentialLoopCurve I M L} => AmbientIsotopic (↑M) L.1 L'.1

variable {I M}

/-- The curve `L` is a representative of the essential loop `ℓ`. -/
def EssentialLoop.IsRepresentative (ℓ : EssentialLoop I M) (L : Set S) : Prop :=
  ∃ hL : IsEssentialLoopCurve I M L, Quot.mk _ ⟨L, hL⟩ = ℓ

/-- The map `ζ` of the circle *parametrises* the essential loop `ℓ`: it is injective and its image
is a representative of `ℓ`. -/
def EssentialLoop.IsParametrisation (ℓ : EssentialLoop I M)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) : Prop :=
  Function.Injective ζ ∧ ℓ.IsRepresentative (range fun z => (ζ z).1)

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

namespace CrossingPath

variable {R : Realisation o T} {d : ℕ}

/-- The closed loop `ζ` itself *follows* the closed path `c`: cut at a point `p` inside the first
triangle, it is a path from `p` back to `p` that runs through the triangles of `c` in their order,
crossing exactly the arcs listed by `c`, and ends at `p` in the last triangle, which is the first.
The loop may cross itself.

See more: msw-bases-cluster-algebras p.16
Convention: the arc from `p` back to itself is `ζ` from an angle `θ` on, the orientation being that of `ζ`; `ζ` is in minimal position, as a closed path never turns back, so that no contractible loop follows one, and a kink, which changes no crossing, is counted in `MarkedSurface.IsLoopElement`. -/
def FollowsLoop (c : CrossingPath R.triangulation.side d)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) : Prop :=
  c.IsClosed ∧ ∃ (θ : ℝ) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
    c.PassesThrough (fun s => (ζ (Circle.exp (θ + 2 * Real.pi * s))).1) t h ∧
    h 0 0 = h (Fin.last d) 1 ∧ ∀ i, 0 < h 0 0 i

/-- The closed path `c` is a *crossing sequence* of the closed loop `ζ`, which may cross itself:
a loop homotopic to `ζ` off the marked points follows `c`, and none follows a closed path with
fewer crossings. So it lists the arcs that `ζ` crosses when it meets them transversally and as
seldom as possible, and its band graph is that of the loop. A path has a crossing and does not turn
back.

See more: msw-bases-cluster-algebras p.16
See more: msw-bases-cluster-algebras p.12
Convention: a closed loop is a map of the circle up to free homotopy off the marked points, in place of isotopy of immersed curves; its direction is the path's, the starting point is free; contractible loops have no sequence and kinks play no part; `S` is compact and connected, as in the source. -/
def IsLoopCrossingSequence [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (c : CrossingPath R.triangulation.side d)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) : Prop :=
  (∃ η, ζ.Homotopic η ∧ c.FollowsLoop η) ∧
    ∀ (d' : ℕ) (c' : CrossingPath R.triangulation.side d'),
      (∃ η, ζ.Homotopic η ∧ c'.FollowsLoop η) → d ≤ d'

/-- A crossing sequence of a closed loop is a closed path. -/
theorem IsLoopCrossingSequence.isClosed [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {c : CrossingPath R.triangulation.side d} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hc : c.IsLoopCrossingSequence ζ) : c.IsClosed :=
  hc.1.elim fun _ h => h.2.1

end CrossingPath

end MarkedSurface
