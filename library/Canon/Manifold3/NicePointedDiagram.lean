/-
Nice pointed Heegaard diagrams.
-/
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Nice pointed Heegaard diagrams

A pointed Heegaard diagram of a closed three-manifold consists of a Heegaard surface, two
families of attaching circles and `k ≥ 1` basepoints off the circles, one in every piece of the
surface cut along either family.  The two families together cut the surface into regions.  The
diagram is *nice* when each region that holds no basepoint is a bigon or a square: an open disc
with two or with four corners.

## Main definitions

* `Manifold3.IsNicePointedHeegaardDiagram g k H₁ H₂ α β w`: the circles `α`, `β` and the
  basepoints `w` form a nice pointed Heegaard diagram on the Heegaard splitting `(H₁, H₂)`.

The predicate is the conjunction of `Manifold3.IsPointedHeegaardDiagram` and of
`Manifold3.IsNiceDiagram` for the Heegaard surface and the set of the basepoints; the tests
give it in the form with regions, bigons and squares written out.
-/

open Set

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The closed curves `α 0, …, α (g + k - 2)` and `β 0, …, β (g + k - 2)` and the points
`w 0, …, w (k - 1)` form a *nice pointed Heegaard diagram*, of genus `g` with `k` basepoints, on
the Heegaard splitting `(H₁, H₂)` of the space `M`.

This means two things.  First, they form a pointed Heegaard diagram: `(H₁, H₂)` is a Heegaard
splitting of genus `g` with Heegaard surface `H₁ ∩ H₂`; the `α i` are pairwise disjoint simple
closed curves on the surface which bound discs in the handlebody `H₁`, the `β j` are pairwise
disjoint simple closed curves on the surface which bound discs in the handlebody `H₂`, and an
`α` curve crosses a `β` curve transversally wherever they meet; there is at least one basepoint,
the basepoints are distinct points of the surface off all the curves, and every connected
component of the surface without the `α` curves, and every connected component of the surface
without the `β` curves, holds exactly one of them.

Second, call a *region* a connected component of the surface without the `α` and the `β`
curves.  Every region that contains none of the basepoints is a *bigon* or a *square*: it is
homeomorphic to an open disc and has exactly two, respectively exactly four, corners.  The
corners of a region are the quadrants at the crossing points of an `α` curve with a `β` curve
which lie in the region, so that a crossing point is counted once for each of its four
quadrants in the region.  Nothing is asked of the regions that contain a basepoint.

See more: sarkar-wang-algorithm-heegaard-floer p.5
See more: sarkar-wang-algorithm-heegaard-floer p.2
Convention: the three-manifold is the space `M` with its Heegaard splitting, which makes it compact and connected; no orientation of `M` or of the surface is recorded, as the condition does not use one; the curves are parametrised circles of which only the images matter. -/
def IsNicePointedHeegaardDiagram [T2Space M] (g k : ℕ) (H₁ H₂ : Set M)
    (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M) : Prop :=
  IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w)

end Manifold3
