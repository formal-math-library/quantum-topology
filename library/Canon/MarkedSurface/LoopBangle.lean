/-
The bangles of a simple loop on a marked surface: the diagrams of parallel copies of the loop.
-/
import Canon.MarkedSurface.Skein

/-!
# The bangles of a simple loop

On a marked surface `Σ = (S, M)` the classes of diagrams are multiplied by taking the union of
two representatives that cross transversally.  For a simple loop `L` and an integer `k > 0` the
`k`-th bangle `Bang_k(L)` is the `k`-th power of `L` for this product: the diagram made of `k`
parallel copies of `L`.

Here a diagram is recorded by its image, a subset of `S`.  A `k`-th bangle of `L` is a union of
`k` pairwise disjoint subsets, each the image of `L` under an isotopy of the marked surface.
Disjoint diagrams are in transverse position, so that the class of such a union in the skein
algebra is the `k`-th power of the class of `L`.

## Main definitions

* `MarkedSurface.IsSimpleLoop M L`: the subset `L` is a simple loop of the surface with the set
  `M` of marked points.
* `MarkedSurface.IsBangle M L k K`: the subset `K` is a `k`-th bangle of the simple loop `L`.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The subset `L` of `S` is a *simple loop* of the marked surface `(S, M)`: a curve diagram
with a single component, which is closed and has no double point, and which is not trivial.
In terms of the image: `L` is a curve diagram, it is connected and contains no marked point (one
component, a loop and not an arc), it has no crossing, and it is not the boundary circle of a
closed disc that contains no marked point (it bounds no disc in `S \ M`). -/
def IsSimpleLoop (M L : Set S) : Prop :=
  IsCurveDiagram M L ∧ IsConnected L ∧ L ∩ M = ∅ ∧
    (∀ p, ¬ (p ∈ L ∧ p ∉ M ∧ PlanarAt L p cross)) ∧
    ¬ ∃ B : Set S, IsDisk B L ∧ B ∩ M = ∅

/-- The subset `K` of `S` is a *`k`-th bangle* `Bang_k(L)` of the simple loop `L` of the marked
surface `(S, M)`, for an integer `k > 0`: it consists of `k` parallel copies of `L`.  That is,
`K` is the union of `k` subsets `P 0, …, P (k - 1)` of `S`, no two of which meet, and each of
which is ambient isotopic to `L` relative to the marked points.

Two disjoint diagrams cross transversally, and the class of the union of two diagrams that cross
transversally is the product of their classes; so a `k`-th bangle of `L` represents the `k`-th
power `L ^ k` of the class of `L`.  A first bangle of `L` is a diagram ambient isotopic to `L`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
Convention: a bangle is a diagram, recorded by its image, and the relation holds of every union of `k` pairwise disjoint ambient isotopic copies of `L`; the class of all of them is `L ^ k`. -/
def IsBangle (M L : Set S) (k : ℕ) (K : Set S) : Prop :=
  IsSimpleLoop M L ∧ 0 < k ∧ ∃ P : Fin k → Set S, (∀ i, AmbientIsotopic M L (P i)) ∧
    Pairwise (fun i j => Disjoint (P i) (P j)) ∧ K = ⋃ i, P i

end MarkedSurface
