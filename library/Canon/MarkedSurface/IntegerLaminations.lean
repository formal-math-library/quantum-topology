/-
The set of the integer laminations of a marked surface.
-/
import Canon.MarkedSurface.Lamination

/-!
# The integer laminations of a marked surface

An integer lamination of a marked surface is a finite collection of pairs `(a, C)` of a positive
integer `a` and an irreducible diagram `C` with one component, a simple arc or a simple loop, in
which two different curves do not cross and are not ambient isotopic.  The integer laminations
index the bases of bangles, bands and bracelets of the skein algebra of the surface.

## Main definitions

* `MarkedSurface.integerLaminations M`: the set of the integer laminations of the surface with
  the set `M` of marked points.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The integer laminations of the marked surface `(S, M)`: the finite unordered collections
`μ = {(a₁, C₁), …, (aₖ, Cₖ)}` of pairs of a positive integer `aᵢ` and an irreducible diagram `Cᵢ`
with exactly one component, a single arc or a single closed loop, such that for `i ≠ j` the
diagrams `Cᵢ` and `Cⱼ` do not cross, every common point being a marked point, and are not ambient
isotopic.  The collection is recorded as the finitely supported function that takes each curve
`Cᵢ` to its weight `aᵢ` and every other subset of `S` to `0`.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.5
Convention: a collection of pairs `(aᵢ, Cᵢ)` is the finitely supported function `Cᵢ ↦ aᵢ` on the subsets of the surface, so its curves are different sets with positive weights and the empty collection is the zero function; two arcs may share marked end points. -/
def integerLaminations (M : Set S) : Set (Set S →₀ ℕ) :=
  {μ | IsIntegerLamination M μ}

end MarkedSurface
