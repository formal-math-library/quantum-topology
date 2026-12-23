/-
p₁-structures on oriented manifolds of dimension at most three.
-/
import Canon.Manifold.P1Lift

/-!
# p₁-structures

A p₁-structure on an oriented manifold of dimension at most three is a lift of the classifying map
of its stable tangent bundle to the homotopy fibre of `p₁`, `Manifold.P1Lift`.  A bordism category
with p₁-structures has such lifts on its circles and surfaces, and on its 3-manifolds their homotopy
classes relative to the boundary.  This file has both for a single manifold.

## Main definitions

* `Manifold.P1Structure o k`: a p₁-structure on the oriented manifold `(M, o)`.
* `Manifold.P1Structure.Homotopic`: homotopy of p₁-structures relative to the boundary.
* `Manifold.P1Structure.Class`: the homotopy classes relative to the boundary.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **p₁-structure** on a single manifold `M` with orientation `o`, of dimension `d` with
`k + d = 3`: a lift of the classifying map of its stable tangent bundle through the homotopy fibre
of `p₁`.  It is given as a trivialization of the complexification of `ℝᵏ ⊕ TM` that respects its
determinant: for every point `x` an `ℝ`-linear map `ℝᵏ × T_x M → ℂ³`, continuous on `ℝᵏ × TM`, such
that the standard basis of `ℝᵏ` followed by a basis of `T_x M` goes to three vectors of `ℂ³` whose
determinant is a non-zero real number, positive exactly when the basis is positive (so that a point
of sign `-1` has negative determinant).  These vectors are then a basis of `ℂ³`, so the map extends
to a `ℂ`-linear isomorphism `(ℝᵏ × T_x M) ⊗ ℂ ≃ ℂ³`.

The homotopy classes relative to the boundary, which a bordism category has on 3-manifolds, are
`P1Structure.Class`.

See more: freed-remarks-chern-simons p.16
See more: schommer-pries-invertible-tft p.61
Convention: the part defined here is the lift on one manifold, as a trivialization of the complexified stable tangent bundle with positive real determinant, equivalent in dimension ≤ 3, ℝᵏ in front; classes rel boundary are `P1Structure.Class`, a bordism category with collars and gluing is a separate notion. -/
abbrev P1Structure [FiniteDimensional ℝ E] (o : Orientation I M) (k : ℕ) :=
  P1Lift o k

namespace P1Structure

variable [FiniteDimensional ℝ E] {o : Orientation I M} {k : ℕ}

/-- Two p₁-structures are homotopic relative to the boundary when they are the ends of a family
of p₁-structures, continuous jointly in the parameter and on `ℝᵏ × TM`, that is constant at the
points of the boundary of `M`.  In particular homotopic structures agree on the boundary. -/
abbrev Homotopic (φ ψ : P1Structure o k) : Prop :=
  P1Lift.Homotopic φ ψ

/-- The homotopy classes of p₁-structures relative to the boundary: on a 3-manifold (`k = 0`)
these are the p₁-structures that a bordism category uses.

See more: schommer-pries-invertible-tft p.61
See more: freed-remarks-chern-simons p.16
Convention: the part defined here is the homotopy classes, relative to the boundary, of p₁-structures on one manifold of dimension at most three; a bordism category with collars and gluing is a separate notion. -/
def Class (o : Orientation I M) (k : ℕ) : Type _ :=
  Quot (Homotopic (o := o) (k := k))

end P1Structure

end Manifold
