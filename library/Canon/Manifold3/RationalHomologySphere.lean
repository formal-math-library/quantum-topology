/-
Rational homology 3-spheres and the order of their first homology group.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rational homology 3-spheres

A rational homology 3-sphere is a closed connected 3-manifold with `H₁(M; ℚ) = 0`.  The first
integral homology group of a closed manifold is finitely generated, so this says that
`H₁(M; ℤ)` is finite; its number of elements is `|H₁(M; ℤ)|`.

## Main definitions

* `Manifold3.firstHomologyOrder M`: the number of elements of `H₁(M; ℤ)`, `0` if it is infinite.
* `Manifold3.IsRationalHomologySphere I M`: `M` is a rational homology 3-sphere.
-/

universe u

namespace Manifold3

/-- The order `|H₁(M; ℤ)|` of the first singular homology group of the space `M` with integer
coefficients: its number of elements, and `0` if the group is infinite.

See more: detcherry-kalfagianni-sikora-small-manifolds p.38
Convention: the source counts the elements of a finite group; an infinite group, outside its setting, gets `0`, as does `Nat.card`. -/
noncomputable def firstHomologyOrder (M : Type u) [TopologicalSpace M] : ℕ :=
  Nat.card (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))

/-- The space `M`, with an atlas modelled on `I`, is a **rational homology 3-sphere**: a closed
connected 3-manifold whose first homology group with integer coefficients is finite.

In full: the model vector space has dimension three; `M` is Hausdorff, compact and has no
boundary point; `M` is connected; and `H₁(M; ℤ)` is finite.  No smooth structure and no
orientation is asked for; for an oriented `M` the condition is that the rational homology is
that of the 3-sphere, by Poincaré duality.

See more: afw-3-manifold-groups p.40
Convention: the source says `b₁(M) = 0` for a closed orientable 3-manifold; as `H₁` of a closed manifold is finitely generated this is the finiteness of `H₁(M; ℤ)`; connectedness is made explicit and an orientation is given apart. -/
def IsRationalHomologySphere {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  Module.finrank ℝ E = 3 ∧ T2Space M ∧ CompactSpace M ∧ BoundarylessManifold I M ∧
    ConnectedSpace M ∧
    Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))

end Manifold3
