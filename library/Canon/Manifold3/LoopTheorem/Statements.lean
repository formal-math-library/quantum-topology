/-
The loop theorem for piecewise-linear 3-manifolds.
-/
import Canon.PL.Groupoid
import Canon.PL.Map
import Canon.PL.Subsurface
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Contractible

/-!
# The loop theorem

The statement of the loop theorem of Papakyriakopoulos (in the generality of Stallings) for a
piecewise-linear 3-manifold `M` with boundary: a charted space over the closed half-space
`EuclideanHalfSpace 3` whose coordinate changes lie in `PL.plGroupoid (𝓡∂ 3)`.  The boundary of
`M` is the set `TopManifold.boundary 3 M` of its boundary points.  The piecewise-linear disc is
the square `Set.Icc (-1) 1` of `Fin 2 → ℝ`, and its boundary circle is the frontier of the
square.
-/

open scoped Manifold

namespace Manifold3

/-- **Loop theorem.**  Let `M` be a piecewise-linear 3-manifold with boundary, Hausdorff and
second countable, and let `F` be a piecewise-linear subsurface of the boundary of `M`.  If, for
some base point `x` of `F`, the homomorphism `π₁(F, x) → π₁(M, x)` induced by the inclusion is
not injective, then there is an injective piecewise-linear map `g` of the square into `M` which
carries exactly the frontier of the square into the boundary of `M`, and whose restriction to
that frontier is a map into `F` that is not null-homotopic in `F`.

No compactness or connectedness of `M` or `F` is assumed.

Catalogue: qt-thm-loop-theorem
Convention: the piecewise-linear disc is the square of side two in the plane, and its boundary circle is the frontier of the square.
First proved or stated (we believe): Papakyriakopoulos (1957), On solid tori; Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots; Stallings (1960), On the loop theorem [general form]. -/
theorem loop_theorem {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [PL.IsPLManifold (𝓡∂ 3) M]
    (F : Set M) (hF : PL.IsBoundarySubsurface F) (hFM : F ⊆ TopManifold.boundary 3 M) (x : F)
    (hker : ¬ Function.Injective
      (FundamentalGroup.map ((ContinuousMap.id M).restrict F) x)) :
    ∃ g : C(Set.Icc (-1 : Fin 2 → ℝ) 1, M),
      PL.IsPLMap (𝓡∂ 3) g ∧ Function.Injective g ∧
      (∀ p, g p ∈ TopManifold.boundary 3 M ↔
        (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)) ∧
      ∃ c : C({p : Set.Icc (-1 : Fin 2 → ℝ) 1 //
          (p : Fin 2 → ℝ) ∈ frontier (Set.Icc (-1 : Fin 2 → ℝ) 1)}, F),
        (∀ p, (c p : M) = g p) ∧ ¬ c.Nullhomotopic := sorry

end Manifold3
