/-
Turaev's refined abelian Reidemeister torsion of a closed oriented 3-manifold with a complex spin
structure.
-/
import Canon.EulerStructure.Canonical
import Canon.EulerStructure.Torsion
import Canon.Manifold.CanonicalHomologyOrientation

/-!
# The refined torsion `τ^φ(M, σ)` of a closed oriented 3-manifold

Let `M` be a closed connected oriented 3-manifold, `H = H₁(M)` and `φ : H → ℂ^*` a homomorphism,
extended linearly to a ring homomorphism `ℤ[H] → ℂ`.  The Reidemeister torsion of `M` twisted by
`φ` is defined up to a sign and up to the values of `φ`.  Turaev removes the second indeterminacy
by an Euler structure and the first by a homology orientation: his torsion `τ^φ(X, e, ω)` is
defined for a finite CW complex `X`, a combinatorial Euler structure `e` and a homology
orientation `ω` (`Topology.CWComplex.IsEulerTorsion`).

On the 3-manifold `M` the Euler structures are the complex spin structures, and there is a
canonical homology orientation `ω_M`, so that a complex spin structure `σ` alone gives a complex
number `τ^φ(M, σ)`: the torsion `τ^φ(X, e, ω_M)` of a triangulation `X` of `M` and of the
combinatorial Euler structure `e` of `X` that corresponds to `σ`.

## Main definitions

* `Manifold3.IsRefinedTorsion o φ σ t`: the complex number `t` is the refined torsion
  `τ^φ(M, σ)`.
-/

universe u

open scoped Manifold
open Topology Topology.CWComplex AlgebraicTopology

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The complex number `t` is **Turaev's refined abelian Reidemeister torsion** `τ^φ(M, σ)` of
the closed connected 3-manifold `M` with the orientation `o`, for a homomorphism
`φ : H₁(M) → ℂ^*` and a complex spin structure `σ` of `M`, given as a smooth Euler structure:
the class of a nonsingular vector field on `M`.

The homomorphism `φ` is extended linearly to a ring homomorphism `ℤ[H₁(M)] → ℂ`, and `M` is given
its canonical homology orientation `ω_M` (`Manifold.IsCanonicalHomologyOrientation`).  The
torsion is computed in a `C¹` triangulation `T` of `M`: it is Turaev's torsion `τ^φ(X, e, ω_M)`
(`Topology.CWComplex.IsEulerTorsion`) of a finite CW structure `X` on `M` whose closed cells are
the closed simplices of `T`, for the combinatorial Euler structure `e` of `X` that corresponds
to `σ` under Turaev's canonical correspondence (`SmoothEulerStructure.IsCanonical`).  That
torsion is `0` if the twisted chain complex `C^φ_*(X) = ℂ ⊗_{ℤ[H₁(M)]} C_*(X̂)` of the maximal
abelian covering is not acyclic, and otherwise it is the torsion of this complex, based by lifts
of the cells that represent `e`, with the sign given by `ω_M`.  It is the same in all
triangulations: `t` is the refined torsion when some such `T`, `X` and `e` have the torsion `t`,
and all of them have it.

See more: bcgp-non-semisimple-tqft p.52
See more: bcgp-non-semisimple-tqft p.52
See more: turaev-surgery-formula-torsions-sw p.15
Convention: a relation, true of at most one `t`; no `t` is the torsion unless `M` is closed and connected. A complex spin structure is a smooth Euler structure (Turaev's bijection); the CW decompositions are the `C¹` triangulations; `ℤ[H₁(M)]` is `MonoidAlgebra ℤ (Multiplicative H₁(M))`. -/
def IsRefinedTorsion [T2Space M] [BoundarylessManifold (𝓡 3) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →* ℂˣ)
    (σ : SmoothEulerStructure (𝓡 3) M) (t : ℂ) : Prop :=
  ∃ ωM : HomologyOrientation M, Manifold.IsCanonicalHomologyOrientation o ωM ∧
    (∃ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (e : EulerStructure M),
      SmoothEulerStructure.IsCanonical (𝓡 3) T e σ ∧
        Topology.CWComplex.IsEulerTorsion
          (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM t) ∧
    ∀ (T : TriangulationB M) (_ : CWComplex (Set.univ : Set M))
      (_ : CWComplex.Finite (Set.univ : Set M)) (e : EulerStructure M),
      SmoothEulerStructure.IsCanonical (𝓡 3) T e σ →
        Topology.CWComplex.IsEulerTorsion
          (MonoidAlgebra.lift ℤ ℂ _ ((Units.coeHom ℂ).comp φ)).toRingHom e ωM t

end Manifold3
