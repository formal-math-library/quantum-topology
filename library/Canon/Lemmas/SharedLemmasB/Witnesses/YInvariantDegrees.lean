/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Clasper.YFiltration
import Canon.Manifold3.FiniteType.Sanity

/-!
# Two notions of degree for invariants of homology spheres

`Clasper.IsYInvariantOfDegree M d` is about homomorphisms on the free abelian group on the closed
oriented 3-manifolds which are `Y_1`-equivalent to `M`, and about families of graph claspers with
`d + 1` nodes.  `Manifold3.IsFiniteTypeOfDegree`, for the filtration by Y-graphs, is about linear
forms on the free module on the homology spheres, and about families of `d + 1` Y-graphs.

A manifold which is `Y_1`-equivalent to a homology sphere is one, so a linear form of the second
kind restricts to a homomorphism of the first kind for every homology sphere `M`.  If all these
restrictions have degree `d`, then so has the linear form.

## Main results

* `SharedLemmasB.YInvariantDegrees.toHomologySphereClass`: the classes of the manifolds which are
  `Y_1`-equivalent to a homology sphere, as classes of homology spheres.
* `SharedLemmasB.YInvariantDegrees.isFiniteTypeOfDegree`: the comparison of the degrees.
-/

open scoped Manifold

namespace SharedLemmasB.YInvariantDegrees

variable {M : BordismB.ClosedOrientedManifold 3}

/-- The class of a manifold which is `Y_1`-equivalent to a homology sphere, as a class of homology
spheres. -/
def toHomologySphereClass (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    Clasper.YClass M → Manifold3.HomologySphereClass :=
  Quot.map (fun N => ⟨N.1, N.2.isIntegralHomologySphere_iff.1 hM⟩) fun _ _ h => h

/-- **The degree of Goussarov and Habiro bounds the degree for Y-graphs**: a linear form on the
free module on the homology spheres is a finite type invariant of degree `d` for the filtration by
Y-graphs if, for every homology sphere `M`, its restriction to the manifolds `Y_1`-equivalent to
`M` is a finite type invariant of degree `d` for the clasper filtration of `M`. -/
theorem isFiniteTypeOfDegree {d : ℕ} {w : (Manifold3.HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ}
    (h : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
      Clasper.IsYInvariantOfDegree M d
        (FreeAbelianGroup.lift fun c => w (Finsupp.single (toHomologySphereClass hM c) 1))) :
    Manifold3.IsFiniteTypeOfDegree (Manifold3.yFiltration ℤ) d w :=
  ⟨.inr (.inr rfl), Submodule.span_le.2 fun _ ⟨M, _, _, hM, hx⟩ =>
    Manifold3.FiniteTypeSanity.apply_eq_zero_of_isYInvariantOfDegree (h M hM)
      (fun _ _ _ => (FreeAbelianGroup.lift_apply_of _ _).symm) hx⟩

end SharedLemmasB.YInvariantDegrees
