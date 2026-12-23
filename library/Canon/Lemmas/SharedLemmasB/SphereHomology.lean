import Canon.AlgebraicTopology.HomologySphere
import Canon.AlgebraicTopology.SingularChainComplex.Homology

/-!
# Homology spheres and the homology functor

`AlgebraicTopology.HasHomologyOfSphere` compares the singular homology modules of a space with those
of a sphere; `AlgebraicTopology.singularHomologyB` is singular homology as a functor.  The modules
are the values of the functor.

## Main results

* `SharedLemmasB.SphereHomology.singularHomology_eq`: the modules are the values of the functor.
* `SharedLemmasB.SphereHomology.hasHomologyOfSphere_iff`: homology spheres in terms of the functor.
-/

open AlgebraicTopology

universe u v

namespace SharedLemmasB.SphereHomology

/-- The singular homology modules are the values of the homology functor. -/
theorem singularHomology_eq (R : Type v) [CommRing R] (n : ℕ) (X : Type u) [TopologicalSpace X] :
    singularHomology R n X = (singularHomologyB R n).obj (TopCat.of X) :=
  rfl

/-- **Homology spheres in terms of the functor.**  A space has the homology of the `d`-sphere when
the homology functors take isomorphic values on the two spaces. -/
theorem hasHomologyOfSphere_iff {R : Type v} [CommRing R] {d : ℕ} {X : Type u}
    [TopologicalSpace X] :
    HasHomologyOfSphere R d X ↔ ∀ n, Nonempty ((singularHomologyB R n).obj (TopCat.of X) ≃ₗ[R]
      (singularHomologyB R n).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
  Iff.rfl

end SharedLemmasB.SphereHomology
