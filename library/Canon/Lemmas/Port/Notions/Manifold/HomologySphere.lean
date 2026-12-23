import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Lemmas.Port.Notions.Manifold.FirstHomology

/-!
# Homology spheres of dimension three

A closed connected orientable 3-manifold has the integral homology of the 3-sphere exactly when
its first homology group vanishes, and the rational homology exactly when that group is finite.
-/

namespace Port

variable (M : Type*) [TopologicalSpace M]

/-- A closed, connected, orientable topological 3-manifold.

-/
structure IsClosedOrientableThreeManifold : Prop where
  isClosedManifold : IsClosedTopologicalManifold 3 M
  connectedSpace : ConnectedSpace M
  isOrientable : IsOrientableManifold 3 M

/-- An integral homology 3-sphere: a closed, connected, orientable topological 3-manifold whose
first homology group is trivial.

-/
structure IsIntegralHomologySphere : Prop extends IsClosedOrientableThreeManifold M where
  subsingleton_firstHomology : ∀ x : M, Subsingleton (AbelianizedFundamentalGroup M x)

/-- A rational homology 3-sphere: a closed, connected, orientable topological 3-manifold whose
first homology group is finite.

-/
structure IsRationalHomologySphere : Prop extends IsClosedOrientableThreeManifold M where
  finite_firstHomology : ∀ x : M, Finite (AbelianizedFundamentalGroup M x)

/-- A `ℤ/r`-homology 3-sphere: a closed, connected, orientable topological 3-manifold with
vanishing first homology with coefficients in `ℤ/r`, that is, every class in the first integral
homology is `r` times a class.

-/
structure IsModHomologySphere (r : ℕ) : Prop extends IsClosedOrientableThreeManifold M where
  exists_nsmul_eq : ∀ (x : M) (a : AbelianizedFundamentalGroup M x), ∃ b, r • b = a

end Port
