/-
Rational homology spheres with a Heegaard splitting.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Rational homology spheres with a Heegaard splitting

A 3-manifold with a Heegaard splitting is closed and connected, so it is a rational homology sphere
if its first homology group is finite.

## Main result

* `ComparisonTheorems.Walker.isRationalHomologySphere_of_isHeegaardSplitting`
-/

open scoped Manifold

namespace ComparisonTheorems.Walker

/-- A 3-manifold with a Heegaard splitting is a rational homology sphere if its first homology group
is finite. -/
theorem isRationalHomologySphere_of_isHeegaardSplitting {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {g : ℕ} {W₁ W₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) (h : Manifold3.firstHomologyOrder M ≠ 0) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M :=
  ⟨finrank_euclideanSpace_fin, inferInstance, hs.compactSpace, inferInstance, hs.connectedSpace,
    Nat.finite_of_card_ne_zero h⟩

end ComparisonTheorems.Walker
