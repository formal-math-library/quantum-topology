import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Mathlib.Algebra.Homology.EulerCharacteristic

/-!
# The Euler characteristic of a space

Mathlib's homological Euler characteristic, applied to the integral singular chain complex of a
space. It is meant for compact manifolds and surfaces with boundary, orientable or not.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Port

/-- The Euler characteristic `χ(X) = Σ (-1)ⁿ rank Hₙ(X; ℤ)` of a space: Mathlib's homological
Euler characteristic of its integral singular chain complex.

-/
def eulerCharacteristic (X : Type) [TopologicalSpace X] : ℤ :=
  (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X)).homologyEulerChar

end Port

end
