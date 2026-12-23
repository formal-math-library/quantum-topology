/-
Three-space and its endomorphisms.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-space and its endomorphisms

* `Manifold3.KKT.VecThree`: three-space.
* `Manifold3.KKT.EndThree`: its endomorphisms.
-/

namespace Manifold3.KKT

/-- Three-space. -/
abbrev VecThree : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-space endomorphisms. -/
abbrev EndThree : Type := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)

end Manifold3.KKT
