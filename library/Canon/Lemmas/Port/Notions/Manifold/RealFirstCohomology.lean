import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

/-!
# First cohomology with real coefficients

The first real cohomology of a space is taken in the universal coefficient form, as the additive
maps on first singular homology.

## Main definitions

* `Port.RealFirstCohomology X`, with `Port.RealFirstCohomology.map f`.
-/

noncomputable section

namespace Port

/-- The first cohomology group `H¹(X; ℝ)` of a space, a real vector space: the homomorphisms from
the first singular homology group to `ℝ`.

-/
abbrev RealFirstCohomology (X : Type) [TopologicalSpace X] : Type :=
  singularHomology 1 X →+ ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The linear map `f* : H¹(Y; ℝ) → H¹(X; ℝ)` induced by a continuous map `f : X → Y`.
-/
def RealFirstCohomology.map (f : C(X, Y)) :
    RealFirstCohomology Y →ₗ[ℝ] RealFirstCohomology X where
  toFun u := u.comp (singularHomologyMap 1 f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Port

end
