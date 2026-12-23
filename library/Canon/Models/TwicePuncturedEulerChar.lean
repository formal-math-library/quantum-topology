import Canon.Models.TwicePuncturedPlane
import Canon.Models.TwicePuncturedVanishing

/-!
# A negative Euler characteristic

The plane without two points has no homology above degree one and a first Betti number two,
so its Euler characteristic is negative.
-/

namespace EulerCharModels

open AlgebraicTopology

/-- The twice punctured plane has Euler characteristic `1 - 2 = -1`. -/
theorem eulerChar_twicePunctured : eulerChar TwicePunctured = -1 := by
  apply eulerChar_twicePunctured_of_isZero
  exact fun k hk => isZero_HR_twicePunctured k hk

/-- Euler characteristics can be negative. -/
theorem exists_eulerChar_neg : ∃ (X : Type) (_ : TopologicalSpace X), eulerChar X < 0 := by
  refine ⟨TwicePunctured, inferInstance, ?_⟩
  simp [eulerChar_twicePunctured]

end EulerCharModels
