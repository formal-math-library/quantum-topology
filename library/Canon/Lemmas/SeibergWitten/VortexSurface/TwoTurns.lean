/-
Two turns of unit vectors, one after the other.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedForms

/-!
# Two turns

Unit vectors are turned by unit quaternions, first from `k` to `f` and then from `f` to `n`.  If one
of the two turns is trivial, or if the second goes back, then this is the turn from `k` to `n`.

## Main results

* `SeibergWitten.VortexSurface.star_turnPath`: the turn back.
* `SeibergWitten.VortexSurface.turnPath_mul_turnPath`: **two turns.**
-/

open SeibergWitten.LargeField Set
open scoped Quaternion

namespace SeibergWitten.VortexSurface

/-- The turn back. -/
theorem star_turnPath (v w : Fin 3 → ℝ) (r : ℝ) : star (turnPath v w r) = turnPath w v r := by
  have h1 : star (1 - r • (imQ w * imQ v)) = 1 - r • (imQ v * imQ w) := by
    rw [star_sub, Quaternion.star_smul, star_mul, star_one, star_imQ, star_imQ, neg_mul_neg]
  rw [turnPath, turnPath, Quaternion.star_smul, h1, ← h1, norm_star]

/-- **Two turns** are one if one of them is trivial, or if the second goes back. -/
theorem turnPath_mul_turnPath {k f n : Fin 3 → ℝ} (h : k = n ∨ f = n) (h1 : 0 < 1 + n ⬝ᵥ f) {r : ℝ}
    (hr : r ∈ Icc 0 1) : turnPath f n r * turnPath k f r = turnPath k n r := by
  rcases h with rfl | rfl
  · rw [← star_turnPath f k, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      norm_turnPath h1 hr, mul_one, Quaternion.coe_one, turnPath_self k hr.1]
  · rw [turnPath_self f hr.1, one_mul]

end SeibergWitten.VortexSurface
