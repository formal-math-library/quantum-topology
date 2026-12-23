/-
The S-matrix and the choice of the duals.
-/
import Canon.Lemmas.TensorCat.GaussSum

/-!
# The S-matrix does not depend on the choice of the duals

Traces do not depend on the chosen duals, hence neither do the entries of the S-matrix.

## Main results

* `TensorCat.sMatrix_eq_of_rightRigid`: the S-matrix for two choices.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The S-matrix does not depend on the choice of the duals. -/
theorem sMatrix_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @sMatrix k _ C _ _ _ _ _ r₁ θ = @sMatrix k _ C _ _ _ _ _ r₂ θ := by
  funext a b
  unfold sMatrix sPairing
  rw [ribbonTrace_eq_of_rightRigid r₁ r₂]

end TensorCat
