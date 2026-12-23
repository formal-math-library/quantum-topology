/-
The entries of the S-matrix of Rowell and Wang on any representatives and any duals.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.ModularRep

/-!
# The entries of the S-matrix

The entry of `TensorCat.dualSMatrix` at two classes of simple objects is defined with a chosen
object of each class and a chosen dual of the first one. Any others give the same entry.

## Main results

* `TensorCat.dualSMatrix_eq_of_iso`
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The entry at the classes of `X` and `Y` is the trace of the double braiding of `X'` with `Y`,
for any dual `X'` of `X`. -/
theorem dualSMatrix_eq_of_iso (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) {a b : SimpleClass C} {X X' Y : C} [ExactPairing X X'] (e : X ≅ a.out)
    (f : Y ≅ b.out) : dualSMatrix k θ a b = endScalar k (sPairing θ X' Y) := by
  have : ExactPairing a.out X' := exactPairingCongrLeft e.symm
  exact congrArg (endScalar k)
    (sPairing_congr θ (rightDualIso (HasRightDual.exact (X := a.out)) this) f.symm)

end TensorCat
