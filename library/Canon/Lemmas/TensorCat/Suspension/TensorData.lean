import Canon.Lemmas.TensorCat.Suspension.BoxFields
import Canon.Lemmas.TensorCat.Suspension.ModLinear
import Canon.Lemmas.TensorCat.Suspension.PairingExists
import Canon.Lemmas.TensorCat.Suspension.TwoUnitors
import Canon.Lemmas.TensorCat.Suspension.UnitFields

/-!
# The monoidal bicategory of chosen products is linear

The tensor product of the monoidal bicategory of semisimple module categories given by the chosen
products is linear on transformations.

## Main results

* `TensorCat.Suspension.Products.isLinear`: the monoidal bicategory is linear.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

section Linear

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A]

/-- The monoidal bicategory of the chosen products is linear. -/
theorem Products.isLinear (P : Products.{w, v, u} k A) : P.monoidalBicategory.IsLinear k where
  toLocallyLinear := SemisimpleModuleCat.locallyLinear
  map₂_add_smul_right η θ θ' c := P.tensorHom₂_add_smul_right η θ θ' c
  map₂_add_smul_left η η' θ c := P.tensorHom₂_add_smul_left η η' θ c

end Linear

end TensorCat.Suspension

end
