import Canon.Lemmas.TensorCat.FRS.ColumnRow
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The product of two fields, with twisted actions

* `FGModuleCat.productFrobenius`: the rational pairs as a Frobenius object.
* `FGModuleCat.swapHom`: the exchange of the two factors.
* `FGModuleCat.twistedLeft`, `FGModuleCat.twistedRight`: the pairs as bimodules over themselves,
  one action being twisted by the exchange.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

namespace FGModuleCat

/-- The product of two copies of the field as a Frobenius object. -/
abbrev productFrobenius : FrobeniusObj pairs :=
  weightedFrobenius ℚ (fun _ : Fin 2 => (1 : ℚˣ))

attribute [local instance] productFrobenius

/-- The exchange of the two factors. -/
def swapHom : pairs ⟶ pairs :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)))

/-- The product algebra with the left action twisted by the exchange. -/
def twistedLeft : BimoduleStructure pairs pairs pairs where
  actLeft := swapHom ▷ pairs ≫ μ[pairs]
  actRight := μ[pairs]
  one_actLeft := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun r b => by
    change (algebraMap ℚ (Fin 2 → ℚ) r ∘ Equiv.swap 0 1) * (show Fin 2 → ℚ from b) = r • b
    funext i; simp))
  mul_actLeft := hom_ext₃ fun a b x => by
    change ((show Fin 2 → ℚ from a) * b) ∘ Equiv.swap 0 1 * (show Fin 2 → ℚ from x) =
      ((show Fin 2 → ℚ from a) ∘ Equiv.swap 0 1) *
        ((show Fin 2 → ℚ from b) ∘ Equiv.swap 0 1 * (show Fin 2 → ℚ from x))
    funext i; simp [_root_.mul_assoc]
  actRight_one := MonObj.mul_one _
  actRight_mul := hom_ext₃' fun x a b =>
    (_root_.mul_assoc (show Fin 2 → ℚ from x) a b).symm
  actLeft_actRight := hom_ext₃ fun a x b => _root_.mul_assoc
    ((show Fin 2 → ℚ from a) ∘ Equiv.swap 0 1) x b

/-- The product algebra with the right action twisted by the exchange. -/
def twistedRight : BimoduleStructure pairs pairs pairs where
  actLeft := μ[pairs]
  actRight := pairs ◁ swapHom ≫ μ[pairs]
  one_actLeft := MonObj.one_mul _
  mul_actLeft := MonObj.mul_assoc _
  actRight_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun b r => by
    change (show Fin 2 → ℚ from b) * (algebraMap ℚ (Fin 2 → ℚ) r ∘ Equiv.swap 0 1) = r • b
    funext i; simp [_root_.mul_comm]))
  actRight_mul := hom_ext₃' fun x a b => by
    change (show Fin 2 → ℚ from x) * ((show Fin 2 → ℚ from a) * b) ∘ Equiv.swap 0 1 =
      (show Fin 2 → ℚ from x) * ((show Fin 2 → ℚ from a) ∘ Equiv.swap 0 1) *
        ((show Fin 2 → ℚ from b) ∘ Equiv.swap 0 1)
    funext i; simp [_root_.mul_assoc]
  actLeft_actRight := hom_ext₃ fun a x b => _root_.mul_assoc (show Fin 2 → ℚ from a) x
    ((show Fin 2 → ℚ from b) ∘ Equiv.swap 0 1)

end FGModuleCat
