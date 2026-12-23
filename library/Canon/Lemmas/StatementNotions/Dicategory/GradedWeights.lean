/-
Ends and weights of 1-morphisms between elements with a degree.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionSquares
import Canon.Lemmas.StatementNotions.Dicategory.Graded
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Tensor

/-!
# Ends and weights of 1-morphisms between elements with a degree

In the homotopy 2-category of elements with a degree and weights, the source and the target of a
1-morphism show the brackets, the order and the units of a tensor product. When identities have
weights of their own, the weight of a 1-morphism counts the identities that it is composed of.

## Main definitions

* `StatementNotions.Graded.ends`, `StatementNotions.Graded.weight`: the ends and the weight of a
  1-morphism.
* `StatementNotions.Graded.corners`, `StatementNotions.Graded.weights`: the ends and the weights of the
  two sides of a 2-morphism.

## Main results

* `StatementNotions.Graded.weight_companionHom`: the 1-morphism that an isomorphism of 0-cells gives
  has the weight of an identity.
* `StatementNotions.Graded.weight_tensor`: tensor products multiply weights.
-/

noncomputable section

open CategoryTheory FieldTheoryResults
open scoped CategoryTheory.Prod

namespace StatementNotions.Graded

open HomotopyTwoCategory

variable {N Q M : Type} [MulOne N] [CommMonoid Q] [CommMonoid M] {d : N →* Q} {r : Con M}
  {e : Q →* M} {he : ∀ q, r (e q) 1} {X Y X' Y' : HomotopyTwoCategory (withIdentities d r e he)}

/-- The source and the target of a 1-morphism. -/
def ends (_ : X ⟶ Y) : N × N := (X.cell.val, Y.cell.val)

/-- The weight of a 1-morphism. -/
def weight (f : X ⟶ Y) : M := (DegreeCategory.val f.as.1).weight

/-- The source and the target of the two sides of a 2-morphism. -/
def corners {f g : X ⟶ Y} (_ : f ⟶ g) : N × N := ends f

/-- The weights of the two sides of a 2-morphism. -/
def weights {f g : X ⟶ Y} (_ : f ⟶ g) : M × M := (weight f, weight g)

/-- The 1-morphism that an isomorphism of 0-cells gives has the weight of an identity. -/
theorem weight_companionHom (φ : X.cell ⟶ Y.cell) :
    weight (companionHom φ : X ⟶ Y) = e (d X.cell.val) :=
  (congrArg Prod.snd (companionArrow φ).down).symm

/-- Tensor products multiply weights. -/
theorem weight_tensor (f : X ⟶ Y) (g : X' ⟶ Y') :
    weight ((tensor _).map (f ×ₘ g)) = weight f * weight g :=
  congrArg Prod.snd (HomBicategory.tensorOneIso f.as g.as).hom.down

/-- The tensor product with an identity on the right. -/
theorem weight_tensor_id (φ : X.cell ⟶ Y.cell) (Z : HomotopyTwoCategory (withIdentities d r e he)) :
    weight ((tensor _).map ((companionHom φ : X ⟶ Y) ×ₘ 𝟙 Z)) =
      e (d (X.cell.val * Z.cell.val)) := by
  rw [weight_tensor, weight_companionHom, map_mul, map_mul]
  rfl

/-- The tensor product with an identity on the left. -/
theorem weight_id_tensor (φ : X.cell ⟶ Y.cell) (Z : HomotopyTwoCategory (withIdentities d r e he)) :
    weight ((tensor _).map (𝟙 Z ×ₘ (companionHom φ : X ⟶ Y))) =
      e (d (Z.cell.val * X.cell.val)) := by
  rw [weight_tensor, weight_companionHom, map_mul, map_mul]
  rfl

end StatementNotions.Graded
