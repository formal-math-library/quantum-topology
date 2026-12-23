/-
Acting on the right by an object with a dual is a functor with an adjoint.
-/
import Canon.Lemmas.TensorCat.ActionExact

/-!
# Acting on the right by a dualisable object is an adjoint functor

Let a monoidal category `C` act on the right on a category `M`. If `Y` is a right dual of
`X` in `C`, the functor `- ⊙ᵣ X` on `M` is left adjoint to `- ⊙ᵣ Y`. A right action of `C`
is a left action of the monoidal opposite of `C`, in which `X` is a right dual of `Y`, so
this is `TensorCat.actionLeftAdjunction` for the monoidal opposite.

* `TensorCat.actionRightAdjunction`: the adjunction `- ⊙ᵣ X ⊣ - ⊙ᵣ Y`, whose unit is given by
  the coevaluation and whose counit is given by the evaluation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction C M]

/-- Acting on the right by an object `X` is left adjoint to acting on the right by a right
dual `Y` of `X`: the unit at `m` is `m ≅ m ⊙ᵣ 𝟙_ C ⟶ m ⊙ᵣ (X ⊗ Y) ≅ (m ⊙ᵣ X) ⊙ᵣ Y`, given
by the coevaluation, and the counit is `(m ⊙ᵣ Y) ⊙ᵣ X ≅ m ⊙ᵣ (Y ⊗ X) ⟶ m ⊙ᵣ 𝟙_ C ≅ m`,
given by the evaluation. -/
def actionRightAdjunction (X Y : C) [ExactPairing X Y] :
    MonoidalRightAction.actionRight M X ⊣ MonoidalRightAction.actionRight M Y :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction C M
  letI := exactPairingMop X Y
  actionLeftAdjunction (C := Cᴹᵒᵖ) M (mop Y) (mop X)

end TensorCat
