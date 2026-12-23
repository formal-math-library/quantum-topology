import Canon.Lemmas.StringNet.BulkFusion.CenterExcitation
import Canon.Published3.StringNet.CenterExcitation

/-!
# Objects of the Drinfeld centre as bulk excitations

The excitations of the objects of the centre in `StringNet.BulkFusion` are those of `Published3`,
and the functor there sends a morphism `f` of the centre to the maps `e ↦ e ≫ b ◁ f` of the states.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

namespace Published3.Links.CenterExcitation

attribute [local instance] twoSidedLeftAction

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- **The excitation of an object of the centre.** -/
theorem centerExcitation_eq (Z : DrinfeldCenter C) :
    StringNet.BulkFusion.centerExcitation Z k = centerExcitation k Z :=
  rfl

/-- **The functor from the centre to the excitations.** -/
theorem centerExcitationFunctor_eq {Z Z' : DrinfeldCenter C} (f : Z ⟶ Z') {a b : C}
    (e : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z) :
    (StringNet.BulkFusion.centerExcitationFunctor C k).obj Z = centerExcitation k Z ∧
      ((StringNet.BulkFusion.centerExcitationFunctor C k).map f).app a b e =
        (e ≫ b ◁ (DrinfeldCenter.forget C).map f : a ⟶ b ⊗ (DrinfeldCenter.forget C).obj Z') :=
  ⟨rfl, rfl⟩

end Published3.Links.CenterExcitation
