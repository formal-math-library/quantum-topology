/-
The half-braiding of alpha induction.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.BraidMonoidality
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.PassingLaws

/-!
# The half-braiding of alpha induction

Alpha induction at an object, with the braid that passes it through the endofunctors of augmented
objects and the unitors as monoidality cells, is an object of the Drinfeld centre.

* `FarTopology.Fusion.algHalfBraiding`: the half-braiding.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k) (x : B)

/-- **The half-braiding of alpha induction at an object.** -/
def algHalfBraiding : TwoHalfBraiding (OppEnd.monoidal k (algModule MB μ η))
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) where
  braid := algBraid (μ := μ) (η := η) H hsh k hlin x
  isEquivalence := algBraid_isPseudonaturalEquivalence H hsh k hlin x
  monoidality := algBraidMonoidality (μ := μ) (η := η) H hsh k hlin x
  monoidality_naturality g g' :=
    passing_monoidalityNatural (isPassing_algBraidApp H hsh k hlin x)
      (hasPassingSquares_algBraidSquare H hsh k hlin x)
      (hasPassingMonoidality_algBraidMonoidality H hsh k hlin x) g g'
  cocycle X Y Z :=
    passing_cocycle (isPassing_algBraidApp H hsh k hlin x)
      (hasPassingSquares_algBraidSquare H hsh k hlin x)
      (hasPassingMonoidality_algBraidMonoidality H hsh k hlin x) X Y Z

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its components pass `x` through the endofunctors. -/
theorem isPassing_algHalfBraiding :
    IsPassing H k hlin x (algHalfBraiding (μ := μ) (η := η) H hsh k hlin x).app :=
  isPassing_algBraidApp H hsh k hlin x

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its naturality cells read as inverse comparisons. -/
theorem hasPassingSquares_algHalfBraiding :
    HasPassingSquares (isPassing_algHalfBraiding (μ := μ) (η := η) H hsh k hlin x)
      (algHalfBraiding (μ := μ) (η := η) H hsh k hlin x).squares :=
  hasPassingSquares_algBraidSquare H hsh k hlin x

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its monoidality cells read as unitors. -/
theorem hasPassingMonoidality_algHalfBraiding :
    HasPassingMonoidality (isPassing_algHalfBraiding (μ := μ) (η := η) H hsh k hlin x)
      (algHalfBraiding (μ := μ) (η := η) H hsh k hlin x).monoidality :=
  hasPassingMonoidality_algBraidMonoidality H hsh k hlin x

end FarTopology.Fusion

end
