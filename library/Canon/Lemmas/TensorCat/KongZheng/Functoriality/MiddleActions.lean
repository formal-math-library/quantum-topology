/-
The actions on a semisimple monoidal bimodule are right exact and bilinear.
-/
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.CentralBimoduleAction
import Canon.TensorCat.LinearFunctor

/-!
# The actions on a semisimple monoidal bimodule

* `TensorCat.CentralBimodule.isRightExactBilinear_rightAction`,
  `TensorCat.CentralBimodule.isRightExactBilinear_leftAction`: the two actions on a monoidal
  bimodule with locally finite semisimple carrier over locally finite semisimple categories are
  right exact and bilinear.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

attribute [local instance] leftAction rightAction

variable {k : Type w} [Field k] {A B : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] (P : CentralBimodule.{w, v, u} k A B)

/-- The functor `b ↦ φ (𝟙, b)` to the carrier is linear. -/
theorem linear_right_forget :
    (P.right ⋙ DrinfeldCenter.forget P.carrier).Additive ∧
      (P.right ⋙ DrinfeldCenter.forget P.carrier).Linear k := by
  have := P.additive_right (𝟙_ A)
  have := P.linear_right (𝟙_ A)
  have := DrinfeldCenter.forget_additive (C := P.carrier.carrier)
  have := DrinfeldCenter.forget_linear (C := P.carrier.carrier) k
  exact ⟨inferInstance, inferInstance⟩

/-- The functor `a ↦ φ (a, 𝟙)` to the carrier is linear. -/
theorem linear_left_forget :
    (P.left ⋙ DrinfeldCenter.forget P.carrier).Additive ∧
      (P.left ⋙ DrinfeldCenter.forget P.carrier).Linear k := by
  have := P.additive_left (𝟙_ B)
  have := P.linear_left (𝟙_ B)
  have := DrinfeldCenter.forget_additive (C := P.carrier.carrier)
  have := DrinfeldCenter.forget_linear (C := P.carrier.carrier) k
  exact ⟨inferInstance, inferInstance⟩

/-- The right action is right exact and bilinear. -/
theorem isRightExactBilinear_rightAction [IsLocallyFinite k P.carrier] [IsSemisimple P.carrier]
    [IsLocallyFinite k B] [IsSemisimple B] :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction B P.carrier) := by
  obtain ⟨_, _⟩ := P.linear_right_forget
  refine ⟨fun b => ?_, fun x => ?_⟩
  · let G : P.carrier ⥤ P.carrier :=
      tensorRight ((P.right ⋙ DrinfeldCenter.forget P.carrier).obj b)
    have : G.Additive := inferInstance
    have : G.Linear k := inferInstance
    exact ⟨‹G.Additive›, ‹G.Linear k›,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k G⟩
  · let G : B ⥤ P.carrier :=
      (P.right ⋙ DrinfeldCenter.forget P.carrier) ⋙ tensorLeft x
    have : G.Additive := inferInstance
    have : G.Linear k := inferInstance
    exact ⟨‹G.Additive›, ‹G.Linear k›,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k G⟩

/-- The left action is right exact and bilinear. -/
theorem isRightExactBilinear_leftAction [IsLocallyFinite k P.carrier] [IsSemisimple P.carrier]
    [IsLocallyFinite k A] [IsSemisimple A] :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P.carrier) := by
  obtain ⟨_, _⟩ := P.linear_left_forget
  refine ⟨fun a => ?_, fun x => ?_⟩
  · let G : P.carrier ⥤ P.carrier :=
      tensorLeft ((P.left ⋙ DrinfeldCenter.forget P.carrier).obj a)
    have : G.Additive := inferInstance
    have : G.Linear k := inferInstance
    exact ⟨‹G.Additive›, ‹G.Linear k›,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k G⟩
  · let G : A ⥤ P.carrier :=
      (P.left ⋙ DrinfeldCenter.forget P.carrier) ⋙ tensorRight x
    have : G.Additive := inferInstance
    have : G.Linear k := inferInstance
    exact ⟨‹G.Additive›, ‹G.Linear k›,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k G⟩

end TensorCat.CentralBimodule
