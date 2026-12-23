import Canon.Other.Proofs.Category.SemisimpleLinearCategory.Tensor
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Semisimple

/-!
# The tensor product of finite semisimple categories is a Deligne product

The completed tensor product has the universal property of Deligne's product: linear functors out
of it are bilinear bifunctors.
-/

universe w v u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Limits Idempotents

attribute [local instance] karoubiLinear Mat_.linear

variable {k : Type w} [Field k] [IsAlgClosed k] (C D : SemisimpleLinearCategory.{w, v, u} k)

/-- The canonical bifunctor is bilinear and right exact in each variable. -/
theorem isRightExactBilinear_boxTimes : IsRightExactBilinear k (boxTimes C D) where
  rightExactLinear_left X := by
    have hadd : ((boxTimes C D).obj X).Additive := ⟨fun {Y Y' f g} => by
      change (LinearTensor.toCompletion k C.carrier D.carrier).map (X := ⟨X, Y⟩) (Y := ⟨X, Y'⟩)
        (LinearTensor.homMk (𝟙 X) (f + g)) = _
      rw [LinearTensor.homMk_add, Functor.map_add]
      rfl⟩
    refine ⟨hadd, ⟨fun {Y Y'} f r => ?_⟩, preservesFiniteColimits_of_isSemisimpleCategory _⟩
    change (LinearTensor.toCompletion k C.carrier D.carrier).map (X := ⟨X, Y⟩) (Y := ⟨X, Y'⟩)
      (LinearTensor.homMk (𝟙 X) (r • f)) = _
    rw [show LinearTensor.homMk (k := k) (X := ⟨X, Y⟩) (Y := ⟨X, Y'⟩) (𝟙 X) (r • f) =
      r • LinearTensor.homMk (𝟙 X) f from TensorProduct.tmul_smul r (𝟙 X) f]
    exact Functor.map_smul _ _ _
  rightExactLinear_right Y := by
    have hadd : ((boxTimes C D).flip.obj Y).Additive := ⟨fun {X X' f g} => by
      change (LinearTensor.toCompletion k C.carrier D.carrier).map (X := ⟨X, Y⟩) (Y := ⟨X', Y⟩)
        (LinearTensor.homMk (f + g) (𝟙 Y)) = _
      rw [LinearTensor.add_homMk, Functor.map_add]
      rfl⟩
    refine ⟨hadd, ⟨fun {X X'} f r => ?_⟩, preservesFiniteColimits_of_isSemisimpleCategory _⟩
    change (LinearTensor.toCompletion k C.carrier D.carrier).map (X := ⟨X, Y⟩) (Y := ⟨X', Y⟩)
      (LinearTensor.homMk (r • f) (𝟙 Y)) = _
    rw [show LinearTensor.homMk (k := k) (X := ⟨X, Y⟩) (Y := ⟨X', Y⟩) (r • f) (𝟙 Y) =
      r • LinearTensor.homMk f (𝟙 Y) from (TensorProduct.smul_tmul' r f (𝟙 Y)).symm]
    exact Functor.map_smul _ _ _

/-- The completed tensor product, with the canonical bifunctor, is a Deligne product. -/
theorem isDeligneProduct_boxTimes : IsDeligneProduct k (boxTimes C D) :=
  isDeligneProduct_of_isSplittingFamily _ (isRightExactBilinear_boxTimes C D)
    (isSplittingFamily_simpleRep k) (isSplittingFamily_simpleRep k)
    (isSplittingFamily_tensor C D)

end Canon.SemisimpleLinearCategory
