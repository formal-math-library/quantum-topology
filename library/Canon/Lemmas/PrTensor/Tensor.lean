/-
Cocontinuous linear functors, the tensor product of a tensor category in the presentable
setting, and the category of all vector spaces as such a tensor category.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Cocontinuous linear functors and the tensor category of vector spaces

* `PrTensor.IsCocontinuousLinear.comp`, `PrTensor.isCocontinuousLinear_id`: cocontinuous
  linear functors compose and contain the identities.
* `PrTensor.IsCocontinuousLinear.isRightExactLinear`: they are right exact linear.
* `PrTensor.IsPrTensor.isCocontinuousBilinear_curriedTensor`: the tensor product of a tensor
  category in the presentable setting is cocontinuous bilinear.
* `PrTensor.isPrTensor_moduleCat`: all vector spaces over a field form a tensor category in
  the presentable setting.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [Field k]


section

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A cocontinuous linear functor is right exact linear. -/
theorem IsCocontinuousLinear.isRightExactLinear {F : M ⥤ N} (h : IsCocontinuousLinear k F) :
    TensorCat.IsRightExactLinear k F := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨h₁, h₂, PreservesColimitsOfSize.preservesFiniteColimits F⟩

/-- A cocontinuous bilinear functor is right exact bilinear. -/
theorem IsCocontinuousBilinear.isRightExactBilinear {T : M ⥤ N ⥤ P}
    (h : IsCocontinuousBilinear k T) : TensorCat.IsRightExactBilinear k T :=
  ⟨fun X => (h.1 X).isRightExactLinear, fun Y => (h.2 Y).isRightExactLinear⟩

/-- The composite of two cocontinuous linear functors is cocontinuous linear. -/
theorem IsCocontinuousLinear.comp {F : M ⥤ N} {G : N ⥤ P} (hF : IsCocontinuousLinear k F)
    (hG : IsCocontinuousLinear k G) : IsCocontinuousLinear k (F ⋙ G) := by
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The identity functor is cocontinuous linear. -/
theorem isCocontinuousLinear_id : IsCocontinuousLinear k (𝟭 M) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end

/-- The tensor product of a tensor category in the presentable setting is cocontinuous and
linear in each variable. -/
theorem IsPrTensor.isCocontinuousBilinear_curriedTensor {A : Type (u + 1)} [Category.{u} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] (h : IsPrTensor k A) :
    IsCocontinuousBilinear k (curriedTensor A) := by
  have h₁ := h.monoidalPreadditiveB
  have h₂ := h.monoidalLinear
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · exact (⟨inferInstance, inferInstance, h.preservesColimits_tensorLeft X⟩ :
      IsCocontinuousLinear k (tensorLeft X))
  · exact (⟨inferInstance, inferInstance, h.preservesColimits_tensorRight Y⟩ :
      IsCocontinuousLinear k (tensorRight Y))



/-- Tensoring on the left with a vector space preserves small colimits. -/
theorem preservesColimits_tensorLeft_moduleCat (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} (tensorLeft V) :=
  (ihom.adjunction V).leftAdjoint_preservesColimits

/-- Tensoring on the right with a vector space preserves small colimits. -/
theorem preservesColimits_tensorRight_moduleCat (V : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{u, u} (tensorRight V) :=
  have := preservesColimits_tensorLeft_moduleCat k V
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

/-- The category of all vector spaces over a field, with the tensor product over the field,
is a tensor category in the presentable setting. -/
theorem isPrTensor_moduleCat : IsPrTensor k (ModuleCat.{u} k) where
  locallyPresentable := PrTensorLemmas.isLocallyPresentable_moduleCat k
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := preservesColimits_tensorLeft_moduleCat k
  preservesColimits_tensorRight := preservesColimits_tensorRight_moduleCat k

end PrTensor
