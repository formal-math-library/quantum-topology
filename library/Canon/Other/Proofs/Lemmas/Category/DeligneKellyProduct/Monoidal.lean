import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent

/-!
# Monoidal functors out of a Deligne–Kelly product of tensor categories

Cocontinuous linear functors between tensor categories are closed under tensoring, and out of a
Deligne–Kelly product they are given on pairs. So a cocontinuous linear functor out of a product
which is monoidal on pairs is monoidal.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u u₁ u₂

variable {k : Type w} [CommRing k]

/-- Tensoring on the left in a tensor category is cocontinuous and linear. -/
theorem TensorCat.isCocontinuousLinear_tensorLeft (E : TensorCat.{w, v, u} k) (X : E.carrier) :
    IsCocontinuousLinear k (tensorLeft X) :=
  ⟨inferInstance, inferInstance, E.preservesColimits_tensorLeft X⟩

/-- Tensoring on the right in a tensor category is cocontinuous and linear. -/
theorem TensorCat.isCocontinuousLinear_tensorRight (E : TensorCat.{w, v, u} k) (X : E.carrier) :
    IsCocontinuousLinear k (tensorRight X) :=
  ⟨inferInstance, inferInstance, E.preservesColimits_tensorRight X⟩

/-- Out of a Deligne–Kelly product of tensor categories, cocontinuous linear functors are given
on pairs. -/
theorem IsDeligneKellyProduct.extendsAlong
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {P : TensorCat.{w, v, u} k} {box : C × D ⥤ P.carrier}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) (E : TensorCat.{w, v, u} k) :
    ExtendsAlong box (fun _ _ _ ↦ False)
      (fun G : P.carrier ⥤ E.carrier ↦ IsCocontinuousLinear k G) := by
  have := E.isLocallyPresentable
  exact
    { exists_natIso := fun hG hG' θ _ ↦ h.exists_natIso_pairs hG hG' θ
      app_eq := fun hG hG' f g hf hg hfg p ↦ h.app_eq hG hG' f g hf hg hfg p
      comp_tensorLeft := fun e _ hG ↦ hG.comp (E.isCocontinuousLinear_tensorLeft e)
      comp_tensorRight := fun e _ hG ↦ hG.comp (E.isCocontinuousLinear_tensorRight e)
      tensorLeft_comp := fun p _ hG ↦ (P.isCocontinuousLinear_tensorLeft p).comp hG
      tensorRight_comp := fun p _ hG ↦ (P.isCocontinuousLinear_tensorRight p).comp hG }

end Canon
