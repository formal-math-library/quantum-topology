import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor

/-!
# Tensor categories and their multiplication functors

The tensor product of a tensor category is a morphism `A ⊠ A ⟶ A` of `Pr`: a cocontinuous linear
functor out of the Deligne–Kelly product of the category with itself.  Its values on the external
products are the tensor products of objects.

## Main results

* `PrTensor.isPrTensor_iff_exists_multiplicationFunctor`: the tensor categories are the monoidal
  categories with such a functor.
-/

open CategoryTheory Limits MonoidalCategory

universe u

namespace PrTensor

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- **A tensor category is a category of `Pr` with a morphism** `A ⊠ A ⟶ A`: a monoidal category is
a tensor category in the sense of `PrTensor.IsPrTensor` exactly when it is locally presentable and
its tensor product is the external product followed by a cocontinuous linear functor `T` out of the
Deligne–Kelly product. -/
theorem isPrTensor_iff_exists_multiplicationFunctor {ext : A ⥤ A ⥤ P}
    (hP : IsDeligneKellyProduct k ext) :
    IsPrTensor k A ↔ IsLocallyPresentable.{u} A ∧ ∃ T : P ⥤ A, IsCocontinuousLinear k T ∧
      Nonempty (ext ⋙ (Functor.whiskeringRight A P A).obj T ≅ curriedTensor A) := by
  constructor
  · intro hA
    have hA' := hA.locallyPresentable
    have := hP.isEquivalence A
    let F := postcompBilinear k A ext hP.isCocontinuousBilinear
    let B : (cocontinuousBilinear k A A A).FullSubcategory :=
      ⟨curriedTensor A, hA.isCocontinuousBilinear_curriedTensor⟩
    exact ⟨hA', (F.objPreimage B).obj, (F.objPreimage B).property,
      ⟨(ObjectProperty.ι _).mapIso (F.objObjPreimageIso B)⟩⟩
  · rintro ⟨hA, T, hT, ⟨e⟩⟩
    obtain ⟨hl, hr⟩ := IsCocontinuousBilinear.of_iso e
      ((postcompBilinear k A ext hP.isCocontinuousBilinear).obj ⟨T, hT⟩).property
    have (X : A) : (tensorLeft X).Additive := (hl X).1
    have (X : A) : (tensorRight X).Additive := (hr X).1
    have hadd : MonoidalPreadditive A :=
      { whiskerLeft_zero := (tensorLeft _).map_zero _ _
        zero_whiskerRight := (tensorRight _).map_zero _ _
        whiskerLeft_add := fun f g => (tensorLeft _).map_add
        add_whiskerRight := fun f g => (tensorRight _).map_add }
    exact ⟨hA, hadd,
      { whiskerLeft_smul := fun X _ _ r f => (hl X).2.1.map_smul f r
        smul_whiskerRight := fun r _ _ f X => (hr X).2.1.map_smul f r },
      fun X => (hl X).2.2, fun X => (hr X).2.2⟩

end PrTensor
