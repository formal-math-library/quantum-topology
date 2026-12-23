/-
Laws of the unit functor of a linear monoidal category.
-/
import Canon.Lemmas.Links3.TensorCat.PresentableCentre
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Published3.TensorCat.UnitFunctor

/-!
# Laws of the unit functor

The unit functor of a linear monoidal category is linear and preserves small colimits, and it is
braided when the category is braided.

* `Published3.TensorCat.isCocontinuousLinear_unitFunctor`
* `Published3.TensorCat.ε_unitFunctor`
* `Published3.TensorCat.unitFunctor.braided`
-/

universe u

namespace Published3.TensorCat

open CategoryTheory Limits MonoidalCategory Opposite PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open _root_.TensorCat (DrinfeldCenter)

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [HasCoproducts.{u} A]

/-- The morphisms from `V ⊗ 𝟙` to `X` are the linear maps from `V` to the morphisms `𝟙 ⟶ X`. -/
noncomputable def unitFunctorAdjunction :
    unitFunctor k A ⊣ (linearCoyoneda k A).obj (op (𝟙_ A)) :=
  Adjunction.ofIsRightAdjoint _

/-- The unit functor is linear and preserves small colimits. -/
theorem isCocontinuousLinear_unitFunctor : IsCocontinuousLinear k (unitFunctor k A) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    ((PrTensorLemmas.unitAdjunction k A).leftAdjointUniq (unitFunctorAdjunction k A))
    ⟨inferInstance, inferInstance, inferInstance⟩

instance : PreservesColimitsOfSize.{u, u} (unitFunctor k A) :=
  (isCocontinuousLinear_unitFunctor k A).2.2

/-- The unit functor of a braided category is braided. -/
noncomputable instance unitFunctor.braided [BraidedCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{u, u} (tensorRight X)] :
    (unitFunctor k A).Braided :=
  PrTensorLemmas.braidedOfMonoidal (unitFunctor k A)

/-- The unit constraint `𝟙 ⟶ k ⊗ 𝟙` is the morphism attached to the vector `1`. -/
theorem ε_unitFunctor [MonoidalPreadditive A] [MonoidalLinear k A]
    [∀ X : A, PreservesColimitsOfSize.{u, u} (tensorRight X)] : ε (unitFunctor k A) =
      ((unitFunctorAdjunction k A).unit.app (ModuleCat.of k k)).hom (1 : k) := by
  have h1 : ε (PrTensorLemmas.unitFunctor k A) =
      PrTensorLemmas.unitVec k A (ModuleCat.of k k) (1 : k) := by
    refine (cancel_mono (η (PrTensorLemmas.unitFunctor k A))).1 ?_
    rw [Functor.Monoidal.ε_η]
    exact (PrTensorLemmas.unitVec_one_comp_η k A).symm
  have h2 := (PrTensorLemmas.unitAdjunction k A).unit_leftAdjointUniq_hom_app
    (unitFunctorAdjunction k A) (ModuleCat.of k k)
  have h3 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k (𝟙_ A ⟶ _) => f.hom (1 : k)) h2
  exact Eq.trans (congrArg (· ≫ _) h1) h3

/-- The functor `(V, W) ↦ (V ⊗ W) ⊗ 𝟙` to a braided category carries the pairs of the flip of `V`
and `V'` and the inverse flip of `W` and `W'` to the braiding. -/
theorem isProdBraided_tensor_comp_unitFunctor [BraidedCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{u, u} (tensorRight X)] :
    @_root_.TensorCat.IsProdBraided (ModuleCat.{u} k) _ _ _ (ModuleCat.{u} k) _ _
      (reverseBraiding (ModuleCat.{u} k)) A _ _ _ (tensor (ModuleCat.{u} k) ⋙ unitFunctor k A)
      inferInstance := by
  rw [SymmetricCategory.reverseBraiding_eq]
  exact _root_.TensorCat.comp_braided_braiding (tensor (ModuleCat.{u} k)) (unitFunctor k A)
    (_root_.TensorCat.tensor_braiding_iff.2 fun V W => SymmetricCategory.symmetry V W)

variable {k} in
/-- The functor `(V, W) ↦ (V ⊗ W) ⊗ 𝟙` to the centre of a tensor category `C` is, as a functor to
`C`, linear and preserves small colimits in each variable. -/
theorem isCocontinuousBilinear_tensor_comp_unitFunctor (C : TensCat k) :
    IsCocontinuousBilinear k (Functor.curry.obj ((tensor (ModuleCat.{u} k) ⋙
      unitFunctor k (DrinfeldCenter C.carrier)) ⋙ DrinfeldCenter.forget C.carrier)) := by
  have hF : IsCocontinuousLinear k
      (unitFunctor k (DrinfeldCenter C.carrier) ⋙ DrinfeldCenter.forget C.carrier) :=
    (isCocontinuousLinear_unitFunctor k _).comp k ⟨inferInstance, inferInstance, inferInstance⟩
  have hT := (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  refine ⟨fun V => ?_, fun W => ?_⟩
  · exact PrTensorLemmas.isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp) ((hT.1 V).comp k hF)
  · exact PrTensorLemmas.isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp) ((hT.2 W).comp k hF)

end Published3.TensorCat
