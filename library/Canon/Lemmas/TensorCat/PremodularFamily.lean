import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# The scalar trace of a pre-modular category

The theorems on families of simple objects in `Canon.Lemmas.Pivotal` are stated for an abstract
cyclic trace with values in the ground field.  This file provides that trace for a pre-modular
category `C` over a field `k` (`TensorCat.IsPremodular k θ`): the trace of `θ`, an endomorphism
of the unit object, read as a scalar.

* `TensorCat.exists_cyclicTrace_of_isPremodular`: the scalar trace is linear and cyclic, it is
  compatible with the partial traces over every object `X`, for the right dual `Xᘁ` with the
  pairing twisted by `θ`, every endomorphism of the unit object is its trace times the
  identity, and the left dimension of every object is its trace dimension.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The scalar trace of a pre-modular category.**  In a pre-modular category over `k` with
ribbon structure `θ`, the trace of `θ` read as a scalar is a family of linear forms `tr` on the
endomorphism spaces which is cyclic, is compatible with the partial trace over each object `X`
(with respect to the right dual `Xᘁ` and the pairing twisted by `θ`), recovers every
endomorphism of the unit object, and gives the left dimension of each object. -/
theorem exists_cyclicTrace_of_isPremodular (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ) :
    ∃ tr : ∀ A : C, (A ⟶ A) →ₗ[k] k,
      (∀ (A : C) (f : A ⟶ A), tr A f = endScalar k (ribbonTrace θ f)) ∧
      (∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f)) ∧
      (∀ (X V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h =
        tr V (@Pivotal.rightPartialTrace C _ _ X Xᘁ _ (twistedPairing θ X) V V h)) ∧
      (∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C)) ∧
      ∀ X : C, @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) =
        tr X (𝟙 X) • 𝟙 (𝟙_ C) := by
  obtain ⟨hF, hθ⟩ := hC
  have hunitEnd : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero (𝟙_ C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine ⟨fun A =>
    { toFun := fun f => endScalar k (ribbonTrace θ f)
      map_add' := fun f g => by rw [ribbonTrace_add, endScalar_add hunitEnd]
      map_smul' := fun c f => by
        rw [ribbonTrace_smul, endScalar_smul hunitEnd]
        rfl }, fun A f => rfl, fun A B f g => ?_, fun X V h => ?_, fun g => ?_, fun X => ?_⟩
  · change endScalar k (ribbonTrace θ (f ≫ g)) = endScalar k (ribbonTrace θ (g ≫ f))
    rw [ribbonTrace_comm]
  · change endScalar k (ribbonTrace θ h) = endScalar k (ribbonTrace θ _)
    rw [ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
  · change g = endScalar k (ribbonTrace θ g) • 𝟙 (𝟙_ C)
    obtain ⟨c, rfl⟩ := exists_smul_id_eq hunitEnd g
    rw [ribbonTrace_smul]
    have hd : ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := ribbonDim_unit θ hθ.1.app_unit
    rw [hd, endScalar_smul_id k h1]
  · change _ = endScalar k (ribbonTrace θ (𝟙 X)) • 𝟙 (𝟙_ C)
    have h2 : @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ X := by
      rw [← ribbonDim_rightDual hθ X]
      exact leftTrace_twistedPairing_id hθ.1 X
    rw [h2]
    exact (endScalar_smul_id_eq hunitEnd _).symm

end TensorCat
