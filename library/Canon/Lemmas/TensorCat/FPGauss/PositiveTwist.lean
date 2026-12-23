/-
The Frobenius–Perron Gauss sum of a braided fusion category with a positive ribbon structure.
-/
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.TensorCat.FPGauss.Basic
import Canon.Lemmas.TensorCat.PositiveTwistFPdim

/-!
# The Frobenius–Perron Gauss sum for a positive ribbon structure

* `TensorCat.quantumTraceB_comp_drinfeldMorphism`: the quantum trace of an endomorphism
  followed by the Drinfeld morphism is its closed kink.
* `TensorCat.IsPositiveTwist.fpGaussSum_eq`: for a ribbon structure `θ` over `ℂ` that gives
  every simple object a positive dimension, the Frobenius–Perron Gauss sum is the Gauss sum
  `τ⁻ = ∑ θ_X⁻¹ dim(X)²`: the closed kink of a simple object is its dimension divided by its
  twist, and its dimension is its Frobenius–Perron dimension.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

section Kink

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The quantum trace of an endomorphism followed by the Drinfeld morphism is its closed
kink. -/
theorem quantumTraceB_comp_drinfeldMorphism {X : C} (f : X ⟶ X) :
    quantumTraceB (f ≫ drinfeldMorphism X) = kinkTrace X (Xᘁ : C) f := by
  have h : drinfeldMorphism X = rightDualLoop X (β_ X (Xᘁ : C)).hom := rfl
  unfold quantumTraceB kinkTrace
  rw [h, comp_whiskerRight, Category.assoc, rightDualLoop_whiskerRight_comp_evaluation]

end Kink

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The Frobenius–Perron Gauss sum of a positive ribbon structure.** For a ribbon structure
over `ℂ` that gives every simple object a positive dimension, the Frobenius–Perron Gauss sum is
the Gauss sum `τ⁻`. -/
theorem IsPositiveTwist.fpGaussSum_eq (h : IsPositiveTwist (RingHom.id ℂ) θ) :
    fpGaussSum C = gaussSum ℂ θ (-1) := by
  have := h.1.1
  rw [gaussSum, if_pos h.1]
  unfold gaussSumAux fpGaussSum
  refine finsum_congr fun a => ?_
  have hX := IsLocallyFinite.bijective_algebraMap_end ℂ a.out
  have hd : ribbonScalarDim ℂ θ a.out = ((FPdim a.out : ℝ) : ℂ) :=
    h.map_ribbonScalarDim_eq_FPdim a
  have hk : endScalar ℂ (kinkTrace a.out (a.outᘁ : C) (𝟙 a.out)) =
      endScalar ℂ (quantumTraceB (drinfeldMorphism a.out)) := by
    rw [← quantumTraceB_comp_drinfeldMorphism, Category.id_comp]
  have hmul := ribbonScalarDim_eq_twistScalar_mul ℂ θ hX
  obtain ⟨r, hr, hr'⟩ := h.2 a
  have hne : ribbonScalarDim ℂ θ a.out ≠ 0 := by
    have : ribbonScalarDim ℂ θ a.out = (r : ℂ) := hr'
    rw [this, Ne, Complex.ofReal_eq_zero]
    exact hr.ne'
  have ht : twistScalar ℂ θ a.out ≠ 0 := fun h0 => hne (by rw [hmul, h0, zero_mul])
  rw [hk, ← hd, Units.val_neg, Units.val_one, zpow_neg_one, sq, ← mul_assoc]
  congr 1
  rw [hmul, inv_mul_cancel_left₀ ht]

end Positive

end TensorCat
