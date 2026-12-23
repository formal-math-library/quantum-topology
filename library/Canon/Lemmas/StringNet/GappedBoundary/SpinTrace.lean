/-
The inner product of the spins at a bulk vertex as a closed diagram.
-/
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.StringNet.GappedBoundary.Model.Space

/-!
# The inner product of the spins at a bulk vertex as a closed diagram

* `StringNet.bulkSpinInner_true_smul_id`, `StringNet.bulkSpinInner_false_smul_id`: the inner product
  of two spins is the closed diagram of one and the adjoint of the other, divided by the root of the
  product of the dimensions of the labels.
-/

universe v u

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open PivotalCategoryB (scalarDim dim leftTrace)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a b c : C} [Simple a] [Simple b]
  [Simple c]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The left trace of an endomorphism of a simple object of positive dimension. -/
theorem leftTrace_eq_norm_smul (ha : ∃ r : ℝ, 0 < r ∧ dim a = (r : ℂ) • 𝟙 (𝟙_ C)) (f : a ⟶ a) :
    leftTrace f = (‖scalarDim ℂ a‖ * endScalar ℂ f : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have := hC.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
  obtain ⟨r, hr, ha⟩ := ha
  have hd : scalarDim ℂ a = r := by rw [scalarDim, ha, endScalar_smul_id ℂ (id_nonzero _)]
  have h := congrArg leftTrace
    (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a) f)
  rw [PivotalCategoryB.leftTrace_smul] at h
  rw [← h, hd, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm, mul_smul, ← ha]
  rfl

/-- **The inner product of two spins at a vertex that splits** is the closed diagram of the adjoint
of one after the other, divided by the root of the product of the dimensions of the labels. -/
theorem bulkSpinInner_true_smul_id (ha : ∃ r : ℝ, 0 < r ∧ dim a = (r : ℂ) • 𝟙 (𝟙_ C))
    (ξ η : a ⟶ b ⊗ c) :
    (bulkSpinInner true a b c).inner ξ η • 𝟙 (𝟙_ C) =
      (√(‖scalarDim ℂ a‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) : ℂ)⁻¹ •
        leftTrace (η ≫ dagger ξ) := by
  rw [leftTrace_eq_norm_smul ha, smul_smul]
  congr 1
  show ((_ / _ : ℝ) : ℂ) * endScalar ℂ (η ≫ dagger ξ) = _
  push_cast
  ring

/-- **The inner product of two spins at a vertex that merges** is the closed diagram of one after
the adjoint of the other, divided by the same root. -/
theorem bulkSpinInner_false_smul_id (ha : ∃ r : ℝ, 0 < r ∧ dim a = (r : ℂ) • 𝟙 (𝟙_ C))
    (ξ η : b ⊗ c ⟶ a) :
    (bulkSpinInner false a b c).inner ξ η • 𝟙 (𝟙_ C) =
      (√(‖scalarDim ℂ a‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) : ℂ)⁻¹ •
        leftTrace (dagger ξ ≫ η) := by
  refine (bulkSpinInner_true_smul_id ha (dagger η) (dagger ξ)).trans ?_
  rw [dagger_dagger]

end StringNet

end
