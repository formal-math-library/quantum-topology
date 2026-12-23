/-
The tensor product of two isotopy classes of tangles.
-/
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# The tensor product of isotopy classes

Tangles of the same height have a tensor product.  Every tangle is isotopic to one of any given
height, so the tensor product is defined for any two isotopy classes.

## Main result

* `TangleB.exists_isTensor_class_unique`
-/

namespace TangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- **The tensor product of two isotopy classes** of tangles: the classes have members with a tensor
product, and all tensor products of members are isotopic. -/
theorem exists_isTensor_class_unique (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂) :
    ∃ T : TangleB (a₁ + a₂) (c₁ + c₂), (∃ S, T₂.IsotopicB S ∧ IsTensor T₁ S T) ∧
      ∀ {S₁ S₂ S}, T₁.IsotopicB S₁ → T₂.IsotopicB S₂ → IsTensor S₁ S₂ S → T.IsotopicB S := by
  have hg : IsIncrDiffeo fun z : ℝ => T₁.height / T₂.height * z := by
    have hk := div_pos T₁.height_pos T₂.height_pos
    refine ⟨by fun_prop, fun t => ?_, fun y => ⟨y / (T₁.height / T₂.height), ?_⟩⟩
    · simpa [deriv_const_mul_field] using hk
    · exact mul_div_cancel₀ y hk.ne'
  have h := isTensor_tensor T₁ (T₂.rescale (fun x => x) _ isIncrDiffeo_id hg rfl (by simp))
    (div_mul_cancel₀ T₁.height T₂.height_pos.ne').symm
  have h2 := IsRescaling.isotopic ⟨_, _, isRescalingVia_rescale T₂ isIncrDiffeo_id hg rfl (by simp)⟩
  exact ⟨_, ⟨_, h2, h⟩, fun h₁ h₂ hS => h.isotopic hS h₁ (h2.symm.trans h₂)⟩

end TangleB
