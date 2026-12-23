import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor

/-!
# The weights of tensor products

The weights of a tensor product of representations are sums of weights of the factors.

## Main results

* `MainEquivalence.exists_add_eq_of_weightSpace_obj_tensor`: the statement for monoidal functors.
-/

universe u

open CategoryTheory FDComod MonoidalCategory

noncomputable section

namespace MainEquivalence

/-- **The weights of a tensor product** are sums, for a monoidal functor to representations. -/
theorem exists_add_eq_of_weightSpace_obj_tensor {k L Y : Type u} [Field k] [CommRing L]
    [HopfAlgebra k L] [AddCommGroup Y] {φ : L →ₐc[k] AddMonoidAlgebra k Y} {𝒱 : Type*}
    [Category* 𝒱] [MonoidalCategory 𝒱] (F : 𝒱 ⥤ FDComod.{u, u} k L) [F.Monoidal] {U V : 𝒱} {ν : Y}
    (h : weightSpace φ (F.obj (U ⊗ V)) ν ≠ ⊥) : ∃ χ χ', weightSpace φ (F.obj U) χ ≠ ⊥ ∧
      weightSpace φ (F.obj V) χ' ≠ ⊥ ∧ χ + χ' = ν := by
  refine SatakeCategory.exists_add_eq_of_weightSpace_tensorObj _ fun h₀ ↦ h ?_
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  have h₁ := SatakeCategory.map_mem_weightSpace φ (Functor.Monoidal.μIso F U V).inv hv
  exact (linearEquivOfIso (Functor.Monoidal.μIso F U V)).symm.map_eq_zero_iff.1
    ((Submodule.eq_bot_iff _).1 h₀ _ h₁)

end MainEquivalence

end
