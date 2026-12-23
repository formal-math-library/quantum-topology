/-
Points of the scale of a solvable operator with weak images of all orders.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Completion

/-!
# Weak images on the scale

Let `x₀, x₁, …` be points of the completion of the smooth sections, each the image of the one before
it under the operator in the weak sense.  Then they lie in every order of the scale.

## Main results

* `SpectralFlow.SolvableOperator.inner_inclusion`: the inclusion is symmetric.
* `SpectralFlow.SolvableOperator.mem_range_inclusion_pow_of_inner`: weak images give orders.
-/

open Module UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- The inclusion is symmetric. -/
theorem inner_inclusion (x : Completion S) (v : S) :
    ⟪hT.inclusion x, (v : Completion S)⟫ = ⟪x, (hT.shiftEquiv.symm v : Completion S)⟫ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (hT.inclusion.continuous.inner (𝕜 := ℝ) continuous_const)
      (continuous_id.inner (𝕜 := ℝ) continuous_const)
  | ih u => rw [inclusion_coe, Completion.inner_coe, Completion.inner_coe, inner_shiftEquiv_symm]

/-- **Points with weak images of all orders lie in every order.** -/
theorem mem_range_inclusion_pow_of_inner {x : ℕ → Completion S}
    (hx : ∀ l v, ⟪x l, (T v : Completion S)⟫ = ⟪x (l + 1), (v : Completion S)⟫) (n l : ℕ) :
    x l ∈ (hT.inclusion ^ n).range := by
  induction n generalizing l with
  | zero => exact ⟨x l, rfl⟩
  | succ n ih =>
    have h1 : hT.inclusion (x (l + 1) - hT.shiftConst • x l) = x l := by
      refine Completion.denseRange_coe.eq_of_inner_left ℝ fun v => ?_
      obtain ⟨v, rfl⟩ := hT.shiftEquiv.surjective v
      rw [inner_inclusion, LinearEquiv.symm_apply_apply, shiftEquiv_apply, Completion.coe_sub,
        Completion.coe_smul, inner_sub_left, inner_sub_right, hx, real_inner_smul_left,
        real_inner_smul_right]
    obtain ⟨y, hy⟩ := sub_mem (ih (l + 1)) (Submodule.smul_mem _ hT.shiftConst (ih l))
    refine ⟨y, ?_⟩
    rw [pow_succ']
    exact (congrArg hT.inclusion hy).trans h1

end SpectralFlow.SolvableOperator
