import Canon.Topology.Grassmannian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A fixed plane with a moving line

A subspace together with a nonzero vector orthogonal to it spans a plane of one dimension more,
which depends continuously on the vector.  Normal planes of hypersurfaces in a fixed coordinate
plane have this form.

## Main definitions

* `TangleGeneral.addLinePlane`: the plane, as a point of the Grassmannian.

## Main results

* `TangleGeneral.starProjection_sup_span`: its projection.
* `TangleGeneral.continuous_addLinePlane`: it is continuous in the vector.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℕ} {B : Submodule ℝ V}

/-- The projection onto the sum of a subspace with a line orthogonal to it. -/
theorem starProjection_sup_span {v : V} (hv : v ∈ Bᗮ) (x : V) :
    (B ⊔ ℝ ∙ v).starProjection x =
      B.starProjection x + (⟪v, x⟫ / ‖v‖ ^ 2) • v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.add_mem_sup (B.starProjection_apply_mem x)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))) ?_
  rw [← Submodule.inf_orthogonal, sub_add_eq_sub_sub]
  refine ⟨Submodule.sub_mem _ (B.sub_starProjection_mem_orthogonal x)
    (Submodule.smul_mem _ _ hv), ?_⟩
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
  rw [inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have h : ⟪v, B.starProjection x⟫ = 0 := by
    rw [real_inner_comm]
    exact hv _ (B.starProjection_apply_mem x)
  rw [h]
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  · rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne)), sub_zero, sub_self]

variable (hB : finrank ℝ B + 1 = c)

/-- The plane spanned by a subspace and a nonzero vector orthogonal to it. -/
def addLinePlane (v : {v : V // v ∈ Bᗮ ∧ v ≠ 0}) : RealGrassmannian c V :=
  ⟨(B ⊔ ℝ ∙ (v : V)).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection,
      Submodule.finrank_sup_span_singleton fun h => v.2.2 (inner_self_eq_zero.1 (v.2.1 _ h)), hB]⟩

/-- Its plane. -/
theorem toSubmodule_addLinePlane (v : {v : V // v ∈ Bᗮ ∧ v ≠ 0}) :
    (addLinePlane hB v).toSubmodule = B ⊔ ℝ ∙ (v : V) :=
  Submodule.range_starProjection _

/-- It depends continuously on the vector. -/
theorem continuous_addLinePlane : Continuous (addLinePlane hB) := by
  refine continuous_induced_rng.2 ?_
  have e : Subtype.val ∘ addLinePlane hB = fun v : {v : V // v ∈ Bᗮ ∧ v ≠ 0} =>
      B.starProjection + (‖(v : V)‖ ^ 2)⁻¹ • (innerSL ℝ (v : V)).smulRight (v : V) := by
    refine funext fun v => ContinuousLinearMap.ext fun x => ?_
    show (B ⊔ ℝ ∙ (v : V)).starProjection x = _
    simp [starProjection_sup_span v.2.1, div_eq_inv_mul, smul_smul]
  rw [e]
  exact continuous_const.add (((continuous_subtype_val.norm.pow 2).inv₀ fun v =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 v.2.2)).smul
      (((ContinuousLinearMap.smulRightL ℝ V V).continuous₂).comp
        (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk continuous_subtype_val)))

end TangleGeneral
