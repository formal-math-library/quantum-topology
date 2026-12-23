/-
The derivative along an outward vector of a function that has its least value at the point.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Outward vectors and minima on the boundary

A function on a manifold modelled on a half-space that has its least value at a boundary point,
with differential not zero there, decreases strictly in every outward direction.  So the defining
function of a regular superlevel set has negative derivative along outward vectors.

## Main results

* `Manifold.IsOutwardPointing.mfderiv_nonpos`: the derivative is at most zero, for any model.
* `Manifold.IsOutwardPointing.mfderiv_neg`: on a half-space model it is negative.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A function with its least value at a point does not increase in the outward directions. -/
theorem IsOutwardPointing.mfderiv_nonpos {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p)
    (hmin : ∀ x, f p ≤ f x) {v : TangentSpace I p} (hv : IsOutwardPointing I p v) :
    @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p v) ≤ 0 := by
  obtain ⟨-, ε, hε, hin⟩ := hv
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I p p + t • (-@id E v) ∈ range I := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [smul_neg, ← sub_eq_add_neg]
    exact interior_subset (hin t ht.1 ht.2)
  obtain ⟨-, hlim⟩ := tendsto_slope_writtenInExtChartAt hf (-@id E v) hu
  have h0 : 0 ≤ @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p (-@id E v : E)) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 ?_)
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    exact hmin _
  have h1 : @id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p (-@id E v : E)) =
      -@id ℝ (mfderiv I 𝓘(ℝ, ℝ) f p v) := map_neg (mfderiv I 𝓘(ℝ, ℝ) f p) v
  rw [h1] at h0
  linarith

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]

/-- On a manifold modelled on a half-space, a function with its least value at a point and with
differential not zero there decreases strictly in the outward directions. -/
theorem IsOutwardPointing.mfderiv_neg {f : W → ℝ} {p : W}
    (hf : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, ℝ) f p) (hmin : ∀ x, f p ≤ f x)
    (hne : mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p ≠ 0) {v : TangentSpace (𝓡∂ m) p}
    (hv : IsOutwardPointing (𝓡∂ m) p v) :
    @id ℝ (mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p v) < 0 := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := mfderiv (𝓡∂ m) 𝓘(ℝ, ℝ) f p
  refine lt_of_le_of_ne (hv.mfderiv_nonpos hf hmin) fun h0 => hne ?_
  obtain ⟨hb, hneg⟩ := (isOutwardPointing_iff_apply_zero_neg p v).1 hv
  refine ContinuousLinearMap.ext fun (u : EuclideanSpace ℝ (Fin m)) => ?_
  -- both small perturbations of `v` by `u` still point outward
  have key : ∀ w : EuclideanSpace ℝ (Fin m), L w ≤ 0 := by
    intro w
    set c : ℝ := -(@id (EuclideanSpace ℝ (Fin m)) v) 0 / (2 * (|w 0| + 1)) with hc
    have hcpos : 0 < c := div_pos (neg_pos.2 hneg) (by positivity)
    have hout : IsOutwardPointing (𝓡∂ m) p (@id (EuclideanSpace ℝ (Fin m)) v + c • w) := by
      refine (isOutwardPointing_iff_apply_zero_neg p _).2 ⟨hb, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h2 : c * (|w 0| + 1) = -(@id (EuclideanSpace ℝ (Fin m)) v) 0 / 2 := by
        rw [hc]
        field_simp
      have hneg' : (@id (EuclideanSpace ℝ (Fin m)) v) 0 < 0 := hneg
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (w 0)) hcpos.le]
    have h : L (@id (EuclideanSpace ℝ (Fin m)) v + c • w) ≤ 0 := hout.mfderiv_nonpos hf hmin
    rw [map_add, map_smul, show L (@id (EuclideanSpace ℝ (Fin m)) v) = 0 from h0, zero_add,
      smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right h hcpos
  show L u = (0 : ℝ)
  exact le_antisymm (key u) (by simpa using key (-u))

end Manifold
