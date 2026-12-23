/-
Metrics on the half-space obtained from the flat one by a weighted non-negative form.
-/
import Canon.Lemmas.Manifold.HalfSpaceFlatMetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted metrics on the half-space

For `c > 0`, a symmetric bilinear form `B` with `B v v ≥ 0` and a smooth non-negative function `f`,
the inner products `c ⟪v, w⟫ + f(x) B v w` form a Riemannian metric on the half-space.

## Main definitions

* `Manifold.halfSpaceWeightedMetric`: that metric.
* `Manifold.tangentialForm n`: the form `∑ i ≠ 0, vᵢ wᵢ`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Set

namespace Manifold

variable {n : ℕ}

/-- The Euclidean inner product as a bilinear form over the reals. -/
def euclideanForm (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ

/-- The values of the Euclidean form. -/
theorem euclideanForm_apply (v w : EuclideanSpace ℝ (Fin n)) : euclideanForm n v w = ⟪v, w⟫ := rfl

/-- The inner product `c ⟪v, w⟫ + f(x) B v w` on the tangent space at `x`. -/
def halfSpaceWeightedInner [NeZero n] (c : ℝ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanHalfSpace n → ℝ) (x : EuclideanHalfSpace n) :
    TangentSpace (𝓡∂ n) x →L[ℝ] TangentSpace (𝓡∂ n) x →L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
    c • euclideanForm n + f x • B

/-- The metric `c ⟪v, w⟫ + f(x) B v w` of the half-space. -/
def halfSpaceWeightedMetric [NeZero n] {c : ℝ} (hc : 0 < c)
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) (hB' : ∀ v, 0 ≤ B v v) {f : EuclideanHalfSpace n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffRiemannianMetric (𝓡∂ n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanHalfSpace n => TangentSpace (𝓡∂ n) x) where
  inner := halfSpaceWeightedInner c B f
  symm x (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) := by
    change c * ⟪v, w⟫ + f x * B v w = c * ⟪w, v⟫ + f x * B w v
    rw [real_inner_comm, hB]
  pos x (v : EuclideanSpace ℝ (Fin n)) hv := by
    change 0 < c * ⟪v, v⟫ + f x * B v v
    exact add_pos_of_pos_of_nonneg
      (mul_pos hc (real_inner_self_pos (F := EuclideanSpace ℝ (Fin n)) |>.2 hv))
      (mul_nonneg (hf x) (hB' _))
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin n) | c * ⟪v, v⟫ + f x * B v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin n))
      (Real.sqrt (1 / c))).subset fun v (hv : c * ⟪v, v⟫ + f x * B v v < 1) => ?_
    have h : c * ⟪v, v⟫ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (hf x) (hB' v))) hv
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg v),
      ← real_inner_self_eq_norm_sq, lt_div_iff₀ hc, mul_comm]
    exact h
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have haff : ContDiff ℝ ∞ fun r : ℝ => c • euclideanForm n + r • B :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    convert! haff.comp_contMDiffAt (hf' x) using 1
    ext y v w
    have hs (z : EuclideanHalfSpace n) :
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x).symmL ℝ z =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp [chartAt_self_eq]),
        tangentBundleCore_coordChange_model_space]
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hs,
      halfSpaceWeightedInner, Trivialization.linearMapAt_apply, chartAt_self_eq]
    rfl

/-- The values of the weighted metric. -/
theorem halfSpaceWeightedMetric_inner [NeZero n] {c : ℝ} (hc : 0 < c)
    {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) (hB' : ∀ v, 0 ≤ B v v) {f : EuclideanHalfSpace n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f) (x : EuclideanHalfSpace n)
    (v w : EuclideanSpace ℝ (Fin n)) :
    (halfSpaceWeightedMetric hc hB hB' hf hf').inner x v w = c * ⟪v, w⟫ + f x * B v w := rfl

variable (n) in
/-- The form `∑ i ≠ 0, vᵢ wᵢ` of the coordinates along the boundary. -/
def tangentialForm [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  euclideanForm n - (EuclideanSpace.proj (0 : Fin n)).smulRight
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

/-- The values of the tangential form. -/
theorem tangentialForm_apply [NeZero n] (v w : EuclideanSpace ℝ (Fin n)) :
    tangentialForm n v w = ⟪v, w⟫ - v 0 * w 0 := rfl

/-- The tangential form is symmetric and non-negative. -/
theorem tangentialForm_symm_nonneg [NeZero n] :
    (∀ v w, tangentialForm n v w = tangentialForm n w v) ∧ ∀ v, 0 ≤ tangentialForm n v v := by
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · rw [tangentialForm_apply, tangentialForm_apply, real_inner_comm, mul_comm (v 0)]
  · rw [tangentialForm_apply, sub_nonneg, PiLp.inner_apply]
    exact Finset.single_le_sum (f := fun i => ⟪v i, v i⟫) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ 0)

/-- The function `exp x₀ - 1` of the half-space is smooth and non-negative. -/
theorem exp_sub_one_props [NeZero n] :
    (∀ x : EuclideanHalfSpace n, 0 ≤ Real.exp (x.1 0) - 1) ∧
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace n => Real.exp (x.1 0) - 1 := by
  refine ⟨fun x => sub_nonneg.2 (Real.one_le_exp x.2), ?_⟩
  have h : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin n) => Real.exp (u 0) - 1 :=
    (ContDiff.exp (contDiff_piLp_apply (p := 2) (i := (0 : Fin n)))).sub contDiff_const
  exact h.contMDiff.comp ((𝓡∂ n).contMDiff)

end Manifold

end
