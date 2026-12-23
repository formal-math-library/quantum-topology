import Canon.Lemmas.SymplecticKhovanov.Potential.CriticalPoints

/-!
# Potentials on the slice are asymptotically homogeneous

## Main results

* `SymplecticKhovanov.IsSlicePotential.tendstoUniformly_rescaled`
* `SymplecticKhovanov.IsSlicePotential.tendstoUniformly_fderiv_rescaled`
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- The homogeneous part of a potential with the exponent `α`. -/
def homogeneousPart (n : ℕ) (α : ℝ) (y : Slice n) : ℝ :=
  ∑ p, ‖entry p y‖ ^ (α / (p.1 + 1))

/-- The exponents and the weights of the contracting action fit together. -/
theorem rpow_mul_weight {s : ℝ} (hs : 0 < s) (i : Fin n) :
    (s ^ (i.val + 1)) ^ (α / (i + 1)) = s ^ α := by
  rw [← Real.rpow_natCast_mul hs.le]
  congr 1
  push_cast
  field_simp

/-- The homogeneous part is homogeneous for the contracting action. -/
theorem homogeneousPart_weightScale {s : ℝ} (hs : 0 < s) (y : Slice n) :
    homogeneousPart n α (weightScale s y) = s ^ α * homogeneousPart n α y := by
  rw [homogeneousPart, homogeneousPart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [entry_weightScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Real.mul_rpow (by positivity) (norm_nonneg _), rpow_mul_weight hs]

namespace IsSlicePotential

/-- Rescaled by the contracting action, the potential converges uniformly to its homogeneous
part. -/
theorem tendstoUniformly_rescaled (h : IsSlicePotential n α φ) :
    TendstoUniformly (fun (s : ℝ) y => slicePotential n φ (weightScale s y) / s ^ α)
      (homogeneousPart n α) atTop := by
  obtain ⟨C, hC⟩ := h.exists_abs_sub_le
  have hα : 0 < α := (Nat.cast_nonneg n).trans_lt h.lt_exponent
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop hα).eventually_gt_atTop (C / ε)]
    with s hs hsε y
  have h2 : 0 < s ^ α := by positivity
  have h3 := hC (weightScale s y)
  rw [← homogeneousPart, homogeneousPart_weightScale hs] at h3
  have h4 : slicePotential n φ (weightScale s y) / s ^ α - homogeneousPart n α y =
      (slicePotential n φ (weightScale s y) - s ^ α * homogeneousPart n α y) / s ^ α := by
    field_simp
  rw [dist_comm, Real.dist_eq, h4, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  exact h3.trans_lt ((div_lt_iff₀' hε).1 hsε)

/-- The convergence of the rescaled potential is one of the differentials too. -/
theorem tendstoUniformly_fderiv_rescaled (h : IsSlicePotential n α φ) :
    TendstoUniformly
      (fun (s : ℝ) => fderiv ℝ fun y => slicePotential n φ (weightScale s y) / s ^ α)
      (fderiv ℝ (homogeneousPart n α)) atTop := by
  choose B hB using fun i => (h.isSummand i).exists_abs_fderiv_sub_le
  let M : ℝ := ∑ p : Fin n × Fin 2 × Fin 2, |B p.1|
  have hM : Tendsto (fun s : ℝ => M * s ^ (n - α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 h.lt_exponent)).const_mul M
  refine (Metric.tendstoUniformly_iff (α := Slice n →L[ℝ] ℝ)).2 fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1, hM.eventually_lt_const hε] with s hs hsε y
  have hs0 : 0 < s := one_pos.trans_le hs
  have h2 : 0 < s ^ α := by positivity
  have hd : ∀ v, fderiv ℝ (fun y => slicePotential n φ (weightScale s y) / s ^ α) y v =
      (∑ p, fderiv ℝ (φ p.1) (entry p (weightScale s y)) (entry p (weightScale s v))) / s ^ α :=
    fun v => by
      have h3 : HasFDerivAt (fun y => slicePotential n φ (weightScale s y)) _ y :=
        (h.contDiff_slicePotential.differentiable (by simp) (weightScale s y)).hasFDerivAt.comp y
          ((LinearMap.toContinuousLinearMap (weightScale (n := n) s)).restrictScalars ℝ).hasFDerivAt
      have h4 := h.fderiv_slicePotential (weightScale s y) (weightScale s v)
      rw [← h4]
      simp only [div_eq_inv_mul]
      rw [fderiv_const_mul h3.differentiableAt, h3.fderiv]
      rfl
  have hξ : ∀ v, fderiv ℝ (homogeneousPart n α) y v =
      ∑ p, fderiv ℝ (fun z : ℂ => ‖z‖ ^ (α / (p.1 + 1))) (entry p y) (entry p v) := fun v =>
    fderiv_sum_entry (φ := fun p z => ‖z‖ ^ (α / (p.1 + 1)))
      (fun p => differentiable_norm_rpow (h.isSummand p.1).one_lt) y v
  rw [dist_comm]
  refine (dist_eq_norm (E := Slice n →L[ℝ] ℝ) _ _).trans_lt
    ((ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans_lt hsε)
  have h3 : ∀ p : Fin n × Fin 2 × Fin 2,
      fderiv ℝ (fun z : ℂ => ‖z‖ ^ (α / (p.1 + 1))) (entry p (weightScale s y))
        (entry p (weightScale s v)) =
      s ^ α * fderiv ℝ (fun z : ℂ => ‖z‖ ^ (α / (p.1 + 1))) (entry p y) (entry p v) := fun p => by
    have := fderiv_norm_rpow_smul (h.isSummand p.1).one_lt (pow_pos hs0 (p.1.val + 1)) (entry p y)
      (entry p v)
    rw [rpow_mul_weight hs0] at this
    simpa [entry_weightScale] using this
  have h4 : ∀ p : Fin n × Fin 2 × Fin 2, ‖entry p (weightScale s v)‖ ≤ s ^ n * ‖v‖ := fun p => by
    rw [entry_weightScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul (pow_le_pow_right₀ hs p.1.isLt) (PiLp.norm_apply_le v.1 p) (norm_nonneg _)
      (by positivity)
  have h5 : fderiv ℝ (fun y => slicePotential n φ (weightScale s y) / s ^ α) y v -
      fderiv ℝ (homogeneousPart n α) y v = (∑ p : Fin n × Fin 2 × Fin 2,
        (fderiv ℝ (φ p.1) (entry p (weightScale s y)) (entry p (weightScale s v)) -
          fderiv ℝ (fun z : ℂ => ‖z‖ ^ (α / (p.1 + 1))) (entry p (weightScale s y))
            (entry p (weightScale s v)))) / s ^ α := by
    rw [hd, hξ, Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ => h3 p, ← Finset.mul_sum]
    field_simp
  have h6 : s ^ (n - α) = s ^ n / s ^ α := by
    rw [Real.rpow_sub hs0, Real.rpow_natCast]
  rw [sub_apply, h5, norm_div, Real.norm_of_nonneg h2.le, h6, div_le_iff₀ h2]
  calc _ ≤ ∑ p : Fin n × Fin 2 × Fin 2, |B p.1| * (s ^ n * ‖v‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (hB p.1 _ _).trans
          (mul_le_mul (le_abs_self _) (h4 p) (norm_nonneg _) (abs_nonneg _)))
    _ = M * (s ^ n * ‖v‖) := (Finset.sum_mul _ _ _).symm
    _ = _ := by field_simp

end IsSlicePotential

end SymplecticKhovanov
