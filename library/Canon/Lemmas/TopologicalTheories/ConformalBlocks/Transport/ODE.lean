/-
Linear differential equations on an interval: solutions on the whole interval.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear differential equations on an interval

For a coefficient `M` continuous on an open interval the equation `F' = M F + f` has one
solution on the whole interval with given value at one of its points.

## Main results

* `FarTopology.ConformalBlocks.exists_linearODE`: existence on the whole interval.
* `FarTopology.ConformalBlocks.eqOn_linearODE`: uniqueness.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace FarTopology.ConformalBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : ℝ → E →L[ℝ] E} {f : ℝ → E} {J : Set ℝ}

/-- **Uniqueness** for the linear equation on an interval. -/
theorem eqOn_linearODE (hJ : IsOpen J) (hJc : J.OrdConnected) (hM : ContinuousOn M J) {F G : ℝ → E}
    (hF : ∀ t ∈ J, HasDerivAt F (M t (F t) + f t) t)
    (hG : ∀ t ∈ J, HasDerivAt G (M t (G t) + f t) t) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h : F t₀ = G t₀) :
    EqOn F G J := by
  intro t ht
  obtain ⟨a, b, htab, hab⟩ : ∃ a b, (t₀ ∈ Ioo a b ∧ t ∈ Ioo a b) ∧ Icc a b ⊆ J := by
    have hmin : min t₀ t ∈ J := by
      rcases min_choice t₀ t with h | h <;> rw [h] <;> assumption
    have hmax : max t₀ t ∈ J := by
      rcases max_choice t₀ t with h | h <;> rw [h] <;> assumption
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hJ _ hmin
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hJ _ hmax
    have h₁ : min t₀ t - ε / 2 ∈ J := hε' (by
      rw [Metric.mem_ball, Real.dist_eq, show min t₀ t - ε / 2 - min t₀ t = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have h₂ : max t₀ t + δ / 2 ∈ J := hδ' (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    refine ⟨_, _, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hJc.out h₁ h₂⟩ <;>
      linarith [min_le_left t₀ t, min_le_right t₀ t, le_max_left t₀ t, le_max_right t₀ t]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono hab)
  refine ODE_solution_unique_of_mem_Ioo (v := fun τ x => M τ x + f τ) (s := fun _ => univ)
    (K := C.toNNReal) (fun τ hτ => ?_) htab.1 (fun τ hτ => ⟨hF τ (hab (Ioo_subset_Icc_self hτ)),
      mem_univ _⟩) (fun τ hτ => ⟨hG τ (hab (Ioo_subset_Icc_self hτ)), mem_univ _⟩) h htab.2
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [dist_add_right, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (M τ).le_of_opNorm_le ((hC τ (Ioo_subset_Icc_self hτ)).trans (Real.le_coe_toNNReal C)) _

/-- The iterates of Picard for the equation `F' = M F + f`. -/
def picardTerm (M : ℝ → E →L[ℝ] E) (f : ℝ → E) (t₀ : ℝ) (x : E) : ℕ → ℝ → E
  | 0 => fun t => x + ∫ τ in t₀..t, f τ
  | k + 1 => fun t => ∫ τ in t₀..t, M τ (picardTerm M f t₀ x k τ)

variable [CompleteSpace E]

/-- The derivative of the primitive of a function continuous on an open interval. -/
theorem hasDerivAt_primitive (hJ : IsOpen J) (hJc : J.OrdConnected) {g : ℝ → E}
    (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun u => ∫ τ in t₀..u, g τ) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hJ t ht) (hg.continuousAt (hJ.mem_nhds ht))

/-- The iterates are continuous on the interval. -/
theorem continuousOn_picardTerm (hJ : IsOpen J) (hJc : J.OrdConnected) (hM : ContinuousOn M J)
    (hf : ContinuousOn f J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (x : E) :
    ∀ k, ContinuousOn (picardTerm M f t₀ x k) J
  | 0 => continuousOn_const.add fun _ ht =>
      (hasDerivAt_primitive hJ hJc hf ht₀ ht).continuousAt.continuousWithinAt
  | k + 1 => fun _ ht => (hasDerivAt_primitive hJ hJc
      (hM.clm_apply (continuousOn_picardTerm hJ hJc hM hf ht₀ x k)) ht₀ ht
      ).continuousAt.continuousWithinAt

omit [CompleteSpace E] in
/-- The `k`-th iterate is bounded by the `k`-th term of an exponential series. -/
theorem norm_picardTerm_le {t₀ a b C B : ℝ} (x : E) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht₀ : t₀ ∈ Icc a b) (hM : ∀ τ ∈ Icc a b, ‖M τ‖ ≤ C)
    (h₀ : ∀ τ ∈ Icc a b, ‖picardTerm M f t₀ x 0 τ‖ ≤ B) :
    ∀ k, ∀ t ∈ Icc a b, ‖picardTerm M f t₀ x k t‖ ≤ B * ((C * |t - t₀|) ^ k / k.factorial)
  | 0, t, ht => by simpa using h₀ t ht
  | k + 1, t, ht => by
    have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
    have hbd : ∀ τ ∈ uIcc t₀ t, ‖M τ (picardTerm M f t₀ x k τ)‖ ≤
        C * (B * ((C * |τ - t₀|) ^ k / k.factorial)) := fun τ hτ =>
      (M τ).le_of_opNorm_le_of_le (hM τ (hsub hτ))
        (norm_picardTerm_le x hC hB ht₀ hM h₀ k τ (hsub hτ))
    have hk : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcoef : C * (B * ((C * |t - t₀|) ^ k / k.factorial)) * |t - t₀| / (k + 1) =
        B * ((C * |t - t₀|) ^ (k + 1) / (k + 1).factorial) := by
      rw [hk, pow_succ]; field_simp
    rw [← hcoef]
    rcases le_total t₀ t with h | h
    · refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun τ => C * (B * ((C * (τ - t₀)) ^ k / k.factorial))) h ?_ ?_).trans ?_
      · refine .of_forall fun τ hτ => ?_
        have := hbd τ (by rw [uIcc_of_le h]; exact Ioc_subset_Icc_self hτ)
        rwa [abs_of_nonneg (by linarith [hτ.1.le])] at this
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · rw [intervalIntegral.integral_comp_sub_right
          (fun u => C * (B * ((C * u) ^ k / k.factorial))), sub_self, abs_of_nonneg (sub_nonneg.2 h)]
        simp only [mul_pow, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
        exact le_of_eq (by field_simp)
    · simp only [picardTerm]
      rw [intervalIntegral.integral_symm, norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun τ => C * (B * ((C * (t₀ - τ)) ^ k / k.factorial))) h ?_ ?_).trans ?_
      · refine .of_forall fun τ hτ => ?_
        have := hbd τ (by rw [uIcc_of_ge h]; exact Ioc_subset_Icc_self hτ)
        rwa [abs_of_nonpos (by linarith [hτ.2]), neg_sub] at this
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · rw [intervalIntegral.integral_comp_sub_left
          (fun u => C * (B * ((C * u) ^ k / k.factorial))), sub_self, abs_of_nonpos (sub_nonpos.2 h),
          neg_sub]
        simp only [mul_pow, intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
        exact le_of_eq (by field_simp)

/-- **Existence** for the linear equation on a whole interval. -/
theorem exists_linearODE (hJ : IsOpen J) (hJc : J.OrdConnected) (hM : ContinuousOn M J)
    (hf : ContinuousOn f J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (x : E) :
    ∃ F : ℝ → E, F t₀ = x ∧ ∀ t ∈ J, HasDerivAt F (M t (F t) + f t) t := by
  set T := picardTerm M f t₀ x with hT
  have hcont : ∀ k, ContinuousOn (T k) J := continuousOn_picardTerm hJ hJc hM hf ht₀ x
  have h0 : ∀ k, T (k + 1) t₀ = 0 := fun k => intervalIntegral.integral_same
  refine ⟨fun t => ∑' k, T k t, ?_, fun t ht => ?_⟩
  · show ∑' k, T k t₀ = x
    rw [tsum_eq_single 0 fun k hk => ?_]
    · exact (congrArg (x + ·) intervalIntegral.integral_same).trans (add_zero x)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact h0 k
  obtain ⟨a, b, hIcc, htab, ht0ab⟩ : ∃ a b, Icc a b ⊆ J ∧ t ∈ Ioo a b ∧ t₀ ∈ Ioo a b := by
    obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds ht)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds ht₀)
    rw [Real.closedBall_eq_Icc] at hε' hδ'
    refine ⟨min (t - ε) (t₀ - δ), max (t + ε) (t₀ + δ), hJc.out ?_ ?_, ?_, ?_⟩
    · rcases min_choice (t - ε) (t₀ - δ) with h | h <;> rw [h]
      exacts [hε' (left_mem_Icc.2 (by linarith)), hδ' (left_mem_Icc.2 (by linarith))]
    · rcases max_choice (t + ε) (t₀ + δ) with h | h <;> rw [h]
      exacts [hε' (right_mem_Icc.2 (by linarith)), hδ' (right_mem_Icc.2 (by linarith))]
    all_goals constructor <;>
      linarith [min_le_left (t - ε) (t₀ - δ), min_le_right (t - ε) (t₀ - δ),
        le_max_left (t + ε) (t₀ + δ), le_max_right (t + ε) (t₀ + δ)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.mono hIcc)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hIcc)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hcont 0).mono hIcc)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t (Ioo_subset_Icc_self htab))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t (Ioo_subset_Icc_self htab))
  have hbd : ∀ k, ∀ u ∈ Icc a b, ‖T k u‖ ≤ B * ((C * (b - a)) ^ k / k.factorial) := fun k u hu =>
    (norm_picardTerm_le x hC0 hB0 (Ioo_subset_Icc_self ht0ab) hC hB k u hu).trans <|
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hu.1, ht0ab.2],
          by linarith [hu.2, ht0ab.1]⟩) hC0) _) (Nat.cast_nonneg _)) hB0
  have hser : Summable fun k : ℕ => B * ((C * (b - a)) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left B
  let u : ℕ → ℝ := fun
    | 0 => D
    | k + 1 => C * (B * ((C * (b - a)) ^ k / k.factorial))
  let T' : ℕ → ℝ → E := fun
    | 0 => f
    | k + 1 => fun s => M s (T k s)
  have hu : Summable u := (summable_nat_add_iff 1).1 (hser.mul_left C)
  have hder : ∀ k, ∀ y ∈ Ioo a b, HasDerivAt (T k) (T' k y) y := fun k y hy => by
    have hyJ := hIcc (Ioo_subset_Icc_self hy)
    cases k with
    | zero => exact (hasDerivAt_primitive hJ hJc hf ht₀ hyJ).const_add x
    | succ k => exact hasDerivAt_primitive hJ hJc (hM.clm_apply (hcont k)) ht₀ hyJ
  have hbd' : ∀ k, ∀ y ∈ Ioo a b, ‖T' k y‖ ≤ u k := fun k y hy => by
    cases k with
    | zero => exact hD y (Ioo_subset_Icc_self hy)
    | succ k =>
      exact (M y).le_of_opNorm_le_of_le (hC y (Ioo_subset_Icc_self hy))
        (hbd k y (Ioo_subset_Icc_self hy))
  have hsum : Summable fun k => T k t :=
    Summable.of_norm_bounded hser fun k => hbd k t (Ioo_subset_Icc_self htab)
  refine (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hder hbd' htab hsum
    htab).congr_deriv ?_
  have hsum' : Summable fun k => T' k t := Summable.of_norm_bounded hu fun k => hbd' k t htab
  rw [hsum'.tsum_eq_zero_add, (M t).map_tsum hsum, add_comm]

end FarTopology.ConformalBlocks

end
