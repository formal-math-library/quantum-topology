/-
Cut-off functions near the axis of a product.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Cut-off functions near the axis

We multiply functions of the first variable of a product with a cut-off function of the second one.

## Main definition

* `SeibergWitten.VortexPosition.axisCutoff`: these functions.

## Main results

* `SeibergWitten.VortexPosition.exists_norm_iteratedFDeriv_axisCutoff_le`: their derivatives.
* `SeibergWitten.VortexPosition.exists_norm_fderiv_axisCutoff_mul_le`: products with functions that
  vanish on the axis.
-/

open Complex Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- A fixed bump function. -/
def fibreBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A function of the first variable, cut off at the distance `s` from the axis. -/
def axisCutoff (k : ℂ → ℝ) (s : ℝ) (p : ℂ × ℂ) : ℝ := k p.1 * fibreBump (s⁻¹ • p.2)

variable {k : ℂ → ℝ} {s : ℝ} {p : ℂ × ℂ}

theorem contDiff_axisCutoff (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (axisCutoff k s) :=
  (hk.comp contDiff_fst).mul (fibreBump.contDiff.comp (contDiff_snd.const_smul s⁻¹))

/-- Near the axis the function is not cut off. -/
theorem axisCutoff_eq (hs : 0 < s) (hp : ‖p.2‖ ≤ s / 2) : axisCutoff k s p = k p.1 := by
  rw [axisCutoff, fibreBump.one_of_mem_closedBall, mul_one]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
  exact hp.trans_eq (by simp [fibreBump]; ring)

/-- Far from the axis the function vanishes. -/
theorem axisCutoff_eq_zero (hs : 0 < s) (hp : s ≤ ‖p.2‖) : axisCutoff k s p = 0 := by
  rw [axisCutoff, fibreBump.zero_of_le_dist, mul_zero]
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, le_inv_mul_iff₀ hs]
  exact le_trans (by simp [fibreBump]) hp

theorem tsupport_axisCutoff_subset (hs : 0 < s) :
    tsupport (axisCutoff k s) ⊆ tsupport k ×ˢ closedBall 0 s := by
  refine closure_minimal (fun p hp => ⟨subset_tsupport k (left_ne_zero_of_mul hp), ?_⟩)
    ((isClosed_tsupport k).prod isClosed_closedBall)
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hp (axisCutoff_eq_zero hs h.le)

theorem hasCompactSupport_axisCutoff (hs : 0 < s) (hk : HasCompactSupport k) :
    HasCompactSupport (axisCutoff k s) :=
  (hk.isCompact.prod (isCompact_closedBall 0 s)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_axisCutoff_subset hs)

/-- Derivatives of a composition with a linear map. -/
private theorem norm_iteratedFDeriv_comp_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : G →L[ℝ] E)
    {c M : ℝ} (hL : ‖L‖ ≤ c) (i : ℕ) {x : G} (hM : ‖iteratedFDeriv ℝ i f (L x)‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ M * c ^ i := by
  rw [L.iteratedFDeriv_comp_right hf x (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := (norm_nonneg _).trans hM
  gcongr

/-- **The derivatives** of the cut-off function. -/
theorem exists_norm_iteratedFDeriv_axisCutoff_le (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    ∃ M, 0 ≤ M ∧ ∀ {s}, 0 < s → s ≤ 1 → ∀ p : ℂ × ℂ, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (axisCutoff k s) p‖ ≤ M / s ^ i ∧
        (‖p.2‖ < s / 2 → ‖iteratedFDeriv ℝ i (axisCutoff k s) p‖ ≤ M) := by
  have hle (i : ℕ) : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  choose M₁ hM₁ using fun i : ℕ => ((hasCompactSupport_axisCutoff one_pos hc).iteratedFDeriv
    (𝕜 := ℝ) i).exists_bound_of_continuous
      ((contDiff_axisCutoff hk).continuous_iteratedFDeriv (hle i))
  choose M₂ hM₂ using fun i : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hk.continuous_iteratedFDeriv (hle i))
  have h1 (i : ℕ) : 0 ≤ M₁ i := (norm_nonneg _).trans (hM₁ i 0)
  have h2 (i : ℕ) : 0 ≤ M₂ i := (norm_nonneg _).trans (hM₂ i 0)
  refine ⟨∑ i ∈ Finset.range 3, (M₁ i + M₂ i),
    Finset.sum_nonneg fun i _ => add_nonneg (h1 i) (h2 i), fun {s} hs hs1 p i hi => ?_⟩
  have h3 : M₁ i + M₂ i ≤ ∑ i ∈ Finset.range 3, (M₁ i + M₂ i) :=
    Finset.single_le_sum (f := fun i => M₁ i + M₂ i) (fun i _ => add_nonneg (h1 i) (h2 i))
      (Finset.mem_range.2 (by omega))
  constructor
  · let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (s⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℂ)
    have hL : axisCutoff k s = axisCutoff k 1 ∘ L := by
      ext p
      simp [axisCutoff, L]
    have hL' : ‖L‖ ≤ s⁻¹ := L.opNorm_le_bound (by positivity) fun p => by
      have h4 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
      refine norm_prod_le_iff.2
        ⟨(norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg _) h4), ?_⟩
      change ‖s⁻¹ • p.2‖ ≤ _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
      gcongr
      exact norm_snd_le p
    rw [hL]
    refine (norm_iteratedFDeriv_comp_le (contDiff_axisCutoff hk) L hL' i (hM₁ i _)).trans ?_
    rw [inv_pow, ← div_eq_mul_inv]
    gcongr
    linarith [h2 i]
  · intro hp
    have h4 : axisCutoff k s =ᶠ[𝓝 p] k ∘ ContinuousLinearMap.fst ℝ ℂ ℂ := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      exact axisCutoff_eq hs hq.le
    rw [(h4.iteratedFDeriv ℝ i).eq_of_nhds]
    refine (norm_iteratedFDeriv_comp_le hk (.fst ℝ ℂ ℂ) (c := 1)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p) i
      (hM₂ i _)).trans ?_
    rw [one_pow, mul_one]
    linarith [h1 i]

/-- The second derivative of a product. -/
theorem norm_iteratedFDeriv_two_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : E} (hx : x ∈ U) : ‖iteratedFDeriv ℝ 2 (fun y => f y * g y) x‖ ≤
      |f x| * ‖iteratedFDeriv ℝ 2 g x‖ + 2 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ +
        ‖iteratedFDeriv ℝ 2 f x‖ * |g x| := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := 2)
    (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  simpa [Finset.sum_range_succ, norm_iteratedFDeriv_one] using h

/-- **Products** of the cut-off function with functions that vanish on the axis. -/
theorem exists_norm_fderiv_axisCutoff_mul_le (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hk1 : tsupport k ⊆ ball 0 1) : ∃ M, 0 ≤ M ∧ ∀ {s}, 0 < s → s ≤ 1 → ∀ {c : ℂ × ℂ → ℝ} {B : ℝ},
      ContDiffOn ℝ ∞ c (ball 0 2) → (∀ p ∈ ball 0 2, |c p| ≤ B * ‖p.2‖ ∧ ‖fderiv ℝ c p‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 c p‖ ≤ B) → ∀ p,
      ‖fderiv ℝ (fun q => axisCutoff k s q * c q) p‖ ≤ M * B ∧
        ‖iteratedFDeriv ℝ 2 (fun q => axisCutoff k s q * c q) p‖ ≤ M * B / s ^ 2 ∧
          (‖p.2‖ < s / 2 →
            ‖iteratedFDeriv ℝ 2 (fun q => axisCutoff k s q * c q) p‖ ≤ M * B) := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_iteratedFDeriv_axisCutoff_le hk hc
  refine ⟨4 * M, by positivity, fun {s} hs hs1 {c B} hcs hcB p => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hcB 0 (mem_ball_self two_pos)).2.1
  by_cases hp : p ∈ tsupport (axisCutoff k s)
  swap
  · have h1 : (fun q => axisCutoff k s q * c q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [hq, Pi.zero_apply, zero_mul]
    rw [h1.fderiv_eq, (h1.iteratedFDeriv ℝ 2).eq_of_nhds, fderiv_fun_const,
      iteratedFDeriv_const_of_ne two_ne_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact ⟨by positivity, by positivity, fun _ => by positivity⟩
  obtain ⟨hp1, hp2⟩ := tsupport_axisCutoff_subset hs hp
  rw [mem_closedBall_zero_iff] at hp2
  have hp' : p ∈ ball 0 2 := mem_ball_zero_iff.2 (max_lt
    ((mem_ball_zero_iff.1 (hk1 hp1)).trans one_lt_two) (by linarith))
  obtain ⟨hc0, hc1, hc2⟩ := hcB p hp'
  have hg : ContDiffOn ℝ ∞ (axisCutoff k s) (ball 0 2) := (contDiff_axisCutoff hk).contDiffOn
  have h0 := (hbound hs hs1 p 0 (by norm_num)).1
  obtain ⟨h1, h1'⟩ := hbound hs hs1 p 1 (by norm_num)
  obtain ⟨h2, h2'⟩ := hbound hs hs1 p 2 le_rfl
  rw [norm_iteratedFDeriv_zero, pow_zero, div_one, Real.norm_eq_abs] at h0
  rw [norm_iteratedFDeriv_one, pow_one] at h1
  rw [norm_iteratedFDeriv_one] at h1'
  have h3 := norm_iteratedFDeriv_two_mul_le isOpen_ball hg hcs hp'
  have hcs' : |c p| ≤ B * s := hc0.trans (by gcongr)
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  refine ⟨?_, h3.trans ?_, fun hp => h3.trans ?_⟩
  · rw [fderiv_fun_mul (hg.contDiffAt (isOpen_ball.mem_nhds hp') |>.differentiableAt (by simp))
      (hcs.contDiffAt (isOpen_ball.mem_nhds hp') |>.differentiableAt (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ M * B + B * s * (M / s) := by gcongr
      _ = 2 * M * B := by
        field_simp
        ring
      _ ≤ _ := by
        gcongr
        norm_num
  · have h4 : M * B ≤ M * B / s ^ 2 := le_div_self (by positivity) (by positivity) hs2
    have h5 : M / s * B ≤ M * B / s ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith
    have h6 : M / s ^ 2 * (B * s) ≤ M * B / s ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
      exact mul_le_of_le_one_right hB hs1
    calc _ ≤ M * B + 2 * (M / s) * B + M / s ^ 2 * (B * s) := by gcongr
      _ ≤ 4 * (M * B / s ^ 2) := by linarith
      _ = _ := by ring
  · have h4 : |c p| ≤ B := hcs'.trans (mul_le_of_le_one_right hB hs1)
    have h5 := h1' hp
    have h6 := h2' hp
    calc _ ≤ M * B + 2 * M * B + M * B := by gcongr
      _ = _ := by ring

end SeibergWitten.VortexPosition
