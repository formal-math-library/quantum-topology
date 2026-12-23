/-
The energy of solutions near a flat ray at half the scale.
-/
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Canon.Lemmas.SeibergWitten.FlatRay.AwayFromRay
import Canon.Lemmas.SeibergWitten.FlatRay.Stokes
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureNearZeros

/-!
# The energy near a flat ray at half the scale

The energy of a solution over a disc is bounded by the energy over a larger disc, divided by the
radius, and by a constant. This follows from Stokes' theorem for the curvature and the form given by
the field, as the curvature is at most the density of the energy, divided by the distance from the
ray. So the energy over a small disc has a bound which does not depend on the solution, if the
solution is given over a large disc.

## Main result

* `SeibergWitten.FlatRay.exists_integral_half_le`
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {κ D L δ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ} {p : ℂ × ℂ}

/-- The density of the energy near a ray. -/
private def energy (κ : ℝ) (k : ℝ → ℝ) (α β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)

private theorem rayLength_nonneg : 0 ≤ rayLength k p := Real.sqrt_nonneg _

private theorem energy_nonneg (hκ : 0 ≤ κ) : 0 ≤ energy κ k α β p :=
  mul_nonneg hκ (mul_nonneg rayLength_nonneg (abs_nonneg _))

/-- The energy and the curvature at a point off the ray. -/
private theorem exists_energy_le : ∃ K : ℝ, 0 < K ∧ ∀ {D L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsRaySolution D L κ k A α β → ‖p.1‖ ≤ L - 1 → ‖p.2‖ ≤ 7 / 4 → p.2 ≠ 0 →
        energy κ k α β p ≤ κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) +
          K * ‖p.2‖⁻¹ ∧
        ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
          K * (‖p.2‖⁻¹ + energy κ k α β p) := by
  obtain ⟨K, hK, H⟩ := exists_pow_mul_curvature_le 10 (r := 1 / 8) (by norm_num)
  refine ⟨100 * K, by positivity, fun {D L κ k α β A p} hκ hk h hp1 hp2 hp => ?_⟩
  have hU : closedBall p (1 / 8) ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 := fun q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 := (norm_fst_le (q - p)).trans hq
    have h2 := (norm_snd_le (q - p)).trans hq
    have h3 := norm_add_le p.1 (q.1 - p.1)
    have h4 := norm_add_le p.2 (q.2 - p.2)
    rw [add_sub_cancel] at h3 h4
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  set m := rayLength k p with hm
  set e := energy κ k α β p with he
  obtain ⟨h1, h2⟩ := H κ hκ (isOpen_ball.prod isOpen_ball) (contDiff_rayFst hk.contDiff).contDiffOn
    (contDiff_raySnd hk.contDiff).contDiffOn h.isSolutionOn (fun q hq => ⟨(h.sum_sq_le q hq).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 2), fun n hn => hk.norm_iteratedFDeriv_le
        (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2) hn⟩) hU hm rfl
  have hz : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  have hm1 : 99 / 100 * ‖p.2‖ ≤ m := hk.le_rayLength (by linarith)
  have hm0 : 0 < m := by linarith
  have hinv : m⁻¹ ≤ 2 * ‖p.2‖⁻¹ := by
    rw [inv_le_comm₀ hm0 (by positivity), mul_inv, inv_inv]
    linarith
  have hkm : |k p.1.im| ≤ m := by
    refine Real.abs_le_sqrt ?_
    exact le_add_of_nonneg_right (by positivity)
  set h₀ := m - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)
  have he' : e = κ * (m * |h₀|) := rfl
  have he0 : 0 ≤ e := energy_nonneg (by linarith)
  have h3 : κ * m ^ 2 * |h₀| = m * e := by
    rw [he']
    ring
  constructor
  · have h4 : -(K * m⁻¹) ≤ κ * (m * h₀) := by
      have h4 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hm0.le)
      have h5 : κ * m ^ 2 * h₀ * m⁻¹ = κ * (m * h₀) := by field_simp
      linarith
    have h5 := mul_le_mul_of_nonneg_left hinv hK.le
    rw [he']
    rcases abs_cases h₀ with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6]
    · have : 0 ≤ 100 * K * ‖p.2‖⁻¹ := by positivity
      linarith
    · have : 0 ≤ K * ‖p.2‖⁻¹ := by positivity
      linarith
  · have h4 (i j : Fin 4) : m ^ 2 * |MovingField.curvature A i j p| ≤ 2 * K * (‖p.2‖⁻¹ + e) := by
      have h4 := mul_le_mul_of_nonneg_right (h2 i j) (inv_nonneg.2 hm0.le)
      rw [h3] at h4
      have h5 : m ^ 3 * |MovingField.curvature A i j p| * m⁻¹ =
          m ^ 2 * |MovingField.curvature A i j p| := by field_simp
      have h6 : K * (1 + m * e) * m⁻¹ = K * (m⁻¹ + e) := by field_simp
      have h7 := mul_le_mul_of_nonneg_left hinv hK.le
      have h8 : 0 ≤ K * e := by positivity
      linarith
    have h5 : m ^ 2 * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ 32 * K * (‖p.2‖⁻¹ + e) := by
      simp only [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h4 i j).trans_eq ?_
      simp
      ring
    have h6 : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) ≤ 3 * m ^ 2 := by
      have h7 : ‖p.2‖ ≤ 100 / 99 * m := by linarith
      calc ‖p.2‖ * (|k p.1.im| + ‖p.2‖) ≤ 100 / 99 * m * (m + 100 / 99 * m) := by gcongr
        _ ≤ 3 * m ^ 2 := by nlinarith [sq_nonneg m]
    have h7 : 0 ≤ ∑ i, ∑ j, |MovingField.curvature A i j p| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h8 : 0 ≤ K * (‖p.2‖⁻¹ + e) := by positivity
    calc _ ≤ 3 * m ^ 2 * ∑ i, ∑ j, |MovingField.curvature A i j p| :=
          mul_le_mul_of_nonneg_right h6 h7
      _ ≤ _ := by linarith

/-- A cut-off function on the base. -/
private def baseBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A cut-off function on the fibres. -/
private def fibreBump : ContDiffBump (0 : ℂ) := ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

/-- The cut-off function for the disc of radius `T` about `b`. -/
private def base (T : ℝ) (b x : ℂ) : ℝ := baseBump (T⁻¹ • (x - b))

private def cutoff (T : ℝ) (b : ℂ) (p : ℂ × ℂ) : ℝ := base T b p.1 * fibreBump p.2

private theorem contDiff_base (T : ℝ) (b : ℂ) : ContDiff ℝ ∞ (base T b) :=
  baseBump.contDiff.comp ((contDiff_const_smul _).comp (contDiff_id.sub contDiff_const))

private theorem contDiff_cutoff (T : ℝ) (b : ℂ) : ContDiff ℝ ∞ (cutoff T b) :=
  ((contDiff_base T b).comp contDiff_fst).mul (fibreBump.contDiff.comp contDiff_snd)

private theorem base_nonneg {T : ℝ} {x : ℂ} : 0 ≤ base T b x := baseBump.nonneg

private theorem cutoff_nonneg {T : ℝ} : 0 ≤ cutoff T b p := mul_nonneg base_nonneg fibreBump.nonneg

private theorem base_eq_one {T : ℝ} {x : ℂ} (hT : 0 < T) (hx : ‖x - b‖ ≤ T) : base T b x = 1 := by
  refine baseBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
  exact hx.trans_eq (mul_one T).symm

private theorem tsupport_base_subset {T : ℝ} (hT : 0 < T) :
    tsupport (base T b) ⊆ closedBall b (2 * T) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have h1 : T⁻¹ • (x - b) ∈ Function.support baseBump := hx
  rw [baseBump.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hT.le,
    inv_mul_lt_iff₀ hT] at h1
  rw [mem_closedBall, dist_eq_norm, mul_comm]
  exact h1.le

private theorem tsupport_cutoff_subset {T : ℝ} (hT : 0 < T) :
    tsupport (cutoff T b) ⊆ closedBall b (2 * T) ×ˢ closedBall 0 (7 / 4) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_closedBall.prod isClosed_closedBall)
  exact ⟨tsupport_base_subset hT (subset_tsupport _ (left_ne_zero_of_mul hp)),
    fibreBump.tsupport_eq.subset (subset_tsupport _ (right_ne_zero_of_mul hp))⟩

private theorem hasCompactSupport_cutoff {T : ℝ} (hT : 0 < T) : HasCompactSupport (cutoff T b) :=
  ((isCompact_closedBall b _).prod (isCompact_closedBall 0 _)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_cutoff_subset hT)

private theorem integral_base {T : ℝ} (hT : 0 < T) :
    Integrable (base T b) ∧ ∫ x, base T b x = T ^ 2 * ∫ x, baseBump x := by
  refine ⟨(contDiff_base T b).continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall b _).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_base_subset hT)), ?_⟩
  have h1 := integral_sub_right_eq_self (fun x => baseBump (T⁻¹ • x)) b (μ := volume)
  refine h1.trans ?_
  rw [Measure.integral_comp_smul, finrank_real_complex, inv_pow, inv_inv,
    abs_of_pos (by positivity), smul_eq_mul]

/-- The derivative of the cut-off function. -/
private theorem exists_norm_fderiv_cutoff_le : ∃ M : ℝ, 0 < M ∧
    ∀ {T : ℝ} {b : ℂ} {p : ℂ × ℂ}, 0 < T → ‖fderiv ℝ (cutoff T b) p‖ ≤ M / T * cutoff (2 * T) b p +
      base (2 * T) b p.1 * ‖fderiv ℝ fibreBump p.2‖ := by
  obtain ⟨M, hM⟩ := (baseBump.contDiff.continuous_fderiv
    (n := 1) one_ne_zero).bounded_above_of_compact_support (baseBump.hasCompactSupport.fderiv ℝ)
  refine ⟨max M 1, by positivity, fun {T b p} hT => ?_⟩
  by_cases hx : ‖p.1 - b‖ ≤ 2 * T
  · have h1 : HasFDerivAt (base T b) _ p.1 := ((baseBump.contDiff (n := 1)).differentiable
      one_ne_zero (T⁻¹ • (p.1 - b))).hasFDerivAt.comp p.1
        (((hasFDerivAt_id p.1).sub_const b).const_smul T⁻¹)
    have h2 := ((fibreBump.contDiff (n := 1)).differentiable one_ne_zero p.2).hasFDerivAt
    have h3 : HasFDerivAt (cutoff T b) _ p :=
      (h1.comp p hasFDerivAt_fst).mul (h2.comp p hasFDerivAt_snd)
    rw [h3.fderiv, cutoff, base_eq_one (by positivity) hx, one_mul, one_mul, add_comm]
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg fibreBump.nonneg, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ fibreBump.nonneg
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
        (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ)).trans
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, div_eq_mul_inv]
      exact mul_le_mul ((hM _).trans (le_max_left _ _)) (mul_le_of_le_one_right (by positivity)
        ContinuousLinearMap.norm_id_le) (by positivity) (by positivity)
    · have h4 : ‖(base T b ∘ Prod.fst) p‖ ≤ 1 :=
        (Real.norm_of_nonneg base_nonneg).trans_le baseBump.le_one
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) h4).trans ?_
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ))
  · have h1 : p ∉ tsupport (cutoff T b) := fun h => hx <| by
      rw [← dist_eq_norm]
      exact (tsupport_cutoff_subset hT h).1
    rw [fderiv_of_notMem_tsupport ℝ h1, norm_zero]
    exact add_nonneg (mul_nonneg (by positivity) cutoff_nonneg)
      (mul_nonneg base_nonneg (norm_nonneg _))

private theorem tsupport_cutoff_subset_ball {T : ℝ} (hT : 0 < T) (hL : ‖b‖ + 2 * T < L) :
    tsupport (cutoff T b) ⊆ ball 0 L ×ˢ ball 0 2 :=
  (tsupport_cutoff_subset hT).trans (Set.prod_mono (closedBall_subset_ball' (by
    rw [dist_zero_right]
    linarith)) (closedBall_subset_ball (by norm_num)))

/-- A continuous function against the cut-off function. -/
private theorem integrable_cutoff_mul {T : ℝ} {g : ℂ × ℂ → ℝ} (hT : 0 < T) (hL : ‖b‖ + 2 * T < L)
    (hg : ContinuousOn g (ball 0 L ×ˢ ball 0 2)) : Integrable fun p => cutoff T b p * g p := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun p => ?_)
    (HasCompactSupport.mul_right (hasCompactSupport_cutoff hT))
  by_cases hp : p ∈ tsupport (cutoff T b)
  · exact (contDiff_cutoff T b).continuous.continuousAt.mul (hg.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (tsupport_cutoff_subset_ball hT hL hp)))
  · refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
    rw [hq, Pi.zero_apply, zero_mul]

private theorem continuousOn_defect (hk : ContDiff ℝ ∞ k) (h : IsRaySolution D L κ k A α β) :
    ContinuousOn (fun p => rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) (ball 0 L ×ˢ ball 0 2) :=
  (continuous_rayLength hk).continuousOn.sub
    ((h.isSolutionOn.contDiffOn_first.continuousOn.norm.pow 2).add
      (h.isSolutionOn.contDiffOn_second.continuousOn.norm.pow 2))

private theorem continuousOn_energy (hk : ContDiff ℝ ∞ k) (h : IsRaySolution D L κ k A α β) :
    ContinuousOn (energy κ k α β) (ball 0 L ×ˢ ball 0 2) :=
  continuousOn_const.mul ((continuous_rayLength hk).continuousOn.mul (continuousOn_defect hk h).abs)

/-- Almost all points are off the ray. -/
private theorem ae_snd_ne_zero : ∀ᵐ p : ℂ × ℂ, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))

private theorem integrable_fibreBump_mul_inv : Integrable fun z : ℂ => fibreBump z * ‖z‖⁻¹ := by
  have h1 := (MeasurableRiemann.integrable_div_sub (σ := fun z => (fibreBump z : ℂ)) (r := 7 / 4)
    (continuous_ofReal.comp fibreBump.continuous) (fun z hz => by
      rw [fibreBump.zero_of_le_dist (not_le.1 hz).le, ofReal_zero]) 0).norm
  refine h1.congr (.of_forall fun z => ?_)
  simp [fibreBump.nonneg, div_eq_mul_inv]

/-- **The energy in terms of that on a larger disc**. -/
private theorem exists_integral_cutoff_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {D L κ δ T : ℝ} {k : ℝ → ℝ}
    {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, C ≤ κ → C * δ ≤ 1 → IsFlatProfile δ L k →
      IsRaySolution D L κ k A α β → 1 ≤ T → ‖b‖ + 4 * T + 1 ≤ L →
        ∫ p, cutoff T b p * energy κ k α β p ≤
          C * T ^ 2 + C / T * ∫ p, cutoff (2 * T) b p * energy κ k α β p := by
  obtain ⟨K, hK, hE⟩ := exists_energy_le
  obtain ⟨M, hM, hcut⟩ := exists_norm_fderiv_cutoff_le
  obtain ⟨B₁, hB₁, hoff⟩ := exists_le_of_isRaySolution
  obtain ⟨B₂, hB₂, hflux⟩ := exists_abs_integral_curvature_le fibreBump.contDiff
    fibreBump.tsupport_eq.subset fun z hz =>
      fibreBump.one_of_mem_closedBall (ball_subset_closedBall hz)
  set c₀ := ∫ x, baseBump x
  set c₁ := ∫ z : ℂ, fibreBump z * ‖z‖⁻¹
  set c₂ := ∫ z : ℂ, ‖fderiv ℝ fibreBump z‖
  have hc₀ : 0 ≤ c₀ := integral_nonneg fun _ => baseBump.nonneg
  have hc₁ : 0 ≤ c₁ := integral_nonneg fun _ => mul_nonneg fibreBump.nonneg (by positivity)
  have hc₂ : 0 ≤ c₂ := integral_nonneg fun _ => norm_nonneg _
  set N := K * c₀ * c₁ + B₂ * c₀ + 200 * M * K * c₀ * c₁ + 12800 * B₁ * c₀ * c₂ + c₀ * c₁
  have hN : 0 ≤ N := by positivity
  refine ⟨100 + 100 * K + B₁ + B₂ + 100 * M * K + 2 * N, by
    have : 0 ≤ M * K := by positivity
    linarith, fun {D L κ δ T k α β A b} hCκ hCδ hk h hT hL => ?_⟩
  have hMK : 0 ≤ M * K := by positivity
  have hT0 : 0 < T := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hL0 : 0 < L := by linarith [norm_nonneg b]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hk.abs_iteratedDeriv_le 0 (by simpa) 0 (by norm_num))
  have hδ1 : 100 * δ + 100 * (K * δ) ≤ 1 := by
    have h1 : 0 ≤ (B₁ + B₂ + 100 * M * K + 2 * N) * δ := by positivity
    linarith
  have hKδ : 0 ≤ K * δ := by positivity
  have hk' : IsFlatProfile (1 / 100) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans (by linarith)⟩
  set e := energy κ k α β with he
  have he0 (p : ℂ × ℂ) : 0 ≤ e p := energy_nonneg (by linarith)
  set U := ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 with hU
  have hUo : IsOpen U := isOpen_ball.prod isOpen_ball
  -- the supports
  have hin {x : ℂ} (hx : x ∈ closedBall b (4 * T)) : ‖x‖ ≤ L - 1 := by
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith [norm_le_norm_add_norm_sub' x b]
  have hint {S : ℝ} (hS : 0 < S) (hST : S ≤ 2 * T) {g : ℂ × ℂ → ℝ} (hg : ContinuousOn g U) :
      Integrable fun p => cutoff S b p * g p := integrable_cutoff_mul hS (by linarith) hg
  have hec : ContinuousOn e U := continuousOn_energy hk.contDiff h
  have hI (S : ℝ) (hS : 0 < S) :
      Integrable (fun p : ℂ × ℂ => base S b p.1 * (fibreBump p.2 * ‖p.2‖⁻¹)) ∧
      ∫ p : ℂ × ℂ, base S b p.1 * (fibreBump p.2 * ‖p.2‖⁻¹) = S ^ 2 * c₀ * c₁ := by
    refine ⟨(integral_base hS).1.mul_prod integrable_fibreBump_mul_inv, ?_⟩
    rw [← (integral_base hS).2]
    exact integral_prod_mul (base S b) fun z : ℂ => fibreBump z * ‖z‖⁻¹
  have hI' (S : ℝ) (hS : 0 < S) :
      Integrable (fun p : ℂ × ℂ => base S b p.1 * ‖fderiv ℝ fibreBump p.2‖) ∧
      ∫ p : ℂ × ℂ, base S b p.1 * ‖fderiv ℝ fibreBump p.2‖ = S ^ 2 * c₀ * c₂ := by
    refine ⟨(integral_base hS).1.mul_prod (((fibreBump.contDiff (n := 1)).continuous_fderiv
      one_ne_zero).integrable_of_hasCompactSupport (fibreBump.hasCompactSupport.fderiv ℝ)).norm, ?_⟩
    rw [← (integral_base hS).2]
    exact integral_prod_mul (base S b) fun z : ℂ => ‖fderiv ℝ fibreBump z‖
  have hpos (S : ℝ) (p : ℂ × ℂ) : 0 ≤ base S b p.1 * (fibreBump p.2 * ‖p.2‖⁻¹) :=
    mul_nonneg base_nonneg (mul_nonneg fibreBump.nonneg (by positivity))
  have him {x : ℂ} (hx : ‖x‖ < L) {n : ℕ} (hn : n ≤ 4) : |iteratedDeriv n k x.im| ≤ δ :=
    hk.abs_iteratedDeriv_le _ ((abs_im_le_norm x).trans_lt hx) n hn
  -- the energy is given by the curvature
  let g (p : ℂ × ℂ) : ℝ := κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)))
  let f (p : ℂ × ℂ) : ℝ := k p.1.im * MovingField.curvature A 2 3 p
  have hf : ContinuousOn f U := (hk.contDiff.continuous.comp
    (continuous_im.comp continuous_fst)).continuousOn.mul fun p hp => (contDiffAt_curvature
      (h.isSolutionOn.contDiffOn_form.contDiffAt (hUo.mem_nhds hp))
        2 3).continuousAt.continuousWithinAt
  have hg : ContinuousOn g U := continuousOn_const.mul
    ((continuous_rayLength hk.contDiff).continuousOn.mul (continuousOn_defect hk.contDiff h))
  have ha : ∫ p, cutoff T b p * e p ≤ (∫ p, cutoff T b p * g p) + K * (T ^ 2 * c₀ * c₁) := by
    rw [← (hI T hT0).2, ← integral_const_mul, ← integral_add (hint hT0 (by linarith) hg)
      ((hI T hT0).1.const_mul K)]
    refine integral_mono_ae (hint hT0 (by linarith) hec) ((hint hT0 (by linarith) hg).add
      ((hI T hT0).1.const_mul K)) ?_
    filter_upwards [ae_snd_ne_zero] with p hp
    by_cases h0 : p ∈ tsupport (cutoff T b)
    · have h1 := tsupport_cutoff_subset hT0 h0
      have h2 := (hE hκ1 hk' h (hin (closedBall_subset_closedBall (by linarith) h1.1))
        (mem_closedBall_zero_iff.1 h1.2) hp).1
      refine (mul_le_mul_of_nonneg_left h2 cutoff_nonneg).trans_eq ?_
      simp only [cutoff, g]
      ring
    · rw [image_eq_zero_of_notMem_tsupport h0, zero_mul, zero_mul, zero_add]
      exact mul_nonneg hK.le (hpos T p)
  have hb := integral_mul_add_le (δ := δ) (by linarith) hUo h.isSolutionOn hk.contDiff
    (fun p hp => ⟨by
      rw [← iteratedDeriv_one]
      exact (him (mem_ball_zero_iff.1 hp.1) (by norm_num)).trans (by linarith),
        him (mem_ball_zero_iff.1 hp.1) (by norm_num)⟩) (contDiff_cutoff T b)
    (hasCompactSupport_cutoff hT0) (tsupport_cutoff_subset_ball hT0 (by linarith))
    fun p => cutoff_nonneg
  have hc : -(B₂ * (T ^ 2 * c₀)) ≤ ∫ p, cutoff T b p * f p := by
    have h1 : ∫ p, cutoff T b p * f p =
        ∫ x, base T b x * (k x.im * ∫ z, fibreBump z * MovingField.curvature A 2 3 (x, z)) := by
      refine (integral_prod _ (hint hT0 (by linarith) hf)).trans
        (integral_congr_ae (.of_forall fun x => ?_))
      simp only [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [cutoff, f]
      ring
    rw [h1, ← (integral_base (b := b) hT0).2, ← integral_const_mul]
    refine neg_le_of_abs_le ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integral_base hT0).1.const_mul B₂) (.of_forall fun x => ?_)
    by_cases h0 : x ∈ tsupport (base T b)
    · have h2 := hin (closedBall_subset_closedBall (by linarith) (tsupport_base_subset hT0 h0))
      have h3 := (him (h2.trans_lt (by linarith)) (n := 0) (by norm_num)).trans
        (by linarith : δ ≤ 1)
      rw [iteratedDeriv_zero] at h3
      have h4 := hflux (by linarith) hk' h h2
      rw [norm_mul, norm_mul, Real.norm_of_nonneg base_nonneg, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_comm B₂]
      refine mul_le_mul_of_nonneg_left ?_ base_nonneg
      exact (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [image_eq_zero_of_notMem_tsupport h0, zero_mul, norm_zero, mul_zero]
  have hd : ∫ p, (‖fderiv ℝ (cutoff T b) p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) +
      cutoff T b p * (δ * ‖p.2‖ ^ 2)) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
        M / T * K * ((2 * T) ^ 2 * c₀ * c₁ + ∫ p, cutoff (2 * T) b p * e p) +
          64 * B₁ * ((2 * T) ^ 2 * c₀ * c₂) +
            K * δ * (T ^ 2 * c₀ * c₁ + ∫ p, cutoff T b p * e p) := by
    have i1 : Integrable fun p : ℂ × ℂ => base (2 * T) b p.1 * (fibreBump p.2 * ‖p.2‖⁻¹) +
      cutoff (2 * T) b p * e p := (hI (2 * T) (by linarith)).1.add (hint (by linarith) le_rfl hec)
    have i2 := (hI' (2 * T) (by linarith)).1
    have i3 : Integrable fun p : ℂ × ℂ => base T b p.1 * (fibreBump p.2 * ‖p.2‖⁻¹) +
      cutoff T b p * e p := (hI T hT0).1.add (hint hT0 (by linarith) hec)
    have i12 : Integrable fun p : ℂ × ℂ => M / T * K * (base (2 * T) b p.1 *
      (fibreBump p.2 * ‖p.2‖⁻¹) + cutoff (2 * T) b p * e p) + 64 * B₁ * (base (2 * T) b p.1 *
        ‖fderiv ℝ fibreBump p.2‖) := (i1.const_mul _).add (i2.const_mul _)
    rw [← (hI (2 * T) (by linarith)).2, ← (hI' (2 * T) (by linarith)).2, ← (hI T hT0).2,
      ← integral_add (hI (2 * T) (by linarith)).1 (hint (by linarith) le_rfl hec),
      ← integral_add (hI T hT0).1 (hint hT0 (by linarith) hec), ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _),
      ← integral_add i12 (i3.const_mul _)]
    have hS (p : ℂ × ℂ) : 0 ≤ ∑ i, ∑ j, |MovingField.curvature A i j p| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hW (p : ℂ × ℂ) : 0 ≤ ‖p.2‖ * (|k p.1.im| + ‖p.2‖) := by positivity
    refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (add_nonneg (mul_nonneg
      (norm_nonneg _) (hW p)) (mul_nonneg cutoff_nonneg (by positivity))) (hS p))
      (i12.add (i3.const_mul _)) ?_
    filter_upwards [ae_snd_ne_zero] with p hp
    by_cases h0 : p ∈ closedBall b (4 * T) ×ˢ closedBall (0 : ℂ) (7 / 4)
    · have h1 := mem_closedBall_zero_iff.1 h0.2
      have h2 := (hE hκ1 hk' h (hin h0.1) h1 hp).2
      have h3 : ‖fderiv ℝ fibreBump p.2‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖) *
          ∑ i, ∑ j, |MovingField.curvature A i j p|) ≤ 64 * B₁ * ‖fderiv ℝ fibreBump p.2‖ := by
        by_cases h4 : p.2 ∈ ball (0 : ℂ) (5 / 4)
        · have h5 : fderiv ℝ fibreBump p.2 = 0 := by
            rw [(fibreBump.eventuallyEq_one_of_mem_ball h4).fderiv_eq]
            exact fderiv_const_apply 1
          rw [h5, norm_zero, zero_mul, mul_zero]
        · rw [mem_ball_zero_iff, not_lt] at h4
          obtain ⟨-, -, h5⟩ := hoff (by linarith) hk' h (hin h0.1) (by linarith) (by linarith)
          have h6 : ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ 16 * B₁ := by
            refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h5 i j).trans_eq ?_
            simp
            ring
          have h7 := him ((hin h0.1).trans_lt (by linarith)) (n := 0) (by norm_num)
          rw [iteratedDeriv_zero] at h7
          have h8 : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) ≤ 7 / 4 * (1 / 100 + 7 / 4) := by
            gcongr
            linarith
          have h9 := mul_le_mul (h8.trans (by norm_num : _ ≤ (4 : ℝ))) h6 (hS p) (by norm_num)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      set S := ∑ i, ∑ j, |MovingField.curvature A i j p|
      set W := ‖p.2‖ * (|k p.1.im| + ‖p.2‖) with hWdef
      have hWS : 0 ≤ W * S := mul_nonneg (hW p) (hS p)
      have h4 := mul_le_mul_of_nonneg_right (hcut (b := b) (p := p) hT0) hWS
      have h5 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ M / T * cutoff (2 * T) b p from mul_nonneg (by positivity) cutoff_nonneg)
      have h6 := mul_le_mul_of_nonneg_left h3 (base_nonneg (b := b) (T := 2 * T) (x := p.1))
      have h7 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ δ * cutoff T b p from mul_nonneg hδ0 cutoff_nonneg)
      have h8 : cutoff T b p * (δ * ‖p.2‖ ^ 2) * S ≤ δ * cutoff T b p * (W * S) := by
        have h9 : ‖p.2‖ ^ 2 ≤ W := by
          rw [hWdef, mul_add, ← sq]
          exact le_add_of_nonneg_left (by positivity)
        have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (hS p))
          (show 0 ≤ δ * cutoff T b p from mul_nonneg hδ0 cutoff_nonneg)
        linarith
      simp only [cutoff] at h4 h5 h6 h7 h8 ⊢
      linarith
    · have h1 : p ∉ tsupport (cutoff T b) := fun h1 => h0 ⟨closedBall_subset_closedBall
        (by linarith) (tsupport_cutoff_subset hT0 h1).1, (tsupport_cutoff_subset hT0 h1).2⟩
      have h2 : 0 ≤ cutoff (2 * T) b p * e p := mul_nonneg cutoff_nonneg (he0 p)
      have h3 : 0 ≤ cutoff T b p * e p := mul_nonneg cutoff_nonneg (he0 p)
      have h4 := hpos (2 * T) p
      have h5 := hpos T p
      have h6 : 0 ≤ base (2 * T) b p.1 * ‖fderiv ℝ fibreBump p.2‖ :=
        mul_nonneg base_nonneg (norm_nonneg _)
      rw [fderiv_of_notMem_tsupport ℝ h1, image_eq_zero_of_notMem_tsupport h1, norm_zero, zero_mul,
        zero_mul, add_zero, zero_mul]
      rw [image_eq_zero_of_notMem_tsupport h1] at h3
      positivity
  have h1 : ∫ p, cutoff T b p * (g p + f p) =
      (∫ p, cutoff T b p * g p) + ∫ p, cutoff T b p * f p := by
    rw [← integral_add (hint hT0 (by linarith) hg) (hint hT0 (by linarith) hf)]
    exact integral_congr_ae (.of_forall fun p => mul_add _ _ _)
  change ∫ p, cutoff T b p * (g p + f p) ≤ _ at hb
  rw [h1] at hb
  set I₁ := ∫ p, cutoff T b p * e p
  set I₂ := ∫ p, cutoff (2 * T) b p * e p
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun p => mul_nonneg cutoff_nonneg (he0 p)
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun p => mul_nonneg cutoff_nonneg (he0 p)
  have h2 : M / T * K * ((2 * T) ^ 2 * c₀ * c₁) ≤ 4 * (M * K * c₀ * c₁) * T ^ 2 := by
    have h3 : M / T ≤ M := div_le_self hM.le hT
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ K * ((2 * T) ^ 2 * c₀ * c₁) by positivity)
    linarith
  have h3 : 50 * (K * δ * I₁) ≤ I₁ / 2 := by
    have h4 := mul_le_mul_of_nonneg_right (show 50 * (K * δ) ≤ 1 / 2 by linarith) hI₁
    linarith
  have h4 : 50 * (K * δ * (T ^ 2 * c₀ * c₁)) ≤ c₀ * c₁ * T ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_right (show 50 * (K * δ) ≤ 1 by linarith)
      (show 0 ≤ T ^ 2 * c₀ * c₁ by positivity)
    linarith
  have h5 : 100 * M * K / T * I₂ ≤ (100 + 100 * K + B₁ + B₂ + 100 * M * K + 2 * N) / T * I₂ := by
    gcongr
    linarith
  have h6 : 2 * N * T ^ 2 ≤ (100 + 100 * K + B₁ + B₂ + 100 * M * K + 2 * N) * T ^ 2 := by
    gcongr
    linarith
  have h7 : M / T * K * I₂ = M * K / T * I₂ := by ring
  have h8 : 2 * N * T ^ 2 = 2 * (K * c₀ * c₁ * T ^ 2 + B₂ * c₀ * T ^ 2 +
    200 * (M * K * c₀ * c₁) * T ^ 2 + 12800 * (B₁ * c₀ * c₂) * T ^ 2 + c₀ * c₁ * T ^ 2) := by
    simp only [N]
    ring
  have h9 : 100 * M * K / T * I₂ = 100 * (M * K / T * I₂) := by ring
  linarith

/-- The energy over a large disc: cover it by discs of radius one. -/
private theorem integral_cutoff_le (hκ : 0 ≤ κ) (hk : ContDiff ℝ ∞ k)
    (h : IsRaySolution D L κ k A α β) {T : ℝ} (hT : 1 ≤ T) (hL : ‖b‖ + 2 * T + 2 ≤ L) :
    ∫ p, cutoff T b p * energy κ k α β p ≤ 81 * T ^ 2 * D := by
  classical
  set e := energy κ k α β
  have he0 (p : ℂ × ℂ) : 0 ≤ e p := energy_nonneg hκ
  have hT0 : 0 < T := by linarith
  set N : ℕ := ⌈2 * T⌉₊ + 1
  let c (i : ℤ × ℤ) : ℂ := b + (i.1 + i.2 * I)
  let s : Finset (ℤ × ℤ) := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter fun i =>
    ‖(i.1 + i.2 * I : ℂ)‖ ≤ 2 * T + 1
  let Q (i : ℤ × ℤ) : Set (ℂ × ℂ) := closedBall (c i) (3 / 4) ×ˢ closedBall 0 (7 / 4)
  have hQ (i : ℤ × ℤ) : IsCompact (Q i) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc {i : ℤ × ℤ} (hi : i ∈ s) : ball (c i) 1 ⊆ ball 0 L := by
    refine ball_subset_ball' ?_
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := norm_add_le b (i.1 + i.2 * I : ℂ)
    rw [dist_zero_right]
    linarith
  have hQ1 (i : ℤ × ℤ) : Q i ⊆ ball (c i) 1 ×ˢ ball 0 2 :=
    Set.prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by norm_num))
  have hint {i : ℤ × ℤ} (hi : i ∈ s) : Integrable ((Q i).indicator e) :=
    (integrable_indicator_iff (hQ i).measurableSet).2 (((continuousOn_energy hk h).mono
      ((hQ1 i).trans (Set.prod_mono_left (hc hi)))).integrableOn_compact (hQ i))
  have hcard : (s.card : ℝ) ≤ 81 * T ^ 2 := by
    have h1 : s.card ≤ (2 * N + 1) ^ 2 := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_product, Int.card_Icc, sq]
      congr 1 <;> omega
    have h2 : (N : ℝ) ≤ 2 * T + 2 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)
      push_cast [N]
      linarith
    calc (s.card : ℝ) ≤ (2 * N + 1) ^ 2 := by exact_mod_cast h1
      _ ≤ (9 * T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 81 * T ^ 2 := by ring
  have hD : 0 ≤ D := by
    have h1 : ball b 1 ⊆ ball (0 : ℂ) L := ball_subset_ball' (by
      rw [dist_zero_right]
      linarith)
    simpa using h.integral_le b h1 ∅ isCompact_empty (Set.empty_subset _)
  have hcover (p : ℂ × ℂ) : cutoff T b p * e p ≤ ∑ i ∈ s, (Q i).indicator e p := by
    have h0 (i : ℤ × ℤ) : 0 ≤ (Q i).indicator e p := Set.indicator_nonneg (fun p _ => he0 p) p
    by_cases hp : p ∈ tsupport (cutoff T b)
    · obtain ⟨h1, h2⟩ := tsupport_cutoff_subset hT0 hp
      rw [mem_closedBall, dist_eq_norm] at h1
      set y := p.1 - b
      let i : ℤ × ℤ := (round y.re, round y.im)
      have h3 : ‖y - (i.1 + i.2 * I)‖ ≤ 3 / 4 := by
        refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
        have h4 := abs_le.1 (abs_sub_round y.re)
        have h5 := abs_le.1 (abs_sub_round y.im)
        rw [Complex.sq_norm, normSq_apply]
        simp [i]
        nlinarith
      have h4 : i ∈ s := by
        have hN (x : ℝ) (hx : |x| ≤ 2 * T) : round x ∈ Finset.Icc (-(N : ℤ)) N := by
          have h4 := abs_le.1 (abs_sub_round x)
          have h5 := abs_le.1 hx
          have h6 := Nat.le_ceil (2 * T)
          have h7 : (N : ℝ) = ⌈2 * T⌉₊ + 1 := by push_cast [N]; ring
          rw [Finset.mem_Icc]
          constructor
          · have h8 : -(N : ℝ) ≤ round x := by linarith
            exact_mod_cast h8
          · have h8 : (round x : ℝ) ≤ N := by linarith
            exact_mod_cast h8
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hN _ ((abs_re_le_norm y).trans h1),
          hN _ ((abs_im_le_norm y).trans h1)⟩, ?_⟩
        linarith [norm_le_norm_add_norm_sub y (i.1 + i.2 * I : ℂ)]
      have h5 : p ∈ Q i := by
        refine ⟨?_, h2⟩
        rw [mem_closedBall, dist_eq_norm, ← sub_sub]
        exact h3
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => h0 i) h4)
      rw [Set.indicator_of_mem h5]
      exact mul_le_of_le_one_left (he0 p) (mul_le_one₀ baseBump.le_one fibreBump.nonneg
        fibreBump.le_one)
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
      exact Finset.sum_nonneg fun i _ => h0 i
  calc ∫ p, cutoff T b p * e p ≤ ∫ p, ∑ i ∈ s, (Q i).indicator e p :=
        integral_mono_of_nonneg (.of_forall fun p => mul_nonneg cutoff_nonneg (he0 p))
          (integrable_finsetSum s fun i hi => hint hi) (.of_forall hcover)
    _ = ∑ i ∈ s, ∫ p in Q i, e p := by
      rw [integral_finsetSum s fun i hi => hint hi]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hQ i).measurableSet
    _ ≤ ∑ i ∈ s, D := Finset.sum_le_sum fun i hi => h.integral_le (c i) (hc hi) (Q i) (hQ i) (hQ1 i)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hD

/-- **The energy at half the scale** does not depend on the energy at the first one. -/
theorem exists_integral_half_le : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D, ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ K : ℝ, 0 < δ ∧
    0 < K ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ},
      K ≤ κ → IsFlatProfile δ L k → IsRaySolution D L κ k A α β → ‖b‖ ≤ L / 2 →
        ∫ p in ball b (1 / 2) ×ˢ ball 0 1,
          κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ D₀ / 8 := by
  obtain ⟨C, hC, H⟩ := exists_integral_cutoff_le
  set T₀ := 16 * C
  refine ⟨8 * (2 * C * T₀ ^ 2 + 1), by positivity, fun D => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (81 * T₀ ^ 2 * D) (by norm_num : (1 : ℝ) < 4)
  refine ⟨8 * (2 ^ n * T₀) + 2, fun L hL => ⟨C⁻¹, C, by positivity, by positivity,
    fun {κ k α β A b} hκ hk h hb => ?_⟩⟩
  have step (n : ℕ) : ∀ T, T₀ ≤ T → ‖b‖ + 4 * (2 ^ n * T) + 1 ≤ L →
      ∫ p, cutoff T b p * energy κ k α β p ≤ 2 * C * T ^ 2 +
        (16 ^ n)⁻¹ * ∫ p, cutoff (2 ^ n * T) b p * energy κ k α β p := by
    induction n with
    | zero =>
      intro T hT _
      simp only [pow_zero, inv_one, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro T hT hL'
      have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
      rw [pow_succ, mul_assoc] at hL'
      have h1 := H hκ (by rw [mul_inv_cancel₀ (by positivity)]) hk h (T := T) (b := b)
        (by linarith) (by
          have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
          nlinarith)
      have h2 := ih (2 * T) (by linarith) hL'
      have h3 : C / T ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hT0 (by norm_num)]
        linarith
      have h4 : 0 ≤ ∫ p, cutoff (2 * T) b p * energy κ k α β p :=
        integral_nonneg fun p => mul_nonneg cutoff_nonneg (energy_nonneg (by linarith))
      have h5 := mul_le_mul_of_nonneg_right h3 h4
      have h6 : 0 ≤ C * T ^ 2 := by positivity
      rw [pow_succ (16 : ℝ), mul_inv, pow_succ (2 : ℝ), mul_assoc (2 ^ n)]
      linarith
  have hC0 : 0 < C := by linarith
  have hT₀ : 1 ≤ T₀ := by linarith
  have hn0 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hnT : T₀ ≤ 2 ^ n * T₀ := le_mul_of_one_le_left (by positivity) hn0
  have h1 := step n T₀ le_rfl (by linarith)
  have h2 := integral_cutoff_le (b := b) (by linarith) hk.contDiff h (hT₀.trans hnT) (by linarith)
  have h3 : (16 ^ n)⁻¹ * ∫ p, cutoff (2 ^ n * T₀) b p * energy κ k α β p ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    refine h2.trans ?_
    have h4 : (16 : ℝ) ^ n = 4 ^ n * (2 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
      norm_num
    have h5 := mul_le_mul_of_nonneg_right hn.le (sq_nonneg (2 ^ n : ℝ))
    rw [h4]
    linarith
  have hS : MeasurableSet (ball b (1 / 2) ×ˢ ball (0 : ℂ) 1) :=
    measurableSet_ball.prod measurableSet_ball
  have h4 : ∫ p in ball b (1 / 2) ×ˢ ball 0 1, energy κ k α β p ≤
      ∫ p, cutoff T₀ b p * energy κ k α β p := by
    rw [← integral_indicator hS]
    refine integral_mono_of_nonneg (.of_forall fun p => Set.indicator_nonneg
      (fun p _ => energy_nonneg (by linarith)) p) ?_ (.of_forall fun p => ?_)
    · exact integrable_cutoff_mul (by linarith) (by linarith) (continuousOn_energy hk.contDiff h)
    · refine Set.indicator_le' (g := fun p => cutoff T₀ b p * energy κ k α β p) (fun p hp => ?_)
        (fun p _ => mul_nonneg cutoff_nonneg (energy_nonneg (by linarith))) p
      have h5 := mem_ball.1 hp.1
      rw [dist_eq_norm] at h5
      rw [cutoff, base_eq_one (by linarith) (by linarith),
        fibreBump.one_of_mem_closedBall (closedBall_subset_closedBall (by norm_num [fibreBump])
          (ball_subset_closedBall hp.2)), one_mul, one_mul]
  refine h4.trans ?_
  linarith

end SeibergWitten.FlatRay
