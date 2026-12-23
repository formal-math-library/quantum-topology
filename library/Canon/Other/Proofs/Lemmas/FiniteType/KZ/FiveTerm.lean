import Canon.Other.Proofs.Lemmas.FiniteType.KZ.FiveTermChart
import Mathlib.Analysis.ODE.Gronwall

/-!
# The five-term relation of the KZ associator

Around the pentagon of dihedral coordinates the constant of a joint solution at a corner changes
along each side by the associator of the residues at its two ends. Five sides give
`phi e b * phi d a * phi c e * phi b d * phi a c = 1`.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {n : ℕ} {a b c d e : 𝔸} {Z : ℝ × ℝ → 𝔸}

/-- `k` is the constant of `Z` at the corner `(0, 0)` of its chart: `s ^ (-(a + b)) Z` tends to `k`
along every curve `(s, v s)` with `v s ∼ s`. -/
def HasCornerValue (a b : 𝔸) (Z : ℝ × ℝ → 𝔸) (k : 𝔸) : Prop :=
  ∀ v : ℝ → ℝ, Tendsto (fun s => v s / s) (𝓝[>] 0) (𝓝 1) →
    Tendsto (fun s => logExp (-(a + b)) s * Z (s, v s)) (𝓝[>] 0) (𝓝 k)

theorem logExp_add {x y : 𝔸} (hxy : Commute x y) (t : ℝ) :
    logExp (x + y) t = logExp x t * logExp y t := by
  let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [logExp, smul_add]
  exact exp_add_of_commute ((hxy.smul_left _).smul_right _)

/-- Conjugation by `t ^ C` keeps what is of the order of the square root of `t` small. -/
theorem tendsto_logExp_conj_zero (h : IsNilpotentSpace I n) {C : 𝔸} (hC : C ∈ I) {r : ℝ → 𝔸}
    {K : ℝ} (hr : ∀ᶠ t in 𝓝[>] 0, ‖r t‖ ≤ K * Real.sqrt t) :
    Tendsto (fun t => logExp (-C) t * r t * logExp C t) (𝓝[>] 0) (𝓝 0) := by
  set S := ∑ k ∈ Finset.range (n + 1), ‖C ^ k‖
  set c := (1 + 2 * (4 * n : ℕ) : ℝ) ^ (4 * n)
  have hlim : Tendsto (fun t => S ^ 2 * max K 0 * Real.sqrt (c * Real.sqrt t)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul (continuous_const.mul Real.continuous_sqrt).sqrt).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hr, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t hrt ht
  have hlog : (1 + |Real.log t|) ^ (2 * n) * Real.sqrt t ≤ Real.sqrt (c * Real.sqrt t) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← pow_mul, Real.sq_sqrt ht.1.le, show 2 * n * 2 = 4 * n by ring]
    refine (mul_le_mul_of_nonneg_right (one_add_abs_log_pow_le (4 * n) ht.1 ht.2.le) ht.1.le).trans
      (le_of_eq ?_)
    rw [mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.rpow_add_one ht.1.ne']
    norm_num
  have hS := fun z => h.norm_exp_smul_le hC z
  calc ‖logExp (-C) t * r t * logExp C t‖
      ≤ S * (1 + |Real.log t|) ^ n * (max K 0 * Real.sqrt t) * (S * (1 + |Real.log t|) ^ n) := by
        refine norm_mul_le_of_le (norm_mul_le_of_le ?_ ?_) ?_
        · simpa [logExp] using hS (-(Real.log t : ℂ))
        · exact hrt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg t))
        · simpa [logExp] using hS (Real.log t : ℂ)
    _ = S ^ 2 * max K 0 * ((1 + |Real.log t|) ^ (2 * n) * Real.sqrt t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

theorem norm_ofReal_sub_one_inv_le {t : ℝ} (ht : t ≤ 1 / 2) : ‖((t : ℂ) - 1)⁻¹‖ ≤ 2 := by
  rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

theorem norm_div_one_sub_mul_le {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    ‖(x : ℂ) / (1 - t * x)‖ ≤ 2 * x := by
  have hxt : t * x ≤ 1 / 2 := by nlinarith [hx.1, hx.2, ht.1, ht.2]
  rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx.1 (by linarith)),
    div_le_iff₀ (by linarith)]
  nlinarith [hx.1]

namespace IsFiveTermFamily

variable (hf : IsFiveTermFamily I a b c d e) (h : IsNilpotentSpace I n)
  (hZ : IsJointSolutionOn (chartForm a b c d e) Z unitSquare)
include hf h hZ

/-- Divided by `v ^ b`, the solution has a limit at each point of the side `v = 0`, uniformly. -/
theorem exists_sideLimit :
    ∃ (L : ℝ → 𝔸) (K : ℝ), (IsUnit (Z (1 / 2, 1 / 2)) → IsUnit (L (1 / 2))) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) (1 / 2),
        ∃ r : 𝔸, ‖r‖ ≤ K * Real.sqrt v ∧ logExp (-b) v * Z (x, v) = (1 + r) * L x := by
  have hS := hf.sub_add_mem
  have hR : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn (chartRegular e (c - d + e) x) (Ico 0 1) :=
    fun x hx => continuousOn_chartRegular _ _ (Ioo_subset_Icc_self hx)
  have hmem : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, chartRegular e (c - d + e) x t ∈ I :=
    fun x t _ => chartRegular_mem hf.mem_e hS x t
  have hex : ∀ x, ∃ G, x ∈ Ioo (0 : ℝ) 1 →
      IsTangentialSolution b (chartRegular e (c - d + e) x) G 1 := fun x => by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨G, hG⟩ := exists_isTangentialSolution h one_pos hf.mem_b (hR x hx) (hmem x)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun hx' => absurd hx' hx⟩
  choose G hG using hex
  obtain ⟨K, hK⟩ := IsTangentialSolution.exists_norm_sub_one_le h hf.mem_b
    (2 * ‖e‖ + 2 * ‖c - d + e‖)
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨fun x => Ring.inverse (G x (1 / 2)) * Z (x, 1 / 2), K, fun hu => ?_, fun x hx v hv => ?_⟩
  · exact ((hG _ hm).isUnit h hf.mem_b (hR _ hm) (hmem _) hm).ringInverse.mul hu
  have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
  have hZx : IsSolutionOn (poleCoeff b (chartRegular e (c - d + e) x)) (fun t => Z (x, t))
      (Ioo 0 1) := fun t ht => hZ.hasDerivAt_snd ⟨hx, ht⟩
  have heq : Z (x, v) = G x v * (Ring.inverse (G x (1 / 2)) * Z (x, 1 / 2)) := by
    refine hZx.eqOn h.pow_eq_bot ((hG x hx).1.mul_const _)
      (fun t ht => poleCoeff_mem hf.mem_b (hmem x t ht)) isOpen_Ioo isPreconnected_Ioo
      (l := pure (1 / 2 : ℝ)) (mem_pure.2 hm) (tendsto_pure_nhds _ _) ?_ hv1
    convert tendsto_pure_nhds (fun t => G x t * (Ring.inverse (G x (1 / 2)) * Z (x, 1 / 2)))
      (1 / 2 : ℝ) using 2
    rw [← mul_assoc, Ring.mul_inverse_cancel _
      ((hG x hx).isUnit h hf.mem_b (hR x hx) (hmem x) hm), one_mul]
  refine ⟨logExp (-b) v * G x v - 1, hK _ _ 1 v (hR x hx) (hmem x) (hG x hx) hv1 hv1.2.le
    fun u hu => ?_, by rw [heq, add_sub_cancel, mul_assoc]⟩
  have hu2 : u ≤ 1 / 2 := hu.2.trans hv.2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [kzRegular, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_ofReal_sub_one_inv_le hu2) (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((norm_div_one_sub_mul_le (Ioo_subset_Icc_self hx) ⟨hu.1.le, hu2⟩).trans
        (by linarith [hx.2])) (norm_nonneg _)

/-- The limit on a side solves the one-variable equation of that side. -/
theorem exists_sideLimit_eq {L : ℝ → 𝔸} {K : ℝ}
    (hL : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) (1 / 2),
      ∃ r : 𝔸, ‖r‖ ≤ K * Real.sqrt v ∧ logExp (-b) v * Z (x, v) = (1 + r) * L x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (0 : ℝ) 1) (hle : x₁ ≤ x₂) :
    L x₂ = kzBase a c x₂ * (Ring.inverse (kzBase a c x₁) * L x₁) := by
  set S := c - d + e
  set k := Ring.inverse (kzBase a c x₁) * L x₁
  have hP := isTangentialSolution_kzBase h hf.mem_a hf.mem_c
  have hlim : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun v => logExp (-b) v * Z (x, v)) (𝓝[>] 0) (𝓝 (L x)) := fun x hx => by
    have hsmall : Tendsto (fun v => K * Real.sqrt v * ‖L x‖) (𝓝[>] 0) (𝓝 0) :=
      (((continuous_const.mul Real.continuous_sqrt).mul continuous_const).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ hsmall)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
    obtain ⟨r, hr, e⟩ := hL x hx v (Ioo_subset_Ioc_self hv)
    rw [e, add_mul, one_mul, add_sub_cancel_left]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_logConj_le hf.mem_b
  have hsub : Icc x₁ x₂ ⊆ Ioo 0 1 := fun x hx => ⟨hx₁.1.trans_le hx.1, hx.2.trans_lt hx₂.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_poleCoeff_kzRegular a c).mono hsub)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hP.1.continuousOn.mono hsub).mul (continuousOn_const (c := k)))
  set N := max M 0 + C * (2 * ‖S‖) + 1
  have hN : N ≠ 0 := ne_of_gt (by positivity)
  have hbound : ∀ v ∈ Ioc (0 : ℝ) (1 / 2),
      ‖logExp (-b) v * Z (x₂, v) - kzBase a c x₂ * k‖ ≤
        gronwallBound ‖logExp (-b) v * Z (x₁, v) - kzBase a c x₁ * k‖ N
          (C * (2 * ‖S‖) * Real.sqrt v * max B 0) (x₂ - x₁) := fun v hv => by
    have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
    set Δ : ℝ → 𝔸 := fun x => logExp (-b) v * (((v : ℂ) / (1 - x * v)) • S) * logExp b v
    have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => logExp (-b) v * Z (r, v))
        ((poleCoeff a (kzRegular c) x + Δ x) * (logExp (-b) v * Z (x, v))) x := fun x hx => by
      refine ((hZ.hasDerivAt_fst ⟨hx, hv1⟩).const_mul (logExp (-b) v)).congr_deriv ?_
      have hc : Commute (logExp (-b) v) (poleCoeff a (kzRegular c) x) :=
        (((hf.comm_ab.symm.neg_left.smul_left _).exp_left.smul_right _).add_right
          ((hf.comm_bc.neg_left.smul_left _).exp_left.smul_right _))
      have hsplit : chartFlowFst a c S (x, v) =
          poleCoeff a (kzRegular c) x + ((v : ℂ) / (1 - x * v)) • S := by
        simp only [chartFlowFst, poleCoeff, chartRegular, add_assoc]
      rw [hsplit, add_mul, mul_add, ← mul_assoc, hc.eq, mul_assoc, add_mul]
      congr 1
      simp only [Δ, mul_assoc]
      rw [← mul_assoc (logExp b v), logExp_mul_neg, one_mul]
    have hΔ : ∀ x ∈ Ioo (0 : ℝ) 1, ‖Δ x‖ ≤ C * (2 * ‖S‖) * Real.sqrt v := fun x hx => by
      refine (le_of_eq ?_).trans ((hC v hv.1 hv1.2.le (((v : ℂ) / (1 - x * v)) • S)).trans ?_)
      · simp [Δ, logExp]
      have hnorm : ‖((v : ℂ) / (1 - x * v)) • S‖ ≤ 2 * v * ‖S‖ := by
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div,
          Complex.norm_real, Real.norm_eq_abs]
        have : x * v ≤ 1 / 2 := by nlinarith [hx.1, hx.2, hv.1, hv.2]
        rw [abs_of_pos (div_pos hv.1 (by linarith)), div_le_iff₀ (by linarith)]
        nlinarith [hv.1]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC0)
        (Real.rpow_nonneg hv.1.le _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num,
        Real.rpow_add_one hv.1.ne']
      ring_nf
    have hE : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun r => logExp (-b) v * Z (r, v) - kzBase a c r * k)
        ((poleCoeff a (kzRegular c) x + Δ x) * (logExp (-b) v * Z (x, v) - kzBase a c x * k) +
          Δ x * (kzBase a c x * k)) x := fun x hx =>
      ((hder x (hsub hx)).sub ((hP.1 x (hsub hx)).mul_const k)).congr_deriv (by noncomm_ring)
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hE x (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl (fun x hx => ?_)
      x₂ (right_mem_Icc.2 hle)
    have hx' := Ico_subset_Icc_self hx
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) ((norm_mul_le _ _).trans
        (mul_le_mul (hΔ x (hsub hx')) ((hB x hx').trans (le_max_left _ _)) (norm_nonneg _)
          (by positivity))))
    calc ‖poleCoeff a (kzRegular c) x + Δ x‖ ≤ max M 0 + C * (2 * ‖S‖) * 1 :=
          (norm_add_le _ _).trans (add_le_add ((hM x hx').trans (le_max_left _ _))
            ((hΔ x (hsub hx')).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hv1.2.le)
              (by positivity))))
      _ ≤ N := by simp [N]
  have h0 : Tendsto (fun v => gronwallBound ‖logExp (-b) v * Z (x₁, v) - kzBase a c x₁ * k‖ N
      (C * (2 * ‖S‖) * Real.sqrt v * max B 0) (x₂ - x₁)) (𝓝[>] 0) (𝓝 0) := by
    have hinit : Tendsto (fun v => ‖logExp (-b) v * Z (x₁, v) - kzBase a c x₁ * k‖) (𝓝[>] 0)
        (𝓝 0) := by
      simp only [k, ← mul_assoc (kzBase a c x₁),
        Ring.mul_inverse_cancel _ (isUnit_kzBase h hf.mem_a hf.mem_c hx₁), one_mul]
      exact tendsto_iff_norm_sub_tendsto_zero.1 (hlim x₁ hx₁)
    have hsq : Tendsto (fun v => C * (2 * ‖S‖) * Real.sqrt v * max B 0) (𝓝[>] 0) (𝓝 0) :=
      (((continuous_const.mul Real.continuous_sqrt).mul continuous_const).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    simp only [gronwallBound_of_K_ne_0 hN]
    simpa using (hinit.mul_const (Real.exp (N * (x₂ - x₁)))).add
      ((hsq.div_const N).mul_const (Real.exp (N * (x₂ - x₁)) - 1))
  refine tendsto_nhds_unique (hlim x₂ hx₂) (tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
    using hbound v (Ioo_subset_Ioc_self hv)

/-- Along the side `v = 0` the corner constant changes by the associator of the residues. -/
theorem exists_cornerValue :
    ∃ k, (IsUnit (Z (1 / 2, 1 / 2)) → IsUnit k) ∧ HasCornerValue a b Z k ∧
      Tendsto (fun s => logExp (-(b + c)) s * Z (1 - s, s)) (𝓝[>] 0) (𝓝 (phi a c * k)) := by
  obtain ⟨L, K, hLu, hL⟩ := hf.exists_sideLimit h hZ
  set P := kzBase a c
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hPu : ∀ {x}, x ∈ Ioo (0 : ℝ) 1 → IsUnit (P x) := isUnit_kzBase h hf.mem_a hf.mem_c
  set k := Ring.inverse (P (1 / 2)) * L (1 / 2)
  have hLP : ∀ x ∈ Ioo (0 : ℝ) 1, L x = P x * k := fun x hx => by
    rcases le_total (1 / 2) x with hle | hle
    · exact hf.exists_sideLimit_eq h hZ hL hm hx hle
    · simp only [k]
      rw [hf.exists_sideLimit_eq h hZ hL hx hm hle, ← mul_assoc (Ring.inverse (P (1 / 2))),
        Ring.inverse_mul_cancel _ (hPu hm), one_mul, ← mul_assoc,
        Ring.mul_inverse_cancel _ (hPu hx), one_mul]
  refine ⟨k, fun hu => ((hPu hm).ringInverse).mul (hLu hu), fun v hv => ?_, ?_⟩
  · set w := fun s : ℝ => exp (((Real.log s - Real.log (v s) : ℝ) : ℂ) • -b)
    have hw : Tendsto w (𝓝[>] 0) (𝓝 1) := by
      have hlog : Tendsto (fun s => Real.log s - Real.log (v s)) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hv).neg
        rw [Real.log_one, neg_zero] at this
        refine this.congr' ?_
        filter_upwards [hv.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
          eventually_mem_nhdsWithin] with s hs hs0
        have hv0 : 0 < v s := by simpa [mem_Ioi.1 hs0] using (div_pos_iff_of_pos_right hs0).1 hs
        simp [Real.log_div hv0.ne' (mem_Ioi.1 hs0).ne']
      have hcont : Continuous fun r : ℝ => exp ((r : ℂ) • -b) :=
        let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
        exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
      exact (hcont.tendsto' 0 1 (by simp)).comp hlog
    have hev : ∀ᶠ s in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) (1 / 8) ∧ 0 < v s ∧ v s ≤ 4 * s := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num),
        hv.eventually_const_lt (show (0 : ℝ) < 1 by norm_num),
        hv.eventually_lt_const (show (1 : ℝ) < 4 by norm_num)] with s hs h0 h4
      exact ⟨hs, (div_pos_iff_of_pos_right hs.1).1 h0, ((div_lt_iff₀ hs.1).1 h4).le⟩
    have hr : ∀ s, ∃ r : 𝔸, (s ∈ Ioo (0 : ℝ) (1 / 8) ∧ 0 < v s ∧ v s ≤ 4 * s) →
        ‖r‖ ≤ 2 * max K 0 * Real.sqrt s ∧ logExp (-b) (v s) * Z (s, v s) = (1 + r) * L s := by
      intro s
      by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 8) ∧ 0 < v s ∧ v s ≤ 4 * s
      · obtain ⟨r, hr, e⟩ := hL s ⟨hs.1.1, hs.1.2.trans (by norm_num)⟩ (v s)
          ⟨hs.2.1, hs.2.2.trans (by linarith [hs.1.2])⟩
        refine ⟨r, fun _ => ⟨hr.trans ?_, e⟩⟩
        calc K * Real.sqrt (v s) ≤ max K 0 * Real.sqrt (4 * s) :=
              mul_le_mul (le_max_left _ _) (Real.sqrt_le_sqrt hs.2.2) (Real.sqrt_nonneg _)
                (le_max_right _ _)
          _ = _ := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            ring
      · exact ⟨0, fun h' => absurd h' hs⟩
    choose r hr using hr
    have hconj := tendsto_logExp_conj_zero h hf.mem_a (r := r) (hev.mono fun s hs => (hr s hs).1)
    have := hw.mul (((hconj.const_add 1).mul
      (isTangentialSolution_kzBase h hf.mem_a hf.mem_c).2).mul_const k)
    simp only [add_zero, one_mul] at this
    refine this.congr' ?_
    filter_upwards [hev] with s hs
    have hcomm : Commute (logExp (-a) s) (w s) :=
      ((hf.comm_ab.neg_left.neg_right.smul_left _).smul_right _).exp
    have hsplit : w s * logExp (-b) (v s) = logExp (-b) s := by
      rw [logExp, ← exp_smul_add]
      push_cast
      rw [sub_add_cancel]
      rfl
    rw [neg_add, logExp_add hf.comm_ab.neg_left.neg_right, ← hsplit]
    simp only [mul_assoc, (hr s hs).2]
    rw [← mul_assoc (logExp (-a) s) (w s), hcomm.eq, mul_assoc, hLP s ⟨hs.1.1,
      hs.1.2.trans (by norm_num)⟩]
    refine congrArg (w s * ·) ?_
    simp only [add_mul, one_mul, mul_add, mul_assoc]
    rw [← mul_assoc (logExp a s), logExp_mul_neg, one_mul]
  · have hr : ∀ s, ∃ r : 𝔸, s ∈ Ioo (0 : ℝ) (1 / 2) →
        ‖r‖ ≤ K * Real.sqrt s ∧ logExp (-b) s * Z (1 - s, s) = (1 + r) * L (1 - s) := fun s => by
      by_cases hs : s ∈ Ioo (0 : ℝ) (1 / 2)
      · obtain ⟨r, hr⟩ := hL (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ s
          (Ioo_subset_Ioc_self hs)
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h' => absurd h' hs⟩
    choose r hr using hr
    have hev := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)
    have hconj := tendsto_logExp_conj_zero h hf.mem_c (r := r)
      (eventually_of_mem hev fun s hs => (hr s hs).1)
    have hsub : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.sub continuous_id).tendsto' 0 1 (sub_zero 1)).mono_left
          nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun s hs => sub_lt_self _ (mem_Ioi.1 hs)⟩
    have := ((hconj.const_add 1).mul
      ((tendsto_phi h hf.mem_a hf.mem_c).comp hsub)).mul_const k
    simp only [add_zero, one_mul] at this
    refine this.congr' (eventually_of_mem hev fun s hs => ?_)
    dsimp only [Function.comp_apply]
    rw [neg_add_rev, logExp_add hf.comm_bc.symm.neg_left.neg_right]
    simp only [sub_sub_cancel, mul_assoc, (hr s hs).2]
    rw [hLP (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    simp only [add_mul, one_mul, mul_add, mul_assoc]
    rw [← mul_assoc (logExp c s), logExp_mul_neg, one_mul]

end IsFiveTermFamily

/-- In the next chart the corner constant is multiplied by the associator of the side. -/
theorem IsFiveTermFamily.hasCornerValue_next (hf : IsFiveTermFamily I a b c d e)
    (h : IsNilpotentSpace I n) (hZ : IsJointSolutionOn (chartForm a b c d e) Z unitSquare) {k : 𝔸}
    (hk : HasCornerValue a b Z k) :
    HasCornerValue b c (fun p => Z (fiveTermTransition p)) (phi a c * k) := by
  obtain ⟨k₀, -, hk₀, hk₁⟩ := hf.exists_cornerValue h hZ
  have hid : Tendsto (fun s : ℝ => s / s) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs =>
      (div_self (mem_Ioi.1 hs).ne').symm)
  obtain rfl : k₀ = k := tendsto_nhds_unique (hk₀ id hid) (hk id hid)
  obtain ⟨k', -, hk', -⟩ := hf.rotate.exists_cornerValue h hZ.comp_fiveTermTransition
  have hq : Tendsto (fun s : ℝ => s / (1 - s + s ^ 2) / s) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun s : ℝ => (1 - s + s ^ 2)⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    have : Tendsto (fun s : ℝ => (1 - s + s ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine this.congr' (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    field_simp [(mem_Ioi.1 hs).ne']
  have heq : ∀ᶠ s in 𝓝[>] 0, fiveTermTransition (s, s / (1 - s + s ^ 2)) = (1 - s, s) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have h1 : 1 - s + s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have h2 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
    have h3 : 1 - s * (s / (1 - s + s ^ 2)) = (1 - s) / (1 - s + s ^ 2) := by field_simp; ring
    simp only [fiveTermTransition, h3]
    congr 1
    field_simp
    ring
  have h' : k' = phi a c * k₀ :=
    tendsto_nhds_unique (hk' _ hq) (hk₁.congr' (heq.mono fun s hs => by simp only [hs]))
  exact h' ▸ hk'

/-- The five-term relation. -/
theorem IsFiveTermFamily.phi_five_term (hf : IsFiveTermFamily I a b c d e)
    (h : IsNilpotentSpace I n) :
    phi e b * phi d a * phi c e * phi b d * phi a c = 1 := by
  obtain ⟨Z, hZ, hZ₁⟩ := hf.exists_chartSolution h.pow_eq_bot
  obtain ⟨k, hu, hk, -⟩ := hf.exists_cornerValue h hZ
  have hf₁ := hf.rotate
  have hZ₁' := hZ.comp_fiveTermTransition
  have hk₁ := hf.hasCornerValue_next h hZ hk
  have hk₂ := hf₁.hasCornerValue_next h hZ₁' hk₁
  have hk₃ := hf₁.rotate.hasCornerValue_next h hZ₁'.comp_fiveTermTransition hk₂
  have hk₄ := hf₁.rotate.rotate.hasCornerValue_next h
    hZ₁'.comp_fiveTermTransition.comp_fiveTermTransition hk₃
  have hk₅ := hf₁.rotate.rotate.rotate.hasCornerValue_next h
    hZ₁'.comp_fiveTermTransition.comp_fiveTermTransition.comp_fiveTermTransition hk₄
  have hid : Tendsto (fun s : ℝ => s / s) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs =>
      (div_self (mem_Ioi.1 hs).ne').symm)
  have heq := tendsto_nhds_unique (hk id hid) ((hk₅ id hid).congr' (eventually_of_mem
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) fun s hs => by
      simp only [id, fiveTermTransition_iterate_five (p := (s, s)) ⟨hs, hs⟩]))
  refine (hu (by rw [hZ₁]; exact isUnit_one)).mul_right_cancel ?_
  rw [one_mul]
  simpa [mul_assoc] using heq.symm

end Canon.NilpotentODE
