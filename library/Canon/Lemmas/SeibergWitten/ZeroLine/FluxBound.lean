/-
The flux through the fibres of a line of zeros is bounded by the mixed density.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.FibreBound
import Canon.Lemmas.SeibergWitten.ZeroLine.MixedFlux

/-!
# The flux through the fibres of a line of zeros

For a solution near a line of zeros the flux through a fibre is bounded by the integral of the mixed
density over this fibre. If the integral is not small, this is true because the flux is bounded. If
it is small, then the product of the two parts of the spinor is near `m z̄`, so the second part has
no zeros and the flux is quadratic.

## Main results

* `SeibergWitten.ZeroLine.exists_norm_fibreFlux_le`
-/

open Complex EmbeddedContact Filter MeasureTheory Metric SeibergWitten.PlaneVortex Set
open StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c K δ R : ℝ} {m : ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β l : ℂ × ℂ → ℂ}
  {b z : ℂ} {p : ℂ × ℂ}

/-- The first part of the spinor is bounded below away from the line of zeros. -/
theorem IsAlongZeros.le_norm_fst (h : IsAlongZeros κ c m K δ R w A α β) (hp : p ∈ ball 0 R)
    (hK : K ≤ ‖p.2‖) : √(‖m‖ * K) ≤ 2 * ‖α p‖ := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [(h.le_norm_sq p hp hK).2, norm_nonneg m]

/-- The first part of the spinor has a logarithm away from the line of zeros. -/
theorem IsAlongZeros.exists_log (hm : m ≠ 0) (hK : 0 < K) (h : IsAlongZeros κ c m K δ R w A α β) :
    ∃ l : ℂ × ℂ → ℂ, ContDiffOn ℝ ∞ l {p ∈ ball 0 R | K < ‖p.2‖} ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) R, K < ‖p.2‖ → α p = p.2 * exp (l p) := by
  obtain ⟨ξ, hξ, hα⟩ := h.exists_phase
  obtain ⟨c', hs, -⟩ := h.exists_isSolutionOn
  have h0 {p : ℂ × ℂ} (hp : p ∈ ball 0 R) (hpK : K < ‖p.2‖) : α p ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 := h.le_norm_fst hp hpK.le
    have h2 : 0 < √(‖m‖ * K) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 hm) hK)
    exact ⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (hK.trans hpK)⟩
  refine ⟨fun p => (Real.log ‖α p‖ - Real.log ‖p.2‖ : ℝ) + I * ξ p, fun p hp => ?_,
    fun p hp hpK => ?_⟩
  · obtain ⟨h1, h2⟩ := h0 hp.1 hp.2
    have h3 : ContDiffAt ℝ ∞ (fun p => Real.log ‖α p‖ - Real.log ‖p.2‖) p :=
      (((hs.contDiffOn_first.contDiffAt (isOpen_ball.mem_nhds hp.1)).norm ℝ h1).log
        (norm_ne_zero_iff.2 h1)).sub ((contDiffAt_snd.norm ℝ h2).log (norm_ne_zero_iff.2 h2))
    exact (ofRealCLM.contDiff.contDiffAt.comp p h3).contDiffWithinAt.add
      (contDiffWithinAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt p (hξ p hp)))
  · obtain ⟨h1, h2⟩ := h0 hp hpK
    have h3 := hα p hp hpK
    have h4 : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)
    rw [exp_add, ← ofReal_exp, Real.exp_sub, Real.exp_log (norm_pos_iff.2 h1),
      Real.exp_log (norm_pos_iff.2 h2), ofReal_div]
    field_simp
    linear_combination h3

/-- The curvature over a fibre. -/
theorem two_mul_im_wirtinger_fibreConnection (hA : DifferentiableAt ℝ A (b, z)) :
    2 * (wirtinger (fibreConnection A b) z).im = -connectionCurvature A (b, z) (0, 1) (0, I) := by
  have h1 : HasFDerivAt (fun z => A (b, z)) ((fderiv ℝ A (b, z)).comp
      (ContinuousLinearMap.inr ℝ ℂ ℂ)) z :=
    hA.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  have h2 (u : ℂ × ℂ) := ofRealCLM.hasFDerivAt.comp z (h1.clm_apply (hasFDerivAt_const u z))
  have h3 (v : ℂ) : fderiv ℝ (fibreConnection A b) z v =
      -(fderiv ℝ A (b, z) (0, v) (0, 1) + I * fderiv ℝ A (b, z) (0, v) (0, I)) := by
    refine (congrArg (· v) ((h2 (0, 1)).add ((h2 (0, I)).const_mul I)).neg.fderiv).trans ?_
    simp
  rw [wirtinger, h3, h3, connectionCurvature]
  simp
  ring

/-- Bounds over a fibre. -/
theorem IsAlongZeros.fibre_bounds (h : IsAlongZeros κ c m K δ R w A α β) (hm : m ≠ 0) (hK : 0 < K)
    (hz : (b, z) ∈ ball (0 : ℂ × ℂ) R) {N : ℝ} (hzN : K * (1 + ‖z‖) ≤ N) :
    ‖dbar (fibreConnection A b) (fun z => α (b, z)) z‖ ≤ 2 * N + 1 + 2 / √(‖m‖ * K) ∧
      ‖del (fibreConnection A b) (fun z => α (b, z)) z‖ ≤ 2 * N + 1 + 2 / √(‖m‖ * K) ∧
        ‖β (b, z)‖ ≤ 2 * N + 1 + 2 / √(‖m‖ * K) ∧
          |(wirtinger (fibreConnection A b) z).im| ≤ 2 * N + 1 + 2 / √(‖m‖ * K) ∧
            (K < ‖z‖ → 1 ≤ (2 * N + 1 + 2 / √(‖m‖ * K)) * ‖α (b, z)‖) := by
  obtain ⟨c', hsol, -⟩ := h.exists_isSolutionOn
  have hn := isOpen_ball.mem_nhds hz
  have hmK : 0 < √(‖m‖ * K) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 hm) hK)
  have h0 : 0 < 2 / √(‖m‖ * K) := by positivity
  have hN : 0 ≤ N := le_trans (by positivity) hzN
  obtain ⟨h1, h2⟩ := dbarAlong_fibre (A := A) (hsol.differentiableAt_fst hn)
  have k1 (x : ℂ) : ‖((0, x) : ℂ × ℂ)‖ = ‖x‖ := by simp [Prod.norm_def]
  have k2 := (h.norm_sq_le _ hz).trans hzN
  have k3 (x : ℂ) : ‖covariantDeriv A α (b, z) (0, x)‖ ≤ N * ‖x‖ :=
    (h.norm_covariantDeriv_le _ hz (0, x)).1.trans (by
      rw [k1]
      gcongr)
  have k4 := k3 1
  have k5 := k3 I
  rw [norm_one, mul_one] at k4
  rw [norm_I, mul_one] at k5
  have k7 : I • ((0, 1) : ℂ × ℂ) = (0, I) := by simp
  have k8 := h.abs_curvature_le _ hz (0, 1) (0, I)
  have k9 := two_mul_im_wirtinger_fibreConnection
    ((hsol.contDiffOn_form.contDiffAt hn).differentiableAt (by simp))
  rw [k1, k1, norm_one, norm_I, mul_one, mul_one] at k8
  refine ⟨?_, ?_, ?_, ?_, fun hzK => ?_⟩
  · rw [← h1, dbarAlong, k7]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith
  · rw [← h2, delAlong, k7]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith
  · nlinarith [sq_nonneg (‖β (b, z)‖ - 1), sq_nonneg ‖α (b, z)‖]
  · have k10 := k8.trans hzN
    rw [abs_le] at k10 ⊢
    constructor <;> linarith [k10.1, k10.2]
  · have k10 := h.le_norm_fst hz hzK.le
    have k11 : 1 ≤ 2 / √(‖m‖ * K) * ‖α (b, z)‖ := by
      rw [div_mul_eq_mul_div, one_le_div hmK]
      exact k10
    refine k11.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith

/-- The product of the two parts of the spinor is Lipschitz over a fibre. -/
theorem IsAlongZeros.norm_product_sub_le (h : IsAlongZeros κ c m K δ R w A α β) (hK : 0 < K)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ R) (hb : ‖b‖ < R) {x y : ℂ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖(conj (α (b, x)) * β (b, x) - m * conj x) - (conj (α (b, y)) * β (b, y) - m * conj y)‖ ≤
      (2 * (K * (1 + r)) * (1 + K * (1 + r)) + ‖m‖) * ‖x - y‖ := by
  obtain ⟨c', hs, -⟩ := h.exists_isSolutionOn
  have hbz {z : ℂ} (hz : ‖z‖ < r) : (b, z) ∈ ball (0 : ℂ × ℂ) R :=
    mem_ball_zero_iff.2 (max_lt hb (hz.trans_le hr))
  have hd {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η (ball 0 R)) {z : ℂ} (hz : ‖z‖ < r) :
      HasFDerivAt (fun z => η (b, z))
        ((fderiv ℝ η (b, z)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) z :=
    ((hη.contDiffAt (isOpen_ball.mem_nhds (hbz hz))).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right b z)
  refine (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz =>
    (((conjCLE.hasFDerivAt.comp z (hd hs.contDiffOn_first (mem_ball_zero_iff.1 hz))).mul
      (hd hs.contDiffOn_second (mem_ball_zero_iff.1 hz))).sub
        (conjCLE.hasFDerivAt.const_mul m)).hasFDerivWithinAt) (fun z hz => ?_)
    (mem_ball_zero_iff.2 hy) (mem_ball_zero_iff.2 hx)
  have hz' := mem_ball_zero_iff.1 hz
  have hzN : K * (1 + ‖z‖) ≤ K * (1 + r) := by gcongr
  have h1 := (h.norm_sq_le _ (hbz hz')).trans hzN
  have h2 : ‖α (b, z)‖ ≤ 1 + K * (1 + r) ∧ ‖β (b, z)‖ ≤ 1 + K * (1 + r) := by
    constructor <;> nlinarith [sq_nonneg (‖α (b, z)‖ - 1), sq_nonneg (‖β (b, z)‖ - 1)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h3 := h.norm_covariantDeriv_le _ (hbz hz') (0, v)
  have h4 : ‖((0, v) : ℂ × ℂ)‖ = ‖v‖ := by simp [Prod.norm_def]
  rw [h4] at h3
  have h5 := h3.1.trans (mul_le_mul_of_nonneg_right hzN (norm_nonneg v))
  have h6 := h3.2.trans (mul_le_mul_of_nonneg_right hzN (norm_nonneg v))
  have h7 : ‖conj (covariantDeriv A α (b, z) (0, v)) * β (b, z) +
      conj (α (b, z)) * covariantDeriv A β (b, z) (0, v) - m * conj v‖ ≤
        (2 * (K * (1 + r)) * (1 + K * (1 + r)) + ‖m‖) * ‖v‖ := by
    refine (_root_.norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj]
    have h8 := mul_le_mul h5 h2.2 (norm_nonneg _) (by positivity)
    have h9 := mul_le_mul h2.1 h6 (norm_nonneg _) (by positivity)
    refine (add_le_add (add_le_add h8 h9) le_rfl).trans_eq ?_
    ring
  refine (congrArg norm ?_).trans_le h7
  rw [covariantDeriv, covariantDeriv]
  simp
  ring

/-- **The flux through a fibre** is bounded by the mixed density. -/
theorem exists_norm_fibreFlux_le (hκ : 0 < κ) (hm : m ≠ 0) (hK : 0 < K) {σ : ℂ → ℂ} {s : ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hs : tsupport σ ⊆ closedBall 0 s) (hKs : K < s)
    (hσK : ∀ z ∈ tsupport (fderiv ℝ σ), K < ‖z‖) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ R : ℝ} {w : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β l : ℂ × ℂ → ℂ}, IsAlongZeros κ c m K δ R w A α β →
        s + 1 < R → ContDiffOn ℝ ∞ l {p ∈ ball 0 R | K < ‖p.2‖} →
          (∀ p ∈ ball (0 : ℂ × ℂ) R, K < ‖p.2‖ → α p = p.2 * exp (l p)) → ∀ b : ℂ, ‖b‖ < R →
            ‖fibreFlux m σ (fibreConnection A b) (fun z => α (b, z)) (fun z => β (b, z))
              fun z => l (b, z)‖ ≤ C * ∫ z in ball (0 : ℂ) (s + 1),
                mixedDensity κ (fun q => m * conj q.2) A α β (b, z) := by
  have hc : HasCompactSupport σ :=
    (isCompact_closedBall 0 s).of_isClosed_subset (isClosed_tsupport σ) hs
  obtain ⟨M₁, hM₁⟩ := hσ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := (contDiff_wirtinger hσ).1.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hc).1
  obtain ⟨M₃, hM₃⟩ := (contDiff_wirtinger hσ).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hc).2
  set M : ℝ := max M₁ (max M₂ M₃) with hMdef
  have hM (z : ℂ) : ‖σ z‖ ≤ M ∧ ‖wirtinger σ z‖ ≤ M ∧ ‖wirtingerBar σ z‖ ≤ M :=
    ⟨(hM₁ z).trans (le_max_left _ _), (hM₂ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₃ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  obtain ⟨ε, δ₀, hε, hδ₀, hsnd⟩ := exists_le_norm_snd_of_isAlongZeros (κ := κ) (c := c) hm hK hKs
  have hs0 : 0 < s := hK.trans hKs
  have hmK : 0 < √(‖m‖ * K) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 hm) hK)
  set N₀ : ℝ := K * (1 + (s + 1)) with hN₀
  have hN₀0 : 0 < N₀ := by positivity
  set N : ℝ := 2 * N₀ + 1 + 2 / √(‖m‖ * K) with hN
  set L : ℝ := 2 * N₀ * (1 + N₀) + ‖m‖ with hL
  have hL0 : 0 < L := by positivity
  set t : ℝ := min 1 (ε / (2 * L)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  set v : ℝ := volume.real (ball (0 : ℂ) t) with hv
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos _ _ ht0).ne' measure_ball_lt_top.ne
  set C₁ : ℝ := (M * N ^ 2 + ‖m‖ * s ^ 2 * (M * N + M * N ^ 2 + M / K)) *
    volume.real (closedBall (0 : ℂ) s) with hC₁
  set C₂ : ℝ := (M / δ₀ + 2 * M / (‖m‖ * K)) * (1 + 1 / (2 * κ)) with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ / (2 * κ * (ε / 2) ^ 2 * v) + C₂, by positivity,
    fun {δ R w A α β l} h hsR hl hαl b hb => ?_⟩
  obtain ⟨c', hsol, -⟩ := h.exists_isSolutionOn
  have hbz {z : ℂ} (hz : ‖z‖ ≤ s + 1) : (b, z) ∈ ball (0 : ℂ × ℂ) R :=
    mem_ball_zero_iff.2 (max_lt hb (hz.trans_lt hsR))
  have hfib {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℂ × ℂ → E}
      {S : Set (ℂ × ℂ)} {S' : Set ℂ} (hη : ContDiffOn ℝ ∞ η S) (hS : ∀ z ∈ S', (b, z) ∈ S) :
      ContDiffOn ℝ ∞ (fun z => η (b, z)) S' :=
    hη.comp (contDiffOn_const.prodMk contDiffOn_id) hS
  have hB (z : ℂ) (hz : z ∈ ball (0 : ℂ) (s + 1)) : (b, z) ∈ ball (0 : ℂ × ℂ) R :=
    hbz (mem_ball_zero_iff.1 hz).le
  have hα := hfib hsol.contDiffOn_first hB
  have hβ := hfib hsol.contDiffOn_second hB
  have hA := hfib hsol.contDiffOn_form hB
  have hq : ContDiffOn ℝ ∞ (fibreConnection A b) (ball 0 (s + 1)) :=
    ((ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)).add (contDiffOn_const.mul
      (ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)))).neg
  have hlb : ContDiffOn ℝ ∞ (fun z => l (b, z)) {z ∈ ball (0 : ℂ) (s + 1) | K < ‖z‖} :=
    hfib hl fun z hz => ⟨hB z hz.1, hz.2⟩
  have hE0 (z : ℂ) : 0 ≤ mixedDensity κ (fun q => m * conj q.2) A α β (b, z) := by
    rw [mixedDensity]
    positivity
  have hEi : IntegrableOn (fun z => mixedDensity κ (fun q => m * conj q.2) A α β (b, z))
      (ball 0 (s + 1)) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (s + 1)) ?_).mono_set
      ball_subset_closedBall
    exact (continuousOn_mixedDensity isOpen_ball hsol.contDiffOn_form hsol.contDiffOn_first
      hsol.contDiffOn_second (by fun_prop)).comp (by fun_prop)
        fun z hz => hbz (mem_closedBall_zero_iff.1 hz)
  set E : ℝ := ∫ z in ball (0 : ℂ) (s + 1), mixedDensity κ (fun q => m * conj q.2) A α β (b, z)
  have hE : 0 ≤ E := setIntegral_nonneg measurableSet_ball fun z _ => hE0 z
  have hdel (z : ℂ) (hz : z ∈ ball (0 : ℂ) (s + 1)) := dbarAlong_fibre (A := A)
    (hsol.differentiableAt_fst (isOpen_ball.mem_nhds (hB z hz)))
  have hdel' (z : ℂ) (hz : z ∈ ball (0 : ℂ) (s + 1)) := dbarAlong_fibre (A := A)
    (hsol.differentiableAt_snd (isOpen_ball.mem_nhds (hB z hz)))
  have hsB : closedBall (0 : ℂ) s ⊆ ball 0 (s + 1) := closedBall_subset_ball (by linarith)
  by_cases hP : ∀ z : ℂ, ‖z‖ ≤ s → ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ≤ ε
  · have h1 := hsnd h (by linarith) b hb hP
    have h2 := norm_fibreFlux_le_integral (m := m) hK (lt_add_one s) hσ hs hσK hM hq hα hβ hlb
      (fun z hz => hαl _ (hB z hz)) hm hδ₀ (fun z hz => h1 z (mem_closedBall_zero_iff.1 hz))
      fun z hz hzK => (h.le_norm_sq _ (hB z (hsB hz)) hzK.le).1
    refine h2.trans ?_
    have h3 : ∫ z in closedBall (0 : ℂ) s, (‖del (fibreConnection A b) (fun z => β (b, z)) z‖ ^ 2 +
        ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ^ 2) ≤ (1 + 1 / (2 * κ)) * E := by
      rw [← integral_const_mul]
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
        ((hEi.mono_set hsB).const_mul (1 + 1 / (2 * κ))) ((ae_restrict_iff'
          measurableSet_closedBall).2 (ae_of_all _ fun z hz => ?_))).trans (setIntegral_mono_set
            (hEi.const_mul _) (ae_of_all _ fun z => mul_nonneg (by positivity) (hE0 z))
              hsB.eventuallyLE)
      simp only
      rw [← (hdel' z (hsB hz)).2, mixedDensity]
      have h4 : (1 + 1 / (2 * κ)) * (‖delAlong A β (1, 0) (b, z)‖ ^ 2 +
          ‖delAlong A β (0, 1) (b, z)‖ ^ 2 +
            2 * κ * ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ^ 2) =
          (‖delAlong A β (0, 1) (b, z)‖ ^ 2 + ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ^ 2) +
            (‖delAlong A β (1, 0) (b, z)‖ ^ 2 +
              2 * κ * ‖conj (α (b, z)) * β (b, z) - m * conj z‖ ^ 2 +
                1 / (2 * κ) * (‖delAlong A β (1, 0) (b, z)‖ ^ 2 +
                  ‖delAlong A β (0, 1) (b, z)‖ ^ 2)) := by
        field_simp
        ring
      rw [h4]
      exact le_add_of_nonneg_right (by positivity)
    calc _ ≤ (M / δ₀ + 2 * M / (‖m‖ * K)) * ((1 + 1 / (2 * κ)) * E) := by gcongr
      _ = C₂ * E := by rw [hC₂, mul_assoc]
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
  · push Not at hP
    obtain ⟨z₀, hz₀, hP⟩ := hP
    have h1 : ∀ z ∈ ball z₀ t, z ∈ ball (0 : ℂ) (s + 1) ∧
        2 * κ * (ε / 2) ^ 2 ≤ mixedDensity κ (fun q => m * conj q.2) A α β (b, z) := fun z hz => by
      have k1 : ‖z₀ - z‖ < t := by
        rw [← dist_eq_norm, dist_comm]
        exact hz
      have k2 : ‖z‖ < s + 1 := by
        have := norm_sub_norm_le z z₀
        rw [norm_sub_rev] at this
        linarith [min_le_left 1 (ε / (2 * L))]
      have k3 := h.norm_product_sub_le hK (by positivity : 0 < s + 1) hsR.le hb
        (hz₀.trans_lt (lt_add_one s)) k2
      have k4 : L * ‖z₀ - z‖ ≤ ε / 2 := by
        calc L * ‖z₀ - z‖ ≤ L * (ε / (2 * L)) := by
              gcongr
              exact k1.le.trans (min_le_right _ _)
          _ = ε / 2 := by field_simp
      have k5 : ε / 2 ≤ ‖conj (α (b, z)) * β (b, z) - m * conj z‖ := by
        have := norm_sub_norm_le (conj (α (b, z₀)) * β (b, z₀) - m * conj z₀)
          (conj (α (b, z)) * β (b, z) - m * conj z)
        linarith
      refine ⟨mem_ball_zero_iff.2 k2, ?_⟩
      rw [mixedDensity]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
    have h2 : 2 * κ * (ε / 2) ^ 2 * v ≤ E := by
      have k1 : ball z₀ t ⊆ ball 0 (s + 1) := fun z hz => (h1 z hz).1
      refine le_trans ?_ (setIntegral_mono_set hEi (ae_of_all _ fun z => hE0 z) k1.eventuallyLE)
      rw [hv, ← Measure.addHaar_real_ball_center volume z₀ t]
      exact setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
        (fun z hz => (h1 z hz).2) (hEi.mono_set k1)
    have h3 := norm_fibreFlux_le (m := m) (N := N) hK (lt_add_one s) hσ hs hσK hM hq hα hβ hlb
      (fun z hz => hαl _ (hB z hz)) fun z hz => ?_
    · refine h3.trans ?_
      have h4 : C₁ ≤ C₁ / (2 * κ * (ε / 2) ^ 2 * v) * E := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      exact h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂0) hE)
    · exact h.fibre_bounds hm hK (hB z (hsB hz)) (by
        have := mem_closedBall_zero_iff.1 hz
        rw [hN₀]
        gcongr
        linarith)

end SeibergWitten.ZeroLine
