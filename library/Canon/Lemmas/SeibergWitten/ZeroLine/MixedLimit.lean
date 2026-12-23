/-
Near a line of zeros solutions of the Seiberg-Witten equations are nearly holomorphic.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.FluxBound

/-!
# Solutions near a line of zeros are nearly holomorphic

Consider solutions of the Seiberg-Witten equations on larger and larger balls around a point of a
line of zeros, for perturbations that tend to the model. The flux identity bounds the integral of
the mixed density over a ball of radius `T` by `C / T` times that over the ball of radius `2 T`, up
to an error that tends to zero. The mixed density grows at most like a power of the radius. So its
integrals over all balls tend to zero.

## Main results

* `SeibergWitten.ZeroLine.exists_setIntegral_mixedDensity_le`: the step from `2 T` to `T`.
* `SeibergWitten.ZeroLine.tendsto_integral_mixedDensity`: the mixed density tends to zero.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c K δ R : ℝ} {m : ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}
  {p : ℂ × ℂ}

/-- Cut-off functions with small derivatives. -/
private theorem exists_cutoff : ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 < T → ∃ χ : ℂ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) T, χ z = 1) ∧
      tsupport χ ⊆ ball 0 (2 * T) ∧ ∀ z, ‖2 * wirtingerBar (fun z => (χ z : ℂ)) z‖ ≤ M / T := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let F : ℂ → ℂ := fun z => f z
  have hF : ContDiff ℝ ∞ F := ofRealCLM.contDiff.comp f.contDiff
  have hFc : HasCompactSupport F := f.hasCompactSupport.comp_left (g := ofReal) ofReal_zero
  obtain ⟨M, hM⟩ := (contDiff_wirtinger hF).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hFc).2
  refine ⟨2 * M, mul_nonneg two_pos.le ((norm_nonneg _).trans (hM 0)), fun T hT =>
    ⟨fun z => f (T⁻¹ • z), f.contDiff.comp (contDiff_const_smul _), fun z => ⟨f.nonneg, f.le_one⟩,
      fun z hz => f.one_of_mem_closedBall ?_, ?_, fun z => ?_⟩⟩
  · rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀ hT]
    exact hz.trans_eq (mul_one T).symm
  · refine (closure_minimal (fun z hz => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith : 3 / 2 * T < 2 * T))
    have h1 : T⁻¹ • z ∈ ball (0 : ℂ) (3 / 2) := by
      rw [← f.support_eq]
      exact hz
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_lt_iff₀ hT] at h1
    rw [mem_closedBall_zero_iff]
    linarith
  · have h1 : wirtingerBar (fun z => (f (T⁻¹ • z) : ℂ)) z =
        (T⁻¹ : ℝ) * wirtingerBar F (T⁻¹ • z) := by
      rw [wirtingerBar, wirtingerBar, fderiv_comp_smul (f := F)]
      simp only [smul_apply, real_smul]
      ring
    rw [h1, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hT.le),
      Complex.norm_ofNat]
    have := hM (T⁻¹ • z)
    rw [div_eq_mul_inv]
    have h2 : 0 < T⁻¹ := inv_pos.2 hT
    nlinarith

/-- A function of `b` that is bounded by integrals over the fibres. -/
theorem norm_integral_mul_le {X F : ℂ → ℂ} {E : ℂ × ℂ → ℝ} {M C r T : ℝ}
    (hE : ContinuousOn E (closedBall 0 T)) (hE0 : ∀ p, 0 ≤ E p) (hX : ∀ b, ‖X b‖ ≤ M)
    (hX0 : ∀ b ∉ ball (0 : ℂ) T, X b = 0) (hC : 0 ≤ C)
    (hF : ∀ b ∈ ball (0 : ℂ) T, ‖F b‖ ≤ C * ∫ z in ball (0 : ℂ) r, E (b, z)) (hr : r ≤ T) :
    ‖∫ b, X b * F b‖ ≤ M * C * ∫ p in ball (0 : ℂ × ℂ) T, E p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hX 0)
  have hEi : IntegrableOn E (ball 0 T) :=
    (hE.integrableOn_compact (isCompact_closedBall 0 T)).mono_set ball_subset_closedBall
  have h1 : ball (0 : ℂ) T ×ˢ ball (0 : ℂ) r ⊆ ball (0 : ℂ × ℂ) T := fun p hp =>
    mem_ball_zero_iff.2 (max_lt (mem_ball_zero_iff.1 hp.1) ((mem_ball_zero_iff.1 hp.2).trans_le hr))
  have h2 : IntegrableOn E (ball (0 : ℂ) T ×ˢ ball (0 : ℂ) r) := hEi.mono_set h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 T) fun b hb => by
    rw [hX0 b hb, zero_mul]]
  have h3 := setIntegral_prod E h2
  have h4 : IntegrableOn (fun b => ∫ z in ball (0 : ℂ) r, E (b, z)) (ball (0 : ℂ) T) := by
    have h5 : Integrable E ((volume.restrict (ball (0 : ℂ) T)).prod
        (volume.restrict (ball (0 : ℂ) r))) := by
      rw [Measure.prod_restrict]
      exact h2
    exact h5.integral_prod_left
  calc _ ≤ ∫ b in ball (0 : ℂ) T, M * C * ∫ z in ball (0 : ℂ) r, E (b, z) := by
        refine norm_integral_le_of_norm_le (h4.const_mul _) ((ae_restrict_iff'
          measurableSet_ball).2 (ae_of_all _ fun b hb => ?_))
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hX b) (hF b hb) (norm_nonneg _) hM
    _ = M * C * ∫ p in ball (0 : ℂ) T ×ˢ ball (0 : ℂ) r, E p := by
        rw [integral_const_mul, ← h3]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hEi (ae_of_all _ hE0) h1.eventuallyLE) (by positivity)

/-- The mixed density is not negative. -/
theorem mixedDensity_nonneg (hκ : 0 ≤ κ) (p : ℂ × ℂ) : 0 ≤ mixedDensity κ w A α β p := by
  rw [mixedDensity]
  positivity

/-- The flux away from the line of zeros. -/
theorem IsAlongZeros.norm_flux_le (h : IsAlongZeros κ c m K δ R w A α β) (hκ : 0 < κ) (hm : m ≠ 0)
    (hK : 0 < K) (hp : p ∈ ball 0 R) (hpK : K ≤ ‖p.2‖) {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) : ‖(x * delAlong A β (1, 0) p + y * delAlong A β (0, 1) p) *
        conj (conj (α p) * β p - m * conj p.2) / α p‖ ≤
      M * (2 / √(‖m‖ * K)) * (1 + 1 / κ) * mixedDensity κ (fun q => m * conj q.2) A α β p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have hmK : 0 < √(‖m‖ * K) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 hm) hK)
  have h1 := h.le_norm_fst hp hpK
  have h2 : 0 < ‖α p‖ := by linarith
  rw [mixedDensity]
  set a : ℝ := ‖delAlong A β (1, 0) p‖
  set e : ℝ := ‖delAlong A β (0, 1) p‖
  set P : ℝ := ‖conj (α p) * β p - m * conj p.2‖ with hP
  rw [norm_div, norm_mul, RCLike.norm_conj, ← hP]
  have h3 : ‖x * delAlong A β (1, 0) p + y * delAlong A β (0, 1) p‖ ≤ M * (a + e) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    gcongr
  have h4 : (a + e) * P ≤ (1 + 1 / κ) * (a ^ 2 + e ^ 2 + 2 * κ * P ^ 2) := by
    have h5 : (1 + 1 / κ) * (a ^ 2 + e ^ 2 + 2 * κ * P ^ 2) =
        a ^ 2 + e ^ 2 + 2 * P ^ 2 + (2 * κ * P ^ 2 + 1 / κ * (a ^ 2 + e ^ 2)) := by
      field_simp
      ring
    rw [h5]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg (a - P), sq_nonneg (e - P), sq_nonneg a, sq_nonneg e]
  have h6 : 1 / ‖α p‖ ≤ 2 / √(‖m‖ * K) := by
    rw [div_le_div_iff₀ h2 hmK]
    linarith
  calc _ ≤ M * (a + e) * P / ‖α p‖ := by gcongr
    _ = M * ((a + e) * P) * (1 / ‖α p‖) := by ring
    _ ≤ M * ((1 + 1 / κ) * (a ^ 2 + e ^ 2 + 2 * κ * P ^ 2)) * (2 / √(‖m‖ * K)) := by gcongr
    _ = _ := by ring

/-- The product of the two parts of the spinor is bounded on balls. -/
theorem IsAlongZeros.norm_product_le (h : IsAlongZeros κ c m K δ R w A α β) {T : ℝ} (hK : 0 ≤ K)
    (hTR : T ≤ R) (hp : p ∈ ball 0 T) :
    ‖conj (α p) * β p - m * conj p.2‖ ≤ K * (1 + T) + ‖m‖ * T := by
  have h1 := h.norm_sq_le p (ball_subset_ball hTR hp)
  have h2 : ‖p.2‖ ≤ T := (norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le
  refine (_root_.norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h3 : ‖α p‖ * ‖β p‖ ≤ K * (1 + T) := by
    have h4 : K * (1 + ‖p.2‖) ≤ K * (1 + T) := by gcongr
    nlinarith [sq_nonneg (‖α p‖ - ‖β p‖), sq_nonneg ‖α p‖, sq_nonneg ‖β p‖]
  gcongr

/-- **The mixed density in a ball** is bounded by that in a larger ball. -/
theorem exists_setIntegral_mixedDensity_le (hκ : 0 < κ) (hm : m ≠ 0) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 4 * K + 1 ≤ T → ∃ C' : ℝ, ∀ {δ R : ℝ} {w : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, IsAlongZeros κ c m K δ R w A α β →
        2 * T < R → ∫ p in ball (0 : ℂ × ℂ) T, mixedDensity κ (fun q => m * conj q.2) A α β p ≤
          C / T * (∫ p in ball (0 : ℂ × ℂ) (2 * T),
            mixedDensity κ (fun q => m * conj q.2) A α β p) + C' * δ := by
  obtain ⟨M, hM0, hM⟩ := exists_cutoff
  obtain ⟨σ, hσ, hσ01, hσ1, hσs, -⟩ := hM (2 * K) (by positivity)
  have hσ' : ContDiff ℝ ∞ fun z => (σ z : ℂ) := ofRealCLM.contDiff.comp hσ
  have hts (f : ℂ → ℝ) : tsupport (fun z => (f z : ℂ)) ⊆ tsupport f :=
    closure_mono fun z hz h => hz (by simp [h])
  have hσc : tsupport (fun z => (σ z : ℂ)) ⊆ closedBall 0 (4 * K) :=
    (hts σ).trans (hσs.trans ((ball_subset_ball (by linarith)).trans ball_subset_closedBall))
  obtain ⟨C₀, hC₀, hflux⟩ := exists_norm_fibreFlux_le (κ := κ) (c := c) hκ hm hK hσ' hσc
    (by linarith) fun z hz => by
      by_contra hzK
      have h1 : z ∈ ball (0 : ℂ) (2 * K) := mem_ball_zero_iff.2 (by linarith)
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
      filter_upwards [isOpen_ball.mem_nhds h1] with y hy
      have h2 : (fun z => (σ z : ℂ)) =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with x hx
        rw [hσ1 x (ball_subset_closedBall hx), ofReal_one]
      rw [h2.fderiv_eq, fderiv_const_apply, Pi.zero_apply]
  have hmK : 0 < √(‖m‖ * K) := Real.sqrt_pos.2 (mul_pos (norm_pos_iff.2 hm) hK)
  refine ⟨M * C₀ + M * (2 / √(‖m‖ * K)) * (1 + 1 / κ), by positivity, fun T hT =>
    ⟨2 * κ * (K * (1 + 2 * T) + ‖m‖ * (2 * T)) * volume.real (ball (0 : ℂ × ℂ) (2 * T)),
      fun {δ R w A α β} h hTR => ?_⟩⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨χ, hχ, hχ01, hχ1, hχs, hχd⟩ := hM T hT0
  have hχ' : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp hχ
  obtain ⟨c', hsol, -⟩ := h.exists_isSolutionOn
  obtain ⟨l, hl, hαl⟩ := h.exists_log hm hK
  have hcs {f : ℂ → ℂ} {r : ℝ} (hf : tsupport f ⊆ closedBall 0 r) : HasCompactSupport f :=
    (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_tsupport f) hf
  have hχc := hcs (((hts χ).trans hχs).trans ball_subset_closedBall)
  have hR : ball (0 : ℂ) (2 * T) ⊆ ball 0 R := ball_subset_ball hTR.le
  have key := hsol.integral_mixedDensity_eq (m := m) h.contDiffOn_field hK hl hαl hχ' hχ' hσ'
    hχc hχc (hcs hσc) (((hts χ).trans hχs).trans hR) (((hts χ).trans hχs).trans hR)
    (hσc.trans (closedBall_subset_ball (by linarith))) (by linarith : K < 2 * K)
    (fun z hz => by
      rw [hχ1 z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz)),
        ofReal_one])
    fun z hz => by rw [hσ1 z (ball_subset_closedBall hz), ofReal_one]
  set E : ℂ × ℂ → ℝ := mixedDensity κ (fun q => m * conj q.2) A α β with hE
  have hE0 : ∀ p, 0 ≤ E p := mixedDensity_nonneg hκ.le
  have hB : ball (0 : ℂ × ℂ) (2 * T) ⊆ ball 0 R := ball_subset_ball hTR.le
  have hEc : ContinuousOn E (ball 0 R) := continuousOn_mixedDensity isOpen_ball
    hsol.contDiffOn_form hsol.contDiffOn_first hsol.contDiffOn_second (by fun_prop)
  have hEc' : ContinuousOn E (closedBall 0 (2 * T)) := hEc.mono (closedBall_subset_ball hTR)
  have hEi : IntegrableOn E (ball 0 (2 * T)) :=
    (hEc'.integrableOn_compact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h.norm_sub_le 0 (mem_ball_self (by linarith)))
  have hχ0 (z : ℂ) (hz : z ∉ ball (0 : ℂ) (2 * T)) : χ z = 0 ∧
      wirtingerBar (fun z => (χ z : ℂ)) z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hχs h),
      (wirtinger_of_notMem_tsupport fun h => hz (hχs (hts χ h))).2⟩
  have hχ2 (z : ℂ) (hz : z ∈ ball (0 : ℂ) T) : wirtingerBar (fun z => (χ z : ℂ)) z = 0 := by
    have k1 : (fun z => (χ z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      rw [hχ1 x (ball_subset_closedBall hx), ofReal_one]
    rw [(wirtinger_congr k1).2]
    simp [wirtingerBar]
  have hout (p : ℂ × ℂ) (hp : p ∉ ball (0 : ℂ × ℂ) (2 * T)) :
      p.1 ∉ ball (0 : ℂ) (2 * T) ∨ p.2 ∉ ball (0 : ℂ) (2 * T) := by
    rwa [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, not_and_or, ← mem_ball_zero_iff,
      ← mem_ball_zero_iff] at hp
  -- the integral over the small ball
  have b0 : ∫ p in ball (0 : ℂ × ℂ) T, E p ≤ ‖∫ p : ℂ × ℂ, (χ p.1 : ℂ) * χ p.2 * (E p : ℂ)‖ := by
    have k1 : Continuous fun p : ℂ × ℂ => χ p.1 * χ p.2 :=
      (hχ.continuous.comp continuous_fst).mul (hχ.continuous.comp continuous_snd)
    have k2 : Integrable fun p : ℂ × ℂ => χ p.1 * χ p.2 * E p := by
      refine (integrableOn_iff_integrable_of_support_subset (s := ball 0 (2 * T)) fun p hp => ?_).1
        (((k1.continuousOn.mul hEc').integrableOn_compact (isCompact_closedBall 0 _)).mono_set
          ball_subset_closedBall)
      by_contra hp'
      refine hp ?_
      rcases hout p hp' with h1 | h1 <;> simp [(hχ0 _ h1).1]
    have k3 : ∫ p : ℂ × ℂ, (χ p.1 : ℂ) * χ p.2 * (E p : ℂ) =
        ((∫ p : ℂ × ℂ, χ p.1 * χ p.2 * E p : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [ofReal_mul]
    rw [k3, norm_real]
    refine le_trans (le_of_eq ?_) ((setIntegral_le_integral (s := ball 0 T) k2 (ae_of_all _ fun p =>
      mul_nonneg (mul_nonneg (hχ01 _).1 (hχ01 _).1) (hE0 p))).trans (le_abs_self _))
    refine setIntegral_congr_fun measurableSet_ball fun p hp => ?_
    have k4 := mem_ball_zero_iff.1 hp
    rw [hχ1 p.1 (mem_closedBall_zero_iff.2 ((norm_fst_le p).trans k4.le)),
      hχ1 p.2 (mem_closedBall_zero_iff.2 ((norm_snd_le p).trans k4.le)), one_mul, one_mul]
  have b1 := norm_integral_mul_le hEc' hE0 hχd (fun b hb => by rw [(hχ0 b hb).2, mul_zero]) hC₀
    (fun b hb => hflux h (by linarith) hl hαl b (mem_ball_zero_iff.1 (hR hb)))
    (by linarith : 4 * K + 1 ≤ 2 * T)
  have b2 : ‖∫ p : ℂ × ℂ, (2 * wirtingerBar (fun z => (χ z : ℂ)) p.1 * (χ p.2 - σ p.2) *
      delAlong A β (1, 0) p + χ p.1 * (2 * wirtingerBar (fun z => (χ z : ℂ)) p.2) *
        delAlong A β (0, 1) p) * conj (conj (α p) * β p - m * conj p.2) / α p‖ ≤
      M / T * (2 / √(‖m‖ * K)) * (1 + 1 / κ) * ∫ p in ball (0 : ℂ × ℂ) (2 * T), E p := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 (2 * T)) fun p hp => ?_,
      ← integral_const_mul]
    · refine norm_integral_le_of_norm_le (hEi.const_mul _) ((ae_restrict_iff'
        measurableSet_ball).2 (ae_of_all _ fun p hp => ?_))
      rcases lt_or_ge ‖p.2‖ K with hpK | hpK
      · rw [hχ2 p.2 (mem_ball_zero_iff.2 (by linarith)),
          hχ1 p.2 (mem_closedBall_zero_iff.2 (by linarith)),
          hσ1 p.2 (mem_closedBall_zero_iff.2 (by linarith)), sub_self, mul_zero, mul_zero, mul_zero,
          zero_mul, zero_mul, add_zero, zero_mul, zero_div, norm_zero]
        exact mul_nonneg (by positivity) (hE0 p)
      · refine h.norm_flux_le hκ hm hK (hB hp) hpK ?_ ?_
        · rw [norm_mul, ← ofReal_sub, norm_real]
          refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hχd _)
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(hχ01 p.2).1, (hχ01 p.2).2, (hσ01 p.2).1, (hσ01 p.2).2]
        · rw [norm_mul, norm_real, Real.norm_of_nonneg (hχ01 _).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2).trans (hχd _)
    · rcases hout p hp with h1 | h1
      · simp [(hχ0 _ h1).1, (hχ0 _ h1).2]
      · have h2 : σ p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h2 =>
          h1 (ball_subset_ball (by linarith) (hσs h2))
        simp [(hχ0 _ h1).1, (hχ0 _ h1).2, h2]
  have b3 : ‖∫ p : ℂ × ℂ, (χ p.1 : ℂ) * χ p.2 * (2 * κ * (m * conj p.2 - w p) *
      conj (conj (α p) * β p - m * conj p.2))‖ ≤
        2 * κ * δ * (K * (1 + 2 * T) + ‖m‖ * (2 * T)) * volume.real (ball (0 : ℂ × ℂ) (2 * T)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 (2 * T)) fun p hp => ?_]
    · refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun p hp => ?_
      have k1 := h.norm_sub_le p (hB hp)
      have k2 := h.norm_product_le hK.le hTR.le hp
      have k3 : ‖(χ p.1 : ℂ) * χ p.2‖ ≤ 1 := by
        rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (hχ01 _).1,
          Real.norm_of_nonneg (hχ01 _).1]
        exact mul_le_one₀ (hχ01 _).2 (hχ01 _).1 (hχ01 _).2
      rw [norm_mul, norm_mul (2 * κ * (m * conj p.2 - w p) : ℂ), norm_mul (2 * κ : ℂ), norm_sub_rev,
        RCLike.norm_conj, norm_mul (2 : ℂ), norm_real, Real.norm_of_nonneg hκ.le,
        Complex.norm_ofNat]
      refine (mul_le_of_le_one_left (by positivity) k3).trans ?_
      gcongr
    · rcases hout p hp with h1 | h1 <;> simp [(hχ0 _ h1).1]
  refine b0.trans ?_
  rw [key]
  refine (_root_.norm_sub_le _ _).trans ((add_le_add ((_root_.norm_sub_le _ _).trans
    (add_le_add (norm_neg _).le le_rfl)) le_rfl).trans ?_)
  refine (add_le_add (add_le_add b1 b2) b3).trans_eq ?_
  field_simp

/-- The mixed density in a ball grows at most like a power of the radius. -/
theorem exists_setIntegral_mixedDensity_le_pow (hκ : 0 < κ) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ},
      IsAlongZeros κ c m K δ R w A α β → 1 ≤ T → T ≤ R →
        ∫ p in ball (0 : ℂ × ℂ) T, mixedDensity κ (fun q => m * conj q.2) A α β p ≤ C * T ^ 6 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨(32 * K ^ 2 + 2 * κ * (2 * K + ‖m‖) ^ 2) * volume.real (ball (0 : ℂ × ℂ) 1),
    by positivity, fun {T δ R w A α β} h hT hTR => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 : ∀ p ∈ ball (0 : ℂ × ℂ) T, ‖mixedDensity κ (fun q => m * conj q.2) A α β p‖ ≤
      (32 * K ^ 2 + 2 * κ * (2 * K + ‖m‖) ^ 2) * T ^ 2 := fun p hp => by
    have k1 := h.norm_product_le hK.le hTR hp
    have k2 : ‖p.2‖ ≤ T := (norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le
    have k3 : K * (1 + ‖p.2‖) ≤ 2 * K * T := by nlinarith
    have k4 (x : ℂ × ℂ) (hx : ‖x‖ = 1) (hx' : ‖I • x‖ = 1) :
        ‖delAlong A β x p‖ ≤ 4 * K * T := by
      have k5 := (h.norm_covariantDeriv_le p (ball_subset_ball hTR hp) x).2
      have k6 := (h.norm_covariantDeriv_le p (ball_subset_ball hTR hp) (I • x)).2
      rw [hx, mul_one] at k5
      rw [hx', mul_one] at k6
      refine (_root_.norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      linarith
    have k7 := k4 (1, 0) (by simp [Prod.norm_def]) (by simp [Prod.norm_def])
    have k8 := k4 (0, 1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def])
    have k9 : K * (1 + T) + ‖m‖ * T ≤ (2 * K + ‖m‖) * T := by nlinarith
    rw [Real.norm_of_nonneg (mixedDensity_nonneg hκ.le p), mixedDensity]
    calc _ ≤ (4 * K * T) ^ 2 + (4 * K * T) ^ 2 + 2 * κ * ((2 * K + ‖m‖) * T) ^ 2 := by
          gcongr
          exact k1.trans k9
      _ = _ := by ring
  have h2 : volume.real (ball (0 : ℂ × ℂ) T) = T ^ 4 * volume.real (ball (0 : ℂ × ℂ) 1) := by
    rw [measureReal_def, Measure.addHaar_ball _ _ hT0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_prod, Complex.finrank_real_complex]
    rfl
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (μ := volume)
    measure_ball_lt_top h1).trans_eq ?_)
  rw [h2]
  ring

section Limits

variable {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {α β : ℕ → ℂ × ℂ → ℂ} (hκ : 0 < κ) (hm : m ≠ 0) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0))
  (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsAlongZeros κ c m K (δ n) (R n) (w n) (A n) (α n) (β n))

include hκ hm hK hδ hR h

/-- The mixed density in large balls is small: doubling the radius again and again. -/
theorem exists_eventually_setIntegral_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T, 4 * K + 1 ≤ T →
    ∀ᶠ n in atTop, ∫ p in ball (0 : ℂ × ℂ) T,
      mixedDensity κ (fun q => m * conj q.2) (A n) (α n) (β n) p ≤ C * (T ^ 6 / T ^ j) := by
  induction j with
  | zero =>
    obtain ⟨C, hC, hC'⟩ := exists_setIntegral_mixedDensity_le_pow (c := c) (m := m) hκ hK
    refine ⟨C, hC, fun T hT => ?_⟩
    filter_upwards [hR.eventually_ge_atTop T] with n hn
    rw [pow_zero, div_one]
    exact hC' (h n) (by linarith) hn
  | succ j ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C₁, hC₁, h1⟩ := exists_setIntegral_mixedDensity_le (c := c) hκ hm hK
    refine ⟨64 * C₁ * C + 1, by positivity, fun T hT => ?_⟩
    obtain ⟨C', h2⟩ := h1 T hT
    have hT0 : 0 < T := by linarith
    have h3 : Tendsto (fun n => C' * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul C'
    filter_upwards [ih (2 * T) (by linarith), hR.eventually_gt_atTop (2 * T),
      h3.eventually_le_const (by positivity : 0 < T ^ 6 / T ^ (j + 1))] with n h4 h5 h6
    refine (h2 (h n) h5).trans ?_
    have h7 : (2 * T) ^ 6 / (2 * T) ^ j ≤ 64 * (T ^ 6 / T ^ j) := by
      rw [mul_pow, mul_pow, mul_div_mul_comm]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      linarith
    calc _ ≤ C₁ / T * (C * (64 * (T ^ 6 / T ^ j))) + T ^ 6 / T ^ (j + 1) := by
          gcongr
          exact h4.trans (by gcongr)
      _ = _ := by
        field_simp
        ring

/-- **Near a line of zeros** solutions are nearly holomorphic. -/
theorem tendsto_integral_mixedDensity (B : ℝ) : Tendsto
    (fun n => ∫ p in ball 0 B, mixedDensity κ (w n) (A n) (α n) (β n) p) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := exists_eventually_setIntegral_le hκ hm hK hδ hR h 7
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (setIntegral_nonneg measurableSet_ball fun p _ => mixedDensity_nonneg hκ.le p), fun ε hε => ?_⟩
  set T : ℝ := max (max B (4 * K + 1)) (4 * C / ε) with hT
  have hTB : B ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTK : 4 * K + 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : 0 < T := by linarith
  have h2 : C * (T ^ 6 / T ^ 7) ≤ ε / 4 := by
    have h3 : 4 * C / ε ≤ T := le_max_right _ _
    rw [div_le_iff₀ hε] at h3
    have h4 : C * (T ^ 6 / T ^ 7) = C / T := by
      field_simp
    rw [h4, div_le_iff₀ hT0]
    linarith
  have h3 : Tendsto (fun n => 4 * κ * δ n ^ 2 * volume.real (ball (0 : ℂ × ℂ) B)) atTop (𝓝 0) := by
    simpa using ((hδ.pow 2).const_mul (4 * κ)).mul_const (volume.real (ball (0 : ℂ × ℂ) B))
  filter_upwards [h1 T hTK, hR.eventually_gt_atTop T,
    h3.eventually_lt_const (by positivity : 0 < ε / 2)] with n h4 h5 h6
  obtain ⟨c', hsol, -⟩ := (h n).exists_isSolutionOn
  have h7 : IntegrableOn (mixedDensity κ (fun q => m * conj q.2) (A n) (α n) (β n)) (ball 0 T) :=
    (((continuousOn_mixedDensity isOpen_ball hsol.contDiffOn_form hsol.contDiffOn_first
      hsol.contDiffOn_second (by fun_prop)).mono (closedBall_subset_ball h5)).integrableOn_compact
        (isCompact_closedBall 0 T)).mono_set ball_subset_closedBall
  have h8 : ball (0 : ℂ × ℂ) B ⊆ ball 0 T := ball_subset_ball hTB
  have h9 : IntegrableOn (fun _ => 4 * κ * δ n ^ 2) (ball (0 : ℂ × ℂ) B) :=
    integrableOn_const measure_ball_lt_top.ne
  calc ∫ p in ball 0 B, mixedDensity κ (w n) (A n) (α n) (β n) p ≤ ∫ p in ball 0 B,
        (2 * mixedDensity κ (fun q => m * conj q.2) (A n) (α n) (β n) p + 4 * κ * δ n ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => mixedDensity_nonneg hκ.le p)
          (((h7.mono_set h8).const_mul 2).add h9) ((ae_restrict_iff' measurableSet_ball).2
            (ae_of_all _ fun p hp => ?_))
        have k1 := (h n).norm_sub_le p (ball_subset_ball h5.le (h8 hp))
        have k2 : ‖conj (α n p) * β n p - w n p‖ ≤
            ‖conj (α n p) * β n p - m * conj p.2‖ + δ n := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ (m * conj p.2) _).trans ?_
          rw [norm_sub_rev (m * conj p.2)]
          gcongr
        have k3 : ‖conj (α n p) * β n p - w n p‖ ^ 2 ≤
            2 * ‖conj (α n p) * β n p - m * conj p.2‖ ^ 2 + 2 * δ n ^ 2 := by
          have k4 := pow_le_pow_left₀ (norm_nonneg _) k2 2
          nlinarith [sq_nonneg (‖conj (α n p) * β n p - m * conj p.2‖ - δ n)]
        simp only [mixedDensity]
        nlinarith [mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ 2 * κ),
          sq_nonneg ‖delAlong (A n) (β n) (1, 0) p‖, sq_nonneg ‖delAlong (A n) (β n) (0, 1) p‖]
    _ = 2 * (∫ p in ball 0 B, mixedDensity κ (fun q => m * conj q.2) (A n) (α n) (β n) p) +
        4 * κ * δ n ^ 2 * volume.real (ball (0 : ℂ × ℂ) B) := by
        rw [integral_add ((h7.mono_set h8).const_mul 2) h9, integral_const_mul, setIntegral_const,
          smul_eq_mul, mul_comm (volume.real _)]
    _ < ε := by
        have k1 := setIntegral_mono_set h7 (ae_of_all _ fun p => mixedDensity_nonneg hκ.le p)
          h8.eventuallyLE
        linarith

end Limits

end SeibergWitten.ZeroLine
