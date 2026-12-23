/-
Solutions of the Seiberg-Witten equations along a ray on which the field does not vanish.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.RayPart
import Canon.Lemmas.SeibergWitten.FlatRay.ThickSolution
import Canon.Lemmas.SeibergWitten.MovingField.Parts

/-!
# Solutions along a ray on which the field points forward

A solution that is near a flat ray at each point of a disc is a solution with bounded mass over this
disc, if the field does not vanish there. If the field points forward, the zeros of the part along
the field wind once round the ray.

## Main results

* `SeibergWitten.FlatRay.IsAlongRay.isSolutionOn`: the equations.
* `SeibergWitten.FlatRay.exists_isAxisSolution`: **solutions along the ray.**
-/

open Complex MeasureTheory Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {D L κ M k₁ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {B : Set ℂ}

/-- The equations are local. -/
theorem isSolutionOn_of_forall {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (h : ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧ IsSolutionOn κ c w V A α β) :
    IsSolutionOn κ c w U A α β := by
  choose! V hV hp h using h
  exact ⟨fun p hpU => ((h p hpU).contDiffOn_form.contDiffAt
      ((hV p hpU).mem_nhds (hp p hpU))).contDiffWithinAt,
    fun p hpU => ((h p hpU).contDiffOn_first.contDiffAt
      ((hV p hpU).mem_nhds (hp p hpU))).contDiffWithinAt,
    fun p hpU => ((h p hpU).contDiffOn_second.contDiffAt
      ((hV p hpU).mem_nhds (hp p hpU))).contDiffWithinAt,
    fun p hpU => (h p hpU).dbarAlong_fst p (hp p hpU),
    fun p hpU => (h p hpU).dbarAlong_snd p (hp p hpU),
    fun p hpU => (h p hpU).curvature_eq p (hp p hpU),
    fun p hpU => (h p hpU).trace_eq p (hp p hpU)⟩

/-- The equations at a point of the ray. -/
theorem isSolutionOn_of_zoom_one {U : Set (ℂ × ℂ)} {b : ℂ}
    (h : IsSolutionOn κ (rayFst (zoomProfile b.im 1 k)) (raySnd (zoomProfile b.im 1 k)) U
      (zoomForm b 1 A) (zoomSection b 1 α) (zoomSection b 1 β)) :
    IsSolutionOn κ (rayFst k) (raySnd k) ((fun p => (-b, 0) + p) ⁻¹' U) A α β := by
  have h0 (x : ℂ × ℂ) : (b, (0 : ℂ)) + ((-b, 0) + x) = x := by
    rw [← add_assoc]
    simp
  have h1 := isSolutionOn_zoom h one_pos (-b)
  have h2 : zoomProfile (-b).im 1 (zoomProfile b.im 1 k) = k := by
    funext x
    simp [zoomProfile]
  have h3 : zoomForm (-b) 1 (zoomForm b 1 A) = A := by
    funext x
    simp [zoomForm, h0]
  have h4 (α : ℂ × ℂ → ℂ) : zoomSection (-b) 1 (zoomSection b 1 α) = α := by
    funext x
    simp [zoomSection, h0]
  rw [h2, h3, h4, h4] at h1
  simpa using h1

/-- **The equations** along the ray. -/
theorem IsAlongRay.isSolutionOn (h : IsAlongRay D L κ B k A α β) (hL : 0 < L) :
    IsSolutionOn κ (rayFst k) (raySnd k) (B ×ˢ ball 0 2) A α β :=
  isSolutionOn_of_forall fun p hp => ⟨_, (isOpen_ball.prod isOpen_ball).preimage
    (continuous_const.add continuous_id), by simpa [hL] using hp.2,
      isSolutionOn_of_zoom_one (h p.1 hp.1).isSolutionOn⟩

/-- **The mass** of a solution along a ray on which the field does not vanish. -/
theorem exists_setIntegral_le (D M : ℝ) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ C : ℝ, ∀ {L κ : ℝ}
    {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, 4 ≤ L → 1 ≤ κ →
      IsFlatProfile (1 / 100) (M + L) k → (∀ t, |t| < M + 1 → k₁ ≤ |k t|) →
      IsAlongRay D L κ (ball 0 M) k A α β → ∀ Q, IsCompact Q → Q ⊆ ball 0 M ×ˢ ball 0 2 →
        ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C ∧
          ∫ p in Q, ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ C * κ := by
  obtain ⟨T, hTM, hT, hTc⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall (0 : ℂ) M).totallyBounded.subset ball_subset_closedBall)
    (1 / 2) (by norm_num)
  lift T to Finset ℂ using hT
  let V := volume.real (ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2)
  let C := T.card * (k₁⁻¹ * |D|)
  have hC : 0 ≤ C := by positivity
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨240 * V + 16 * C, fun {L κ k A α β} hL hκ hk hk' h Q hQ hQU => ?_⟩
  have h1 := h.isSolutionOn (by linarith)
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have h2 : ContinuousOn (fun p => |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) Q :=
    ((continuous_rayLength hk.contDiff).continuousOn.sub
      (((h1.contDiffOn_first.continuousOn.mono hQU).norm.pow 2).add
        ((h1.contDiffOn_second.continuousOn.mono hQU).norm.pow 2))).abs
  have h3 : ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C := by
    refine setIntegral_le_card_mul ((continuousOn_const.mul h2).integrableOn_compact hQ)
      (fun p => by positivity) (fun p hp => ?_) fun x hx => ?_
    · obtain ⟨x, hx, h4⟩ := mem_iUnion₂.1 (hTc (hQU hp).1)
      exact ⟨x, hx, ball_subset_closedBall h4⟩
    · have hx0 := hTM hx
      have h4 := h x hx0
      have h5 : IsCompact (Q ∩ closedBall x (1 / 2) ×ˢ univ) :=
        hQ.inter_right (isClosed_closedBall.prod isClosed_univ)
      set Q' := Q ∩ closedBall x (1 / 2) ×ˢ univ
      let g (p : ℂ × ℂ) := κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)
      have hg : IntegrableOn g Q' := (continuousOn_const.mul
        ((continuous_rayLength hk.contDiff).continuousOn.mul
          (h2.mono inter_subset_left))).integrableOn_compact h5
      have h6 : ∫ p in Q', g p ≤ D := by
        have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
        have h6 := (measurePreserving_add_left volume ((x, 0) : ℂ × ℂ)).setIntegral_preimage_emb
          (measurableEmbedding_addLeft _) g Q'
        rw [← h6]
        refine le_trans (le_of_eq ?_) (h4.integral_le 0 (ball_subset_ball (by linarith)) _
          ((Homeomorph.addLeft ((x, 0) : ℂ × ℂ)).isCompact_preimage.2 h5) fun p hp => ?_)
        · refine integral_congr_ae (.of_forall fun p => ?_)
          simp only [g, rayLength_zoomProfile x p one_pos, norm_zoomSection_sq x p one_pos, inv_one,
            one_mul, one_smul]
        · have h7 := (hQU hp.1).2
          have h8 := mem_closedBall_iff_norm.1 hp.2.1
          simp only [Homeomorph.coe_addLeft, Prod.fst_add, Prod.snd_add, zero_add,
            add_sub_cancel_left] at h7 h8
          exact ⟨mem_ball_zero_iff.2 (by linarith), h7⟩
      refine (setIntegral_mono_on (((continuousOn_const.mul (h2.mono
        inter_subset_left))).integrableOn_compact h5) (hg.const_mul k₁⁻¹)
          h5.measurableSet fun p hp => ?_).trans ?_
      · have h7 : k₁ ≤ rayLength k p := by
          refine (hk' p.1.im ((abs_im_le_norm _).trans_lt ?_)).trans (Real.le_sqrt_of_sq_le ?_)
          · linarith [mem_ball_zero_iff.1 (hQU hp.1).1]
          · rw [sq_abs]
            exact le_add_of_nonneg_right (by positivity)
        have h8 : 1 ≤ k₁⁻¹ * rayLength k p := by rwa [inv_mul_eq_div, one_le_div hk₁]
        calc _ ≤ k₁⁻¹ * rayLength k p * (κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) :=
              le_mul_of_one_le_left (by positivity) h8
          _ = _ := by ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h6.trans (le_abs_self D)) (inv_nonneg.2 hk₁.le)
  refine ⟨h3.trans (by linarith), setIntegral_sum_abs_curvature_le hκ hk h1 hQ hQU
    (hQU.trans (prod_mono (ball_subset_ball (by linarith)) subset_rfl)) (fun p hp => ?_) ?_ h3⟩
  · have h4 := (h p.1 (hQU hp).1).sum_sq_le (0, p.2) ⟨by simp; linarith, (hQU hp).2⟩
    simpa [antiSelfDual_zoomForm] using h4
  · exact measureReal_mono hQU (isBounded_ball.prod isBounded_ball).measure_lt_top.ne

/-- A solution with bounded mass for a field that points forward. -/
theorem isThickSolution_rayVacuum {U : Set (ℂ × ℂ)} {C D : ℝ} (hκ : 0 ≤ κ)
    (hv : IsVacuumOn D U (rayVacuumFst k) (rayVacuumSnd k))
    (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β) (hp : ∀ p ∈ U, 0 < rayFst k p)
    (hC : ∀ Q, IsCompact Q → Q ⊆ U →
      ∫ p in Q, κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ C ∧
        ∫ p in Q, ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ C * κ) :
    IsThickSolution (rayVacuumFst k) (rayVacuumSnd k) α β A (max D C) κ U := by
  have h1 {p : ℂ × ℂ} (hpU : p ∈ U) := norm_sq_rayVacuum
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hp p hpU) : 0 < rayLength k p + rayFst k p)
  refine ⟨hv.mono (le_max_left _ _), { h with
    curvature_eq := fun p hpU => (h1 hpU).2 ▸ h.curvature_eq p hpU
    trace_eq := fun p hpU => (h1 hpU).1 ▸ h.trace_eq p hpU }, fun Q hQ hQU => ?_,
    fun Q hQ hQU => ?_⟩
  · refine le_trans (le_of_eq ?_) ((hC Q hQ hQU).1.trans (le_max_right _ _))
    exact setIntegral_congr_fun hQ.measurableSet fun p hpQ => by
      simp only [defect, norm_sq_add_norm_sq_eq_rayLength (h1 (hQU hpQ)).1 (h1 (hQU hpQ)).2]
  · exact (hC Q hQ hQU).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hκ)

/-- A section that is near a given phase has a smooth phase. -/
theorem exists_phase_of_re_pos {S : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} {θ : ℂ × ℂ → ℝ} (m : ℕ)
    (hf : ContDiffOn ℝ ∞ f S) (hθ : ContDiffOn ℝ ∞ θ S) (h0 : ∀ p ∈ S, p.2 ≠ 0)
    (h : ∀ p ∈ S, 0 < (f p * conj (p.2 ^ m * exp (I * θ p))).re) :
    ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ S ∧
      ∀ p ∈ S, f p * ‖p.2‖ ^ m = ‖f p‖ * p.2 ^ m * exp (I * ξ p) := by
  let g (p : ℂ × ℂ) : ℂ := f p * conj (p.2 ^ m * exp (I * θ p))
  have hg : ContDiffOn ℝ ∞ g S := hf.mul (conjCLE.contDiff.comp_contDiffOn
    ((contDiff_snd.pow m).contDiffOn.mul
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn hθ)).cexp))
  have hl : ContDiffOn ℝ ∞ (fun p => log (g p)) S := fun p hp =>
    ContDiffAt.comp_contDiffWithinAt (g := log) p
      ((contDiffAt_log (n := ∞) (Or.inl (h p hp))).restrict_scalars ℝ) (hg p hp)
  refine ⟨fun p => θ p + (log (g p)).im, hθ.add (imCLM.contDiff.comp_contDiffOn hl),
    fun p hp => ?_⟩
  have h1 := norm_mul_exp_arg_mul_I (g p)
  have h2 : ‖exp (I * θ p)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  have h3 : ‖g p‖ = ‖f p‖ * ‖p.2‖ ^ m := by simp [g, h2]
  have h4 : (‖p.2‖ : ℂ) ^ m ≠ 0 := pow_ne_zero m (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 p hp)))
  have h5 : conj (p.2 ^ m * exp (I * θ p)) * (p.2 ^ m * exp (I * θ p)) = (‖p.2‖ ^ m) ^ 2 := by
    rw [conj_mul', norm_mul, h2, mul_one, norm_pow]
    push_cast
    rfl
  refine mul_right_cancel₀ h4 ?_
  change _ = ‖f p‖ * p.2 ^ m * exp (I * (θ p + (log (g p)).im : ℝ)) * ‖p.2‖ ^ m
  rw [log_im]
  rw [h3] at h1
  generalize (g p).arg = ψ at h1
  calc f p * ‖p.2‖ ^ m * ‖p.2‖ ^ m = g p * (p.2 ^ m * exp (I * θ p)) := by
        rw [mul_assoc, mul_assoc, h5, sq]
    _ = _ := by
      rw [← h1, ofReal_add, mul_add, exp_add]
      push_cast
      ring_nf

/-- The square of the spinor off the ray. -/
theorem IsAlongRay.le_norm_sq (h : IsAlongRay D L κ B k A α β) (hL : 0 < L) {p : ℂ × ℂ}
    (hp : p ∈ B ×ˢ ball (0 : ℂ) 2) (h1 : 1 ≤ ‖p.2‖) :
    ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2 := by
  have h2 := (h p.1 hp.1).le_norm_sq (0, p.2) ⟨by simpa using hL, hp.2⟩ h1
  rw [conj_zoomSection_mul _ _ one_pos, norm_zoomSection_sq _ _ one_pos,
    raySnd_zoomProfile _ _ one_ne_zero] at h2
  simpa using h2

/-- The phase of the first part of the spinor off the ray. -/
theorem IsAlongRay.exists_phase (h : IsAlongRay D L κ B k A α β) (h0 : 0 ∈ B) :
    ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 2 | 1 < ‖p.2‖} ∧
      ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2, 1 < ‖p.2‖ →
        α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p) := by
  have h1 : zoomSection 0 1 α = α := by
    funext p
    simp [zoomSection, Prod.mk_zero_zero]
  have h2 := (h 0 h0).exists_phase
  rwa [h1] at h2

/-- The direction of the part along the field. -/
theorem re_rayPart_mul_pos {p : ℂ × ℂ} {u : ℂ} (hp : 0 < rayFst k p) (h : 0 < (α p * u).re)
    (h' : 0 < (conj (raySnd k p) * β p * u).re) : 0 < (rayPart k α β p * u).re := by
  have hr : 0 < √((rayLength k p + rayFst k p) / 2) :=
    Real.sqrt_pos.2 (half_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hp))
  rw [rayPart, firstPart, rayVacuumSnd, rayVacuumFst]
  generalize √((rayLength k p + rayFst k p) / 2) = r at hr
  have hN : 0 < ‖(r : ℂ)‖ ^ 2 + ‖raySnd k p / r‖ ^ 2 := by
    have := norm_pos_iff.2 (ofReal_ne_zero.2 hr.ne')
    positivity
  generalize ‖(r : ℂ)‖ ^ 2 + ‖raySnd k p / r‖ ^ 2 = N at hN
  have h1 : (conj (r : ℂ) * α p + conj (raySnd k p / r) * β p) / (N : ℂ) * u =
      (N⁻¹ : ℝ) * ((r : ℝ) * (α p * u) + (r⁻¹ : ℝ) * (conj (raySnd k p) * β p * u)) := by
    rw [map_div₀, conj_ofReal]
    push_cast
    ring
  rw [h1, re_ofReal_mul, add_re, re_ofReal_mul, re_ofReal_mul]
  positivity

/-- A number near another one has nearly its direction. -/
theorem re_conj_mul_pos {w z : ℂ} (h : ‖z - w‖ < ‖w‖) : 0 < (conj w * z).re := by
  have h1 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h1
  simp only [sub_re, sub_im] at h1
  simp only [mul_re, conj_re, conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- **Solutions near a ray on which the field points forward**: the zeros wind once round the
ray. -/
theorem exists_isAxisSolution (D M : ℝ) (hM : 1 ≤ M) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ D' : ℝ,
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, 4 ≤ L → 1 ≤ κ →
      IsFlatProfile (1 / 100) (M + L) k → (∀ t, |t| < M + 1 → k₁ ≤ k t) →
      IsAlongRay D L κ (ball 0 M) k A α β → IsAxisSolution 1 D' M κ k A α β := by
  obtain ⟨C, hC⟩ := exists_setIntegral_le D M hk₁
  obtain ⟨D₁, hD₁⟩ := exists_isVacuumOn_rayVacuum 2 hk₁
  refine ⟨max D₁ C, fun {L κ k A α β} hL hκ hk hk' h => ?_⟩
  have hL0 : 0 < L := by linarith
  have hp0 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) : |p.1.im| < M :=
    (abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hp.1)
  have hv : IsVacuumOn D₁ (ball 0 M ×ˢ ball 0 2) (rayVacuumFst k) (rayVacuumSnd k) :=
    hD₁ hk.contDiff (isOpen_ball.prod isOpen_ball) fun p hp =>
      ⟨(mem_ball_zero_iff.1 hp.2).le, hk' _ (by linarith [hp0 p hp]), fun n hn =>
        (hk.abs_iteratedDeriv_le _ (by linarith [hp0 p hp]) n hn).trans (by norm_num)⟩
  have hpos (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) : 0 < rayFst k p :=
    hk₁.trans_le (hk' _ (by linarith [hp0 p hp]))
  refine ⟨isThickSolution_rayVacuum (by linarith) hv (h.isSolutionOn hL0) hpos
    (hC hL hκ hk (fun t ht => (hk' t ht).trans (le_abs_self _)) h), fun p hp h1 => ?_, ?_⟩
  · have h2 := norm_sq_rayVacuum (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hpos p hp) :
      0 < rayLength k p + rayFst k p)
    exact hk.le_norm_firstPart_sq (by linarith [mem_ball_zero_iff.1 hp.1]) (by linarith)
      (h.le_norm_sq hL0 hp h1).1 h2.1 h2.2
  · obtain ⟨ξ, hξ, h1⟩ := h.exists_phase (mem_ball_self (by linarith))
    have hS : {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖} ⊆ ball 0 M ×ˢ ball 0 2 :=
      fun p hp => ⟨ball_subset_ball hM hp.1.1, hp.1.2⟩
    have hSL : {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖} ⊆
        {p ∈ ball 0 L ×ˢ ball 0 2 | 1 < ‖p.2‖} :=
      fun p hp => ⟨⟨ball_subset_ball (by linarith) hp.1.1, hp.1.2⟩, hp.2⟩
    have h2 (p : ℂ × ℂ) (hp : p ∈ {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖}) :
        0 < (rayPart k α β p * conj (p.2 ^ 1 * exp (I * ξ p))).re := by
      have h3 := h1 p (hSL hp).1 hp.2
      obtain ⟨h4, h5⟩ := h.le_norm_sq hL0 (hS hp) hp.2.le
      have hp2 : 1 < ‖p.2‖ := hp.2
      have h6 : 0 < ‖α p‖ := by
        refine (norm_nonneg _).lt_of_ne' fun h => ?_
        rw [h] at h5
        linarith
      have h7 : p.2 ^ 1 * exp (I * ξ p) = (‖p.2‖ / ‖α p‖ : ℝ) * α p := by
        have := ofReal_ne_zero.2 h6.ne'
        push_cast
        field_simp
        linear_combination -h3
      have h8 : 0 < ‖p.2‖ / ‖α p‖ := by positivity
      rw [h7, map_mul, conj_ofReal]
      refine re_rayPart_mul_pos (hpos p (hS hp)) ?_ ?_
      · rw [mul_left_comm, re_ofReal_mul, mul_conj', ← ofReal_pow, ofReal_re]
        positivity
      · rw [mul_left_comm, re_ofReal_mul, mul_assoc, mul_comm (β p)]
        refine mul_pos h8 (re_conj_mul_pos (h4.trans_lt ?_))
        have h9 := (hk.norm_raySnd_bounds (p := p) (by
          linarith [mem_ball_zero_iff.1 (hS hp).1])).1
        linarith
    obtain ⟨ζ, hζ, h3⟩ := exists_phase_of_re_pos 1
      ((hv.contDiffOn_firstPart (h.isSolutionOn hL0)).mono hS) (hξ.mono hSL)
      (fun p hp => norm_pos_iff.1 (one_pos.trans hp.2)) h2
    exact ⟨ζ, hζ, fun p hp h4 => h3 p ⟨hp, h4⟩⟩

end SeibergWitten.FlatRay
