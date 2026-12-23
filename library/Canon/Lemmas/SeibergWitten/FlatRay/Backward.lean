/-
Solutions of the Seiberg-Witten equations along a ray on which the field points backward.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Forward

/-!
# Solutions along a ray on which the field points backward

Complex conjugation of both factors, together with an exchange of the parts of the spinor, maps
solutions of the Seiberg-Witten equations to solutions for another field. If the field points
backward on a ray, then it points forward in the mirror, and the zeros do not wind round the ray.

## Main results

* `SeibergWitten.FlatRay.isSolutionOn_mirror`: the equations in the mirror.
* `SeibergWitten.FlatRay.exists_isAxisSolution_mirror`: **solutions along the ray.**
* `SeibergWitten.FlatRay.hasPhase_of_mirror`: phases.
-/

open Complex EmbeddedContact MeasureTheory Metric Set SeibergWitten.MovingField
open SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

section Mirror

variable (p x y : ℂ × ℂ)

/-- The two coordinates in the mirror. -/
theorem mirror_apply : mirror p = (conj p.1, conj p.2) := rfl

/-- The mirror of the mirror. -/
theorem mirror_mirror : mirror (mirror p) = p := by simp [mirror_apply]

/-- The mirror does not change lengths. -/
theorem norm_mirror : ‖mirror p‖ = ‖p‖ := by simp [mirror_apply, Prod.norm_def]

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η : ℂ × ℂ → ℂ}

/-- The curvature in the mirror. -/
theorem connectionCurvature_mirror (hA : DifferentiableAt ℝ A (mirror p)) :
    connectionCurvature (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) p x y =
      connectionCurvature A (mirror p) (mirror x) (mirror y) := by
  have h1 := (hA.hasFDerivAt.comp p (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt).clm_comp
    (hasFDerivAt_const (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ) p)
  rw [connectionCurvature, HasFDerivAt.fderiv
    (f := fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) h1, connectionCurvature]
  simp

/-- The curvature is bilinear. -/
theorem connectionCurvature_neg : connectionCurvature A p x (-y) = -connectionCurvature A p x y ∧
    connectionCurvature A p (-x) y = -connectionCurvature A p x y := by
  simp only [connectionCurvature, map_neg, neg_apply]
  constructor <;> ring

/-- The covariant derivative in the mirror. -/
theorem covariantDeriv_mirror (hη : DifferentiableAt ℝ η (mirror p)) :
    covariantDeriv (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ))
      (fun p => η (mirror p)) p x = covariantDeriv A η (mirror p) (mirror x) := by
  have h1 := hη.hasFDerivAt.comp p (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt
  rw [covariantDeriv, HasFDerivAt.fderiv (f := fun p => η (mirror p)) h1, covariantDeriv]
  rfl

end Mirror

variable {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}

/-- **The equations in the mirror.** -/
theorem isSolutionOn_mirror {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} (hU : IsOpen U)
    (h : IsSolutionOn κ c w U A α β) :
    IsSolutionOn κ (fun p => -c (mirror p)) (fun p => -conj (w (mirror p))) (mirror ⁻¹' U)
      (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) (fun p => β (mirror p))
      (fun p => -α (mirror p)) := by
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
      (hf : ContDiffOn ℝ ∞ f U) {p : ℂ × ℂ} (hp : p ∈ mirror ⁻¹' U) :
      DifferentiableAt ℝ f (mirror p) :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
      (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun p => f (mirror p)) (mirror ⁻¹' U) :=
    hf.comp mirror.contDiff.contDiffOn (mapsTo_preimage _ _)
  have e1 : mirror (1, 0) = (1, 0) := by simp [mirror_apply]
  have e2 : mirror (0, 1) = (0, 1) := by simp [mirror_apply]
  have e3 : mirror (I, 0) = -(I, 0) := by simp [mirror_apply]
  have e4 : mirror (0, I) = -(0, I) := by simp [mirror_apply]
  have hn (η : ℂ × ℂ → ℂ) (q x : ℂ × ℂ) : covariantDeriv A η q (-x) = -covariantDeriv A η q x := by
    simp only [covariantDeriv, map_neg, ofReal_neg]
    ring
  have hβ {p : ℂ × ℂ} (hp : p ∈ mirror ⁻¹' U) (x : ℂ × ℂ) :=
    covariantDeriv_mirror (A := A) p x (hd h.contDiffOn_second hp)
  have hα {p : ℂ × ℂ} (hp : p ∈ mirror ⁻¹' U) (x : ℂ × ℂ) :
      covariantDeriv (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ))
        (fun p => -α (mirror p)) p x = -covariantDeriv A α (mirror p) (mirror x) := by
    refine (covariantDeriv_mirror (A := A) (η := fun q => -α q) p x
      (hd h.contDiffOn_first hp).neg).trans ?_
    simp only [covariantDeriv, fderiv_fun_neg, neg_apply]
    ring
  have hI (a b : ℂ) : I • (a, b) = (I * a, I * b) := rfl
  refine ⟨(hm h.contDiffOn_form).clm_comp contDiffOn_const, hm h.contDiffOn_second,
    (hm h.contDiffOn_first).neg, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := h.dbarAlong_snd _ hp
    simp only [dbarAlong, delAlong, hα hp, hβ hp, hI, mul_one, mul_zero, e1, e2, e3, e4, hn] at h1 ⊢
    linear_combination h1
  · have h1 := h.dbarAlong_fst _ hp
    simp only [dbarAlong, delAlong, hα hp, hβ hp, hI, mul_one, mul_zero, e1, e2, e3, e4, hn] at h1 ⊢
    linear_combination -h1
  · have h1 := congrArg conj (h.curvature_eq _ hp)
    simp only [map_add, map_sub, map_mul, conj_ofReal, conj_I, conj_conj, map_ofNat] at h1
    simp only [connectionCurvature_mirror _ _ _ (hd h.contDiffOn_form hp), e1, e2, e3, e4,
      (connectionCurvature_neg _ _ _).1, (connectionCurvature_neg _ _ _).2]
    push_cast
    linear_combination h1
  · have h1 := h.trace_eq _ hp
    simp only [connectionCurvature_mirror _ _ _ (hd h.contDiffOn_form hp), e1, e2, e3, e4,
      (connectionCurvature_neg _ _ _).1, norm_neg]
    linear_combination -h1

section Field

variable (k) (p : ℂ × ℂ)

/-- The component along the first factor of the field in the mirror. -/
theorem rayFst_mirror : rayFst (fun t => -k (-t)) p = -rayFst k (mirror p) := by
  simp [rayFst, mirror_apply]

/-- The component across the first factor of the field in the mirror. -/
theorem raySnd_mirror : raySnd (fun t => -k (-t)) p = -conj (raySnd k (mirror p)) := by
  have h1 : deriv (fun t => -k (-t)) p.1.im = deriv k (-p.1.im) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  simp only [raySnd, mirror_apply, h1, conj_im, conj_re, map_mul, map_sub, conj_conj, conj_ofReal,
    map_neg, map_div₀, conj_I, map_ofNat]
  ring

/-- The length of the field in the mirror. -/
theorem rayLength_mirror : rayLength (fun t => -k (-t)) p = rayLength k (mirror p) := by
  simp [rayLength, rayFst_mirror, raySnd_mirror]

end Field

/-- The profile of the field in the mirror. -/
theorem IsFlatProfile.mirror {δ L : ℝ} (h : IsFlatProfile δ L k) :
    IsFlatProfile δ L fun t => -k (-t) where
  contDiff := (h.contDiff.comp contDiff_neg).neg
  abs_iteratedDeriv_le t ht n hn := by
    rw [iteratedDeriv_fun_neg, iteratedDeriv_comp_neg, abs_neg, smul_eq_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    exact h.abs_iteratedDeriv_le _ (by rwa [abs_neg]) n hn

/-- The direction of the component of the field across the first factor. -/
theorem IsFlatProfile.le_re_raySnd_mul {L : ℝ} (h : IsFlatProfile (1 / 100) L k) {p : ℂ × ℂ}
    (hp : ‖p.1‖ < L) : 99 / 200 * ‖p.2‖ ^ 2 ≤ (I * raySnd k p * p.2).re := by
  have h1 := abs_le.1 (h.abs_iteratedDeriv_le _ ((abs_im_le_norm p.1).trans_lt hp) 1 (by norm_num))
  rw [iteratedDeriv_one] at h1
  have h2 : (I * raySnd k p * p.2).re = 1 / 2 * (‖p.2‖ ^ 2 - deriv k p.1.im * p.2.re ^ 2) := by
    rw [Complex.sq_norm, normSq_apply]
    simp [raySnd]
    ring
  have h3 : p.2.re ^ 2 ≤ ‖p.2‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    linarith [mul_self_nonneg p.2.im, sq p.2.re]
  rw [h2]
  nlinarith [sq_nonneg p.2.re]

/-- The mirror preserves the volume. -/
theorem measurePreserving_mirror : MeasurePreserving mirror :=
  conjLIE.measurePreserving.prod conjLIE.measurePreserving

/-- The lengths of the components of the curvature in the mirror. -/
theorem abs_curvature_mirror (i j : Fin 4) {p : ℂ × ℂ} (hA : DifferentiableAt ℝ A (mirror p)) :
    |MovingField.curvature (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) i j p| =
      |MovingField.curvature A i j (mirror p)| := by
  have h1 (i : Fin 4) : mirror (axis i) = axis i ∨ mirror (axis i) = -axis i := by
    fin_cases i <;> simp [axis, mirror_apply]
  rw [MovingField.curvature, connectionCurvature_mirror _ _ _ hA, MovingField.curvature]
  rcases h1 i with h3 | h3 <;> rcases h1 j with h4 | h4 <;>
    simp [h3, h4, (connectionCurvature_neg _ _ _).1, (connectionCurvature_neg _ _ _).2]

/-- The phase of the second part of the spinor off the ray. -/
private theorem re_phase_pos {a b w z u : ℂ} (h : a * ‖z‖ = ‖a‖ * z * u)
    (h1 : ‖conj a * b - w‖ ≤ ‖z‖ / 16) (h2 : ‖z‖ / 8 ≤ ‖a‖ ^ 2)
    (h3 : 99 / 200 * ‖z‖ ^ 2 ≤ (I * w * z).re) (hz : 1 < ‖z‖) :
    0 < (b * (I * conj u)).re ∧ 0 < (conj (-conj w) * -a * (I * conj u)).re := by
  have ha : 0 < ‖a‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h => ?_
    rw [h] at h2
    linarith
  have hz0 : 0 < ‖z‖ := one_pos.trans hz
  have ha' := ofReal_ne_zero.2 ha.ne'
  have hz' := ofReal_ne_zero.2 hz0.ne'
  have h4 : conj u = ((‖a‖ * ‖z‖)⁻¹ : ℝ) * (conj a * z) := by
    have h4 := congrArg (conj · * z) h
    simp only [map_mul, conj_ofReal] at h4
    push_cast
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero ha' hz')]
    refine mul_right_cancel₀ hz' ?_
    linear_combination -h4 - ‖a‖ * conj u * conj_mul' z
  have h5 : 0 < (‖a‖ * ‖z‖)⁻¹ := by positivity
  constructor
  · have h6 : b * (I * conj u) = ((‖a‖ * ‖z‖)⁻¹ : ℝ) *
        (I * w * z + I * (conj a * b - w) * z) := by
      rw [h4]
      ring
    have h7 := (abs_le.1 (abs_re_le_norm (I * (conj a * b - w) * z))).1
    rw [norm_mul, norm_mul, norm_I, one_mul] at h7
    rw [h6, re_ofReal_mul, add_re]
    refine mul_pos h5 ?_
    nlinarith
  · have h6 : conj (-conj w) * -a * (I * conj u) = ((‖a‖ * ‖z‖)⁻¹ * ‖a‖ ^ 2 : ℝ) * (I * w * z) := by
      rw [h4]
      push_cast
      simp only [map_neg, conj_conj]
      linear_combination (‖a‖ * ‖z‖ : ℂ)⁻¹ * I * w * z * mul_conj' a
    rw [h6, re_ofReal_mul]
    have : 0 < (I * w * z).re := by nlinarith
    positivity

/-- **Solutions near a ray on which the field points backward**: in the mirror it points forward,
and the zeros do not wind round the ray. -/
theorem exists_isAxisSolution_mirror (D M : ℝ) (hM : 1 ≤ M) {k₁ : ℝ} (hk₁ : 0 < k₁) : ∃ D' : ℝ,
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}, 4 ≤ L → 1 ≤ κ →
      IsFlatProfile (1 / 100) (M + L) k → (∀ t, |t| < M + 1 → k t ≤ -k₁) →
      IsAlongRay D L κ (ball 0 M) k A α β → IsAxisSolution 0 D' M κ (fun t => -k (-t))
        (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) (fun p => β (mirror p))
        (fun p => -α (mirror p)) := by
  obtain ⟨C, hC⟩ := exists_setIntegral_le D M hk₁
  obtain ⟨D₁, hD₁⟩ := exists_isVacuumOn_rayVacuum 2 hk₁
  refine ⟨max D₁ C, fun {L κ k A α β} hL hκ hk hk' h => ?_⟩
  have hL0 : 0 < L := by linarith
  have hm : IsFlatProfile (1 / 100) (M + L) fun t => -k (-t) := hk.mirror
  have hp0 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) : |p.1.im| < M :=
    (abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hp.1)
  have hk2 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) : k₁ ≤ -k (-p.1.im) := by
    have := hk' (-p.1.im) (by rw [abs_neg]; linarith [hp0 p hp])
    linarith
  have hv : IsVacuumOn D₁ (ball 0 M ×ˢ ball 0 2) (rayVacuumFst fun t => -k (-t))
      (rayVacuumSnd fun t => -k (-t)) :=
    hD₁ hm.contDiff (isOpen_ball.prod isOpen_ball) fun p hp =>
      ⟨(mem_ball_zero_iff.1 hp.2).le, hk2 p hp, fun n hn =>
        (hm.abs_iteratedDeriv_le _ (by linarith [hp0 p hp]) n hn).trans (by norm_num)⟩
  have hpos (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) :
      0 < rayFst (fun t => -k (-t)) p := hk₁.trans_le (hk2 p hp)
  have hU : mirror ⁻¹' (ball (0 : ℂ) M ×ˢ ball (0 : ℂ) 2) = ball 0 M ×ˢ ball 0 2 := by
    ext p
    simp [mirror_apply]
  have h1 := h.isSolutionOn hL0
  have h2 : IsSolutionOn κ (rayFst fun t => -k (-t)) (raySnd fun t => -k (-t))
      (ball 0 M ×ˢ ball 0 2) (fun p => (A (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ))
      (fun p => β (mirror p)) (fun p => -α (mirror p)) := by
    have h3 := isSolutionOn_mirror (isOpen_ball.prod isOpen_ball) h1
    rwa [hU, ← funext (rayFst_mirror k), ← funext (raySnd_mirror k)] at h3
  refine ⟨isThickSolution_rayVacuum (by linarith) hv h2 hpos fun Q hQ hQU => ?_,
    fun p hp h3 => ?_, ?_⟩
  · have hQ' : IsCompact (mirror ⁻¹' Q) := mirror.toHomeomorph.isCompact_preimage.2 hQ
    obtain ⟨h3, h4⟩ := hC hL hκ hk (fun t ht => (by linarith [hk' t ht] : k₁ ≤ -k t).trans
      (neg_le_abs _)) h _ hQ' ((preimage_mono hQU).trans hU.subset)
    have h5 (g : ℂ × ℂ → ℝ) : ∫ p in Q, g (mirror p) = ∫ p in mirror ⁻¹' Q, g p := by
      rw [← measurePreserving_mirror.setIntegral_preimage_emb
        mirror.toHomeomorph.measurableEmbedding g (mirror ⁻¹' Q), ← preimage_comp]
      congr 2
      ext p
      simp [mirror_mirror]
    rw [← h5] at h3 h4
    refine ⟨le_trans (le_of_eq ?_) h3, le_trans (le_of_eq ?_) h4⟩
    · refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [rayLength_mirror, norm_neg, add_comm (‖β (mirror p)‖ ^ 2)]
    · refine setIntegral_congr_fun hQ.measurableSet fun p hp => ?_
      have h6 : DifferentiableAt ℝ A (mirror p) := (h1.contDiffOn_form.contDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds (hU.superset (hQU hp)))).differentiableAt (by simp)
      simp only [abs_curvature_mirror _ _ h6]
  · have h4 := norm_sq_rayVacuum (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hpos p hp) :
      0 < rayLength (fun t => -k (-t)) p + rayFst (fun t => -k (-t)) p)
    refine hm.le_norm_firstPart_sq (by linarith [mem_ball_zero_iff.1 hp.1]) (by linarith) ?_
      h4.1 h4.2
    have h5 := (h.le_norm_sq hL0 (hU.superset hp) (by simpa [mirror_apply] using h3)).1
    have h6 : conj (β (mirror p)) * -α (mirror p) - raySnd (fun t => -k (-t)) p =
        -conj (conj (α (mirror p)) * β (mirror p) - raySnd k (mirror p)) := by
      rw [raySnd_mirror, map_sub, map_mul, conj_conj]
      ring
    rw [h6, norm_neg, norm_conj]
    simpa [mirror_apply] using h5
  · obtain ⟨ξ, hξ, h3⟩ := h.exists_phase (mem_ball_self (by linarith))
    have hS : {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖} ⊆ ball 0 M ×ˢ ball 0 2 :=
      fun p hp => ⟨ball_subset_ball hM hp.1.1, hp.1.2⟩
    have hSL : MapsTo mirror {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖}
        {p ∈ ball 0 L ×ˢ ball 0 2 | 1 < ‖p.2‖} := fun p hp => by
      have h4 := mem_ball_zero_iff.1 hp.1.1
      have h5 := hp.1.2
      have h6 := hp.2
      simp_all [mirror_apply]
      linarith
    have h4 (p : ℂ × ℂ) (hp : p ∈ {p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 2 | 1 < ‖p.2‖}) :
        0 < (rayPart (fun t => -k (-t)) (fun p => β (mirror p)) (fun p => -α (mirror p)) p *
          conj (p.2 ^ 0 * exp (I * (ξ (mirror p) - Real.pi / 2 : ℝ)))).re := by
      have hq := hSL hp
      have hqU := hU.superset (hS hp)
      have hpp := hpos p (hS hp)
      have h4 := h3 _ hq.1 hq.2
      have h5 := h.le_norm_sq hL0 hqU hq.2.le
      have h6 := hk.le_re_raySnd_mul (p := mirror p) (by linarith [mem_ball_zero_iff.1 hqU.1])
      have h7 : conj (p.2 ^ 0 * exp (I * (ξ (mirror p) - Real.pi / 2 : ℝ))) =
          I * conj (exp (I * ξ (mirror p))) := by
        rw [pow_zero, one_mul, ofReal_sub, mul_sub, exp_sub]
        have h7 : exp (I * (Real.pi / 2 : ℝ)) = I := by
          rw [mul_comm]
          push_cast
          exact exp_pi_div_two_mul_I
        rw [h7, div_I, map_neg, map_mul, conj_I]
        ring
      rw [h7]
      obtain ⟨h8, h9⟩ := re_phase_pos h4 h5.1 h5.2 h6 hq.2
      exact re_rayPart_mul_pos hpp h8 (by rwa [raySnd_mirror])
    obtain ⟨ζ, hζ, h5⟩ := exists_phase_of_re_pos 0
      ((hv.contDiffOn_firstPart h2).mono hS) ((hξ.comp mirror.contDiff.contDiffOn hSL).sub
        contDiffOn_const) (fun p hp => norm_pos_iff.1 (one_pos.trans hp.2)) h4
    exact ⟨ζ, hζ, fun p hp h4 => h5 p ⟨hp, h4⟩⟩

/-- Phases in the mirror. -/
theorem hasPhase_of_mirror {ε R κ l : ℝ} {A : Fin 2 → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    {α β : Fin 2 → ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : HasPhase ε R κ l
      (fun i p => (A i (mirror p)).comp (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ)) (fun i p => β i (mirror p))
        (fun i p => -α i (mirror p)) (mirror p)) : HasPhase ε R κ l A α β p := by
  obtain ⟨g, hg, h1⟩ := h
  have h2 (q : ℂ × ℂ) (hq : q ∈ ball p (R / √(κ * l))) :
      mirror q ∈ ball (mirror p) (R / √(κ * l)) := by
    rwa [mem_ball_iff_norm, ← map_sub, norm_mirror, ← mem_ball_iff_norm]
  refine ⟨fun q => g (mirror q), hg.comp mirror.contDiff.contDiffOn h2, fun q hq => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h1 (mirror q) (h2 q hq)
  simp only [mirror_mirror] at h4 h5
  refine ⟨h3, ?_, h4, fun x => ?_⟩
  · rwa [mul_neg, neg_sub_neg, norm_sub_rev] at h5
  · have h7 := ((hg.contDiffAt (isOpen_ball.mem_nhds (h2 q hq))).differentiableAt
      (by simp)).hasFDerivAt.comp q (mirror : ℂ × ℂ →L[ℝ] ℂ × ℂ).hasFDerivAt
    have h8 : fderiv ℝ (fun q => g (mirror q)) q x = fderiv ℝ g (mirror q) (mirror x) :=
      DFunLike.congr_fun (HasFDerivAt.fderiv (f := fun q => g (mirror q)) h7) x
    have h9 := h6 (mirror x)
    simp only [mirror_mirror, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      norm_mirror] at h9
    rwa [h8]

end SeibergWitten.FlatRay
