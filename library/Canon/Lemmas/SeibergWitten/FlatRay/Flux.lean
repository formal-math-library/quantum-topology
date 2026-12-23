/-
The flux of a connection through a disc, from the phase of a section.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The flux through a fibre

A section that is nearly parallel away from the centre of a disc, and whose phase winds once round
it, bounds the flux of the connection through the disc.

## Main result

* `SeibergWitten.FlatRay.exists_abs_integral_curvature_le_of_phase`
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField
open scoped ComplexConjugate ContDiff Topology

namespace SeibergWitten.FlatRay

section Flux

variable {ρ a₁ a₂ ξ ψ g : ℂ → ℝ} {U V : Set ℂ} {z : ℂ}

private theorem integral_mul_fderiv_eq (hU : IsOpen U) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (hg : ContDiffOn ℝ 1 g U) (v : ℂ) :
    Integrable (fun z => ψ z * fderiv ℝ g z v) ∧ Integrable (fun z => fderiv ℝ ψ z v * g z) ∧
      ∫ z, ψ z * fderiv ℝ g z v = -∫ z, fderiv ℝ ψ z v * g z := by
  have key {φ f : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U)
      (hf : ContinuousOn f U) : Integrable fun z => φ z * f z :=
    (continuous_of_tsupport fun _ hz => hφ.continuousAt.mul (hf.continuousAt (hU.mem_nhds
      (hφs (tsupport_mul_subset_left hz))))).integrable_of_hasCompactSupport hφc.mul_right
  have h1 := key hψ.continuous hc hs
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply (continuousOn_const (c := v)))
  have h2 := key ((hψ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v)))
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs) hg.continuousOn
  exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1
    (key hψ.continuous hc hs hg.continuousOn) (fun z _ => hψ.differentiable one_ne_zero z)
    fun z hz => (hg.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt one_ne_zero⟩

/-- **The flux of a connection** in terms of a phase that is defined where the cut-off function is
not constant. -/
private theorem integral_flux_eq (hU : IsOpen U) (hV : IsOpen V) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ U) (hsV : tsupport (fderiv ℝ ρ) ⊆ V)
    (h1 : ContDiffOn ℝ 1 a₁ U) (h2 : ContDiffOn ℝ 1 a₂ U) (hξ : ContDiffOn ℝ 1 ξ V) :
    ∫ z, ρ z * (fderiv ℝ a₂ z 1 - fderiv ℝ a₁ z I) =
      ∫ z, (fderiv ℝ ρ z I * (a₁ z + fderiv ℝ ξ z 1) -
        fderiv ℝ ρ z 1 * (a₂ z + fderiv ℝ ξ z I)) := by
  have hρ' : ContDiff ℝ 1 (fderiv ℝ ρ) := (contDiff_infty_iff_fderiv.1 hρ).2.of_le (by simp)
  have hd (v : ℂ) : ContDiff ℝ 1 fun z => fderiv ℝ ρ z v := hρ'.clm_apply contDiff_const
  have hdV (v : ℂ) : tsupport (fun z => fderiv ℝ ρ z v) ⊆ V := by
    have h : Function.support (fun z => fderiv ℝ ρ z v) ⊆ Function.support (fderiv ℝ ρ) :=
      fun z hz h0 => hz (by simp [h0])
    exact (closure_mono h).trans hsV
  have hd' (v w z : ℂ) : fderiv ℝ (fun z => fderiv ℝ ρ z v) z w =
      fderiv ℝ (fderiv ℝ ρ) z w v := by
    have h := (hρ'.differentiable one_ne_zero z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    rw [h.fderiv]
    simp
  obtain ⟨i1, j1, k1⟩ := integral_mul_fderiv_eq hU (hρ.of_le (by simp)) hc hs h2 1
  obtain ⟨i2, j2, k2⟩ := integral_mul_fderiv_eq hU (hρ.of_le (by simp)) hc hs h1 I
  obtain ⟨i3, j3, k3⟩ := integral_mul_fderiv_eq hV (hd I) (hc.fderiv_apply ℝ I) (hdV I) hξ 1
  obtain ⟨i4, j4, k4⟩ := integral_mul_fderiv_eq hV (hd 1) (hc.fderiv_apply ℝ 1) (hdV 1) hξ I
  have k5 : ∫ z, fderiv ℝ (fun z => fderiv ℝ ρ z I) z 1 * ξ z =
      ∫ z, fderiv ℝ (fun z => fderiv ℝ ρ z 1) z I * ξ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hd']
    rw [((contDiff_infty.1 hρ 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 I]
  have e1 : (fun z => fderiv ℝ ρ z I * (a₁ z + fderiv ℝ ξ z 1) -
      fderiv ℝ ρ z 1 * (a₂ z + fderiv ℝ ξ z I)) = fun z => (fderiv ℝ ρ z I * a₁ z -
        fderiv ℝ ρ z 1 * a₂ z) + (fderiv ℝ ρ z I * fderiv ℝ ξ z 1 -
          fderiv ℝ ρ z 1 * fderiv ℝ ξ z I) := by
    funext z
    ring
  have i5 : Integrable fun z => fderiv ℝ ρ z I * a₁ z - fderiv ℝ ρ z 1 * a₂ z := j2.sub j1
  have i6 : Integrable fun z => fderiv ℝ ρ z I * fderiv ℝ ξ z 1 -
    fderiv ℝ ρ z 1 * fderiv ℝ ξ z I := i3.sub i4
  simp only [mul_sub]
  rw [e1, integral_sub i1 i2, integral_add i5 i6, integral_sub j2 j1, integral_sub i3 i4, k1, k2,
    k3, k4, k5]
  ring

/-- The derivative of a phase that winds round a point. -/
private theorem im_fderiv_div {α : ℂ → ℂ} (hα : DifferentiableAt ℝ α z)
    (hξ : DifferentiableAt ℝ ξ z) (hz : z ≠ 0) (h0 : α z ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, α w * ‖w‖ = ‖α w‖ * w * exp (I * ξ w)) (v : ℂ) :
    (fderiv ℝ α z v / α z).im = (v / z).im + fderiv ℝ ξ z v := by
  set e : ℂ → ℂ := fun w => exp (I * ξ w) with he
  have hen (w : ℂ) : conj (e w) * e w = 1 := by
    rw [conj_mul', he]
    simp [mul_comm I, norm_exp_ofReal_mul_I]
  have h1 : (fun w => (α w * conj (w * e w)).im) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h, isOpen_ne.mem_nhds hz] with w hw hw0
    have h2 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
    have h3 : α w * conj (w * e w) = (‖α w‖ * ‖w‖ : ℝ) := by
      refine mul_right_cancel₀ h2 ?_
      rw [mul_right_comm, hw, map_mul]
      push_cast
      linear_combination (‖α w‖ * conj w * w) * hen w + ‖α w‖ * conj_mul' w
    rw [h3, ofReal_im]
  have hed : HasFDerivAt e ((I * e z) • ofRealCLM.comp (fderiv ℝ ξ z)) z := by
    have h2 := ((ofRealCLM.hasFDerivAt.comp z hξ.hasFDerivAt).const_mul I).cexp
    refine h2.congr_fderiv ?_
    ext
    simp [he]
    ring
  have h2 := (hα.hasFDerivAt.mul (conjCLE.hasFDerivAt.comp z ((hasFDerivAt_id z).mul hed)))
  have h3 := congrArg (· v) ((imCLM.hasFDerivAt.comp z h2).fderiv.symm.trans
    (h1.fderiv_eq.trans (fderiv_const_apply _)))
  have h4 : (α z * conj (z * (I * e z * fderiv ℝ ξ z v) + e z * v) +
      conj (z * e z) * fderiv ℝ α z v).im = 0 := h3
  set R : ℂ := α z * conj (z * e z) with hR
  have h5 : R.im = 0 := h1.self_of_nhds
  have h6 : R ≠ 0 := mul_ne_zero h0 ((map_ne_zero _).2 (mul_ne_zero hz (exp_ne_zero _)))
  have h7 : α z * conj (z * (I * e z * fderiv ℝ ξ z v) + e z * v) +
      conj (z * e z) * fderiv ℝ α z v =
        R * (fderiv ℝ α z v / α z - I * fderiv ℝ ξ z v + conj (v / z)) := by
    have hz' : conj z ≠ 0 := (map_ne_zero _).2 hz
    simp only [hR, map_add, map_mul, map_div₀, conj_I, conj_ofReal]
    field_simp
    ring
  have h8 : R.re ≠ 0 := fun h => h6 (Complex.ext h h5)
  rw [h7, mul_im, h5, zero_mul, add_zero] at h4
  have h9 := (mul_eq_zero.1 h4).resolve_left h8
  simp only [add_im, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, conj_im] at h9
  linarith

end Flux

/-- The form that measures how the phase of a section changes over a fibre is bounded where the
section is nearly parallel. -/
private theorem abs_form_add_fderiv_phase_le {B L R : ℝ} {α : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {ξ : ℂ × ℂ → ℝ} {b z : ℂ}
    (hαs : ContDiffOn ℝ ∞ α (ball 0 L ×ˢ ball 0 R))
    (hξ : ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 R | 1 < ‖p.2‖})
    (hα : ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ →
      α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p))
    (hb : (b, z) ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R) (hz : 1 < ‖z‖) (hα0 : α (b, z) ≠ 0)
    (hG : gradientSq A α (b, z) ≤ B * ‖α (b, z)‖ ^ 2) {v : ℂ} (hv : v = 1 ∨ v = I) :
    |A (b, z) (0, v) + fderiv ℝ (fun w => ξ (b, w)) z v| ≤ B + 2 := by
  have hn := ((isOpen_ball.prod isOpen_ball).inter (isOpen_lt continuous_const
    continuous_snd.norm)).mem_nhds (show (b, z) ∈ _ ∩ {p : ℂ × ℂ | 1 < ‖p.2‖} from ⟨hb, hz⟩)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hαd : DifferentiableAt ℝ α (b, z) := (hαs.contDiffAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds hb)).differentiableAt (by simp)
  have hαz := hαd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  have hξz : DifferentiableAt ℝ (fun w => ξ (b, w)) z :=
    ((hξ.contDiffAt hn).differentiableAt (by simp)).comp z (hasFDerivAt_prodMk_right b
      z).differentiableAt
  have h2 := im_fderiv_div (ξ := fun w => ξ (b, w)) hαz.differentiableAt hξz hz0 hα0
    (by
      have h2 : Continuous fun w : ℂ => (b, w) := by fun_prop
      filter_upwards [h2.continuousAt.preimage_mem_nhds hn] with w hw using hα (b, w) hw.1 hw.2) v
  have h3 : (covariantDeriv A α (b, z) (0, v) / α (b, z)).im =
      (v / z).im + (A (b, z) (0, v) + fderiv ℝ (fun w => ξ (b, w)) z v) := by
    have h3 : fderiv ℝ (α ∘ fun w => (b, w)) z v = fderiv ℝ α (b, z) (0, v) := by
      rw [hαz.fderiv]
      simp
    have h4 : covariantDeriv A α (b, z) (0, v) / α (b, z) =
        fderiv ℝ α (b, z) (0, v) / α (b, z) + I * A (b, z) (0, v) := by
      rw [covariantDeriv]
      field_simp
    rw [h3] at h2
    rw [h4, add_im, I_mul_im, ofReal_re]
    linarith [show (fderiv ℝ α (b, z) (0, v) / α (b, z)).im =
      (v / z).im + fderiv ℝ (fun w => ξ (b, w)) z v from h2]
  have hv1 : ‖v‖ = 1 := by
    rcases hv with rfl | rfl <;> simp
  have h4 : ‖covariantDeriv A α (b, z) (0, v)‖ ^ 2 ≤ B * ‖α (b, z)‖ ^ 2 := by
    refine le_trans ?_ hG
    rw [gradientSq, Fin.sum_univ_four]
    rcases hv with rfl | rfl
    · change _ ≤ _ + _ + ‖covariantDeriv A α (b, z) (0, 1)‖ ^ 2 + _
      linarith [sq_nonneg ‖covariantDeriv A α (b, z) (axis 0)‖,
        sq_nonneg ‖covariantDeriv A α (b, z) (axis 1)‖,
        sq_nonneg ‖covariantDeriv A α (b, z) (axis 3)‖]
    · change _ ≤ _ + _ + _ + ‖covariantDeriv A α (b, z) (0, I)‖ ^ 2
      linarith [sq_nonneg ‖covariantDeriv A α (b, z) (axis 0)‖,
        sq_nonneg ‖covariantDeriv A α (b, z) (axis 1)‖,
        sq_nonneg ‖covariantDeriv A α (b, z) (axis 2)‖]
  have h5 : ‖covariantDeriv A α (b, z) (0, v) / α (b, z)‖ ^ 2 ≤ B := by
    have hα1 : 0 < ‖α (b, z)‖ ^ 2 := by positivity
    rwa [norm_div, div_pow, div_le_iff₀ hα1]
  have h6 := abs_le.1 (abs_im_le_norm (covariantDeriv A α (b, z) (0, v) / α (b, z)))
  have h7 := abs_le.1 (abs_im_le_norm (v / z))
  have h8 : ‖v / z‖ ≤ 1 := by
    rw [norm_div, hv1, div_le_one (by linarith)]
    exact hz.le
  have h9 : ‖covariantDeriv A α (b, z) (0, v) / α (b, z)‖ ≤ B + 1 := by
    nlinarith [sq_nonneg (‖covariantDeriv A α (b, z) (0, v) / α (b, z)‖ - 1)]
  rw [abs_le]
  constructor <;> linarith

/-- **The flux through a fibre**, from the phase of a section that is nearly parallel away from the
ray. -/
theorem exists_abs_integral_curvature_le_of_phase {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 (7 / 4)) (h1 : ∀ z ∈ ball (0 : ℂ) (5 / 4), ρ z = 1) (B : ℝ) :
    ∃ C : ℝ, ∀ {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α : ℂ × ℂ → ℂ} {ξ : ℂ × ℂ → ℝ} {L R : ℝ} {b : ℂ},
      15 / 8 < R → ContDiffOn ℝ ∞ A (ball 0 L ×ˢ ball 0 R) →
      ContDiffOn ℝ ∞ α (ball 0 L ×ˢ ball 0 R) →
      ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 R | 1 < ‖p.2‖} →
      (∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) R, 1 < ‖p.2‖ →
        α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p)) → b ∈ ball 0 L →
      (∀ z : ℂ, 9 / 8 ≤ ‖z‖ → ‖z‖ ≤ 15 / 8 → α (b, z) ≠ 0 ∧
        gradientSq A α (b, z) ≤ B * ‖α (b, z)‖ ^ 2) →
      |∫ z, ρ z * MovingField.curvature A 2 3 (b, z)| ≤ C := by
  have hc : HasCompactSupport ρ :=
    (isCompact_closedBall 0 (7 / 4)).of_isClosed_subset (isClosed_tsupport ρ) hs
  obtain ⟨M, hM⟩ := (hρ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hρV {z : ℂ} (hz : z ∈ tsupport (fderiv ℝ ρ)) : 5 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 4 := by
    refine ⟨?_, mem_closedBall_zero_iff.1 (hs (tsupport_fderiv_subset ℝ hz))⟩
    by_contra! h3
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3)] with w hw
    have h4 : ρ =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx using h1 x hx
    rw [h4.fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨2 * (M * (|B| + 2)) * volume.real (closedBall (0 : ℂ) (7 / 4)),
    fun {A α ξ L R b} hR hA hαs hξ hα hb h => ?_⟩
  have hU : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hV : IsOpen {z ∈ ball (0 : ℂ) R | 1 < ‖z‖} :=
    hU.inter (isOpen_lt continuous_const continuous_norm)
  have hsU : tsupport ρ ⊆ ball 0 R := hs.trans (closedBall_subset_ball (by linarith))
  have hAv (v : ℂ) : ContDiffOn ℝ 1 (fun z => A (b, z) (0, v)) (ball 0 R) :=
    ((hA.comp (contDiff_prodMk_right b).contDiffOn fun z hz => ⟨hb, hz⟩).clm_apply
      contDiffOn_const).of_le (by simp)
  have h3 : ∫ z, ρ z * MovingField.curvature A 2 3 (b, z) =
      ∫ z, ρ z * (fderiv ℝ (fun z => A (b, z) (0, I)) z 1 -
        fderiv ℝ (fun z => A (b, z) (0, 1)) z I) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ tsupport ρ
    · have h3 := (((hA.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨hb, hsU hz⟩)).differentiableAt (by simp)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right b z))
      have h4 (v w : ℂ) : fderiv ℝ (fun z => A (b, z) (0, v)) z w =
          fderiv ℝ A (b, z) (0, w) (0, v) := by
        have h5 := h3.clm_apply (hasFDerivAt_const (0, v) z)
        refine (congrArg (· w) h5.fderiv).trans ?_
        simp
      rw [h4, h4]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  rw [h3, integral_flux_eq hU hV hρ hc hsU (fun z hz => ⟨mem_ball_zero_iff.2 (by
    linarith [(hρV hz).2]), by linarith [(hρV hz).1]⟩) (hAv 1) (hAv I)
    (ξ := fun z => ξ (b, z)) ((hξ.comp (contDiff_prodMk_right b).contDiffOn
      fun z hz => ⟨⟨hb, hz.1⟩, hz.2⟩).of_le (by simp)), ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (7 / 4))]
  · refine norm_setIntegral_le_of_norm_le_const
      (isCompact_closedBall _ _).measure_lt_top fun z hz => ?_
    by_cases hz' : z ∈ tsupport (fderiv ℝ ρ)
    · obtain ⟨h4, h5⟩ := hρV hz'
      have h6 := h z (by linarith) (by linarith)
      have h8 {v : ℂ} (hv : v = 1 ∨ v = I) := abs_form_add_fderiv_phase_le hαs hξ hα
        ⟨hb, mem_ball_zero_iff.2 (by linarith)⟩ (by linarith) h6.1
        (h6.2.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _))) hv
      have h9 {v : ℂ} (hv : ‖v‖ = 1) : ‖fderiv ℝ ρ z v‖ ≤ M := by
        simpa [hv] using (fderiv ℝ ρ z).le_of_opNorm_le (hM z) v
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, two_mul]
      exact add_le_add (mul_le_mul (h9 norm_I) (h8 (.inl rfl)) (norm_nonneg _) hM0)
        (mul_le_mul (h9 norm_one) (h8 (.inr rfl)) (norm_nonneg _) hM0)
    · rw [image_eq_zero_of_notMem_tsupport hz']
      simp only [zero_apply, zero_mul, sub_zero, norm_zero]
      positivity
  · intro z hz
    have h4 : fderiv ℝ ρ z = 0 := by
      by_contra h5
      exact hz (hs (support_fderiv_subset ℝ h5))
    simp [h4]

end SeibergWitten.FlatRay
