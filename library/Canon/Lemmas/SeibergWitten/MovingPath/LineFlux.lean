/-
The flux of the curvature of a solution through a one-form is bounded at all times.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.SeibergWitten.MovingPath.FluxMass
import Canon.Lemmas.SeibergWitten.MovingPath.LineVacuum
import Canon.Lemmas.SeibergWitten.MovingPath.SteadyFlux

/-!
# The flux through a one-form at all times

The flux of the curvature of a solution through a one-form changes only by what happens where the
form is not closed. If the field does not move there, the mass is bounded, and there are no zeros
early and late, then the flux is bounded at all times as soon as it is at one early time.

## Main result

* `SeibergWitten.MovingPath.exists_flux_over`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (HasBoundedDerivs)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {O L : Set Y} {σ : ℝ → Y → ℍ[ℝ]} {η : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir in
/-- **The derivative of the flux** in the time. -/
private theorem hasDerivAt_flux (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    {a : ℝ → Y → Fin 3 → ℝ} (ha : IsSmoothFunctionFamily a) (t : ℝ) :
    HasDerivAt (fun t => ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a t) y ∂frameVolume e)
      (∫ y, ∑ k, frameCurl he (fun i y => η y i) k y * deriv (fun s => a s y k) t
        ∂frameVolume e) t := by
  have hc := contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hη)
  have hak := isSmoothFunctionFamily_apply ha
  let F : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, a p.1 p.2 k * frameCurl he (fun i y => η y i) k p.2,
    continuous_finsetSum _ fun k _ => (hak k).continuous.mul
      ((hc k).continuous.comp continuous_snd)⟩
  let F' : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, frameCurl he (fun i y => η y i) k p.2 *
      deriv (fun s => a s p.2 k) p.1, continuous_finsetSum _ fun k _ =>
    ((hc k).continuous.comp continuous_snd).mul (hak k).deriv.continuous⟩
  have h0 (t : ℝ) (y : Y) (k : Fin 3) :
      HasDerivAt (fun s => a s y k * frameCurl he (fun i y => η y i) k y)
        (frameCurl he (fun i y => η y i) k y * deriv (fun s => a s y k) t) t := by
    rw [mul_comm]
    exact ((hak k).differentiableAt y t).hasDerivAt.mul_const _
  have h1 := hasDerivAt_setIntegral_frameVolume he univ (F := F) (F' := F')
    (fun t y => HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h0 t y k) t
  simp only [setIntegral_univ] at h1
  refine (h1.add_const (∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (a 0) y ∂frameVolume e -
    ∫ y, F (0, y) ∂frameVolume e)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h2 := flux_sub_flux (he := he) (u := u) hdir hη (ha.contMDiff s) (ha.contMDiff 0)
  simp only [F, ContinuousMap.coe_mk]
  linarith

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include hdir hn in
/-- Near the vacuum the part of the spinors along it is not small. Its derivatives are bounded. -/
private theorem one_le_norm_alphaField {D κ r t : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {y : Y} (hf : IsFieldAt e D l v t y)
    (h : IsBoundedAt he u l v κ r z t y) (hκ : 1 ≤ κ) (hr : 6 * D * κ ≤ r)
    (h1 : r * |defect l z t y| ≤ κ)
    (h2 : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ κ) :
    1 ≤ 2 * D * ‖alphaField he u v z t y‖ ∧
      gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y ≤
        4 * D * κ * ‖alphaField he u v z t y‖ := by
  obtain ⟨hD, -, -⟩ := hf.length_bounds
  have hr0 : 0 < r := by nlinarith
  have hv := hf.eventually_dotProduct_self.self_of_nhds
  have h3 := norm_sq_eq (φ := (z t).2 y) hv (hn y)
  have h4 := h.norm_sq_betaField_le
  have h5 := hf.one_le
  have h6 : κ / r ≤ 1 := (div_le_one hr0).2 (by nlinarith)
  have h7 : r * (κ / r) = κ := mul_div_cancel₀ κ hr0.ne'
  have h8 : defect l z t y ≤ κ / r := (le_abs_self _).trans ((le_div_iff₀' hr0).2 h1)
  have h9 : defect l z t y = l t y - ‖(z t).2 y‖ ^ 2 := rfl
  change ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 at h3
  have h10 : ‖betaField he u v z t y‖ ^ 2 ≤ 2 * (κ / r) := by
    rw [← mul_le_mul_iff_right₀ hr0]
    nlinarith
  have h11 : 1 / 2 ≤ D * ‖alphaField he u v z t y‖ ^ 2 := by
    have h12 : 6 * D * (κ / r) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hr0]
      exact hr
    nlinarith
  have h12 : 1 ≤ 2 * D * ‖alphaField he u v z t y‖ := by
    refine one_le_sq_iff₀ (by positivity) |>.1 ?_
    nlinarith
  refine ⟨h12, ?_⟩
  have hz2 : IsSmoothFunctionFamily fun t => (z t).2 := h.smooth.2
  have h13 := gradientNorm_sub_le (he := he) (u := u) (a := fun t => (z t).1) hz2
    (isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hf.smooth_direction h.smooth) t y
  have h14 : (fun t y => (z t).2 y - betaField he u v z t y) = alphaField he u v z :=
    funext₂ fun t y => sub_eq_of_eq_add (alphaField_add_betaField t y).symm
  rw [h14] at h13
  have h15 : gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ≤ κ :=
    abs_le_of_sq_le_sq' (h.gradientNorm_sq_betaField_le.trans (by nlinarith)) (by linarith) |>.2
  nlinarith

omit [T2Space Y] in
/-- Means with the weight `b` are integrals over an interval. -/
private theorem intervalIntegral_mul_eq (b : ContDiffBump (0 : ℝ)) (g : ℝ → ℝ) :
    ∫ t in (-b.rOut)..b.rOut, b t * g t = ∫ t, b t * g t := by
  refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
  have h1 : t ∈ Function.support b := fun h => ht (by simp [h])
  rw [b.support_eq, Real.ball_eq_Ioo, zero_sub, zero_add] at h1
  exact Ioo_subset_Ioc_self h1

include hdir hn in
/-- **The mean of the flux** changes slowly, if the mass is bounded where the form is not closed. -/
private theorem exists_abs_mean_sub_le (D E : ℝ) (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h0 : ∀ y ∉ L, ∀ k, frameCurl he (fun i y => η y i) k y = 0) (b : ContDiffBump (0 : ℝ)) :
    ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r → IsLineOver he u O D E l v r z →
      (∀ s, ∫ p in Icc (s - b.rOut) (s + b.rOut) ×ˢ L, r * |defect l z p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ E) → ∀ s s',
      |(∫ t, b t * ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z (t + s)).1 y ∂frameVolume e) -
        ∫ t, b t * ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z (t + s')).1 y ∂frameVolume e| ≤
          C * |s - s'| := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  obtain ⟨B, hB, hLB, hBO⟩ := exists_compact_between hL hO hLO
  have hc := FrameHodge.contMDiff_frameCurl_pi he hη
  have hX : IsSmoothFunctionFamily fun t y => b t • fun k => frameCurl he (fun i y => η y i) k y :=
    (b.contDiff.contMDiff.comp contMDiff_fst).smul (hc.comp contMDiff_snd)
  have hX0 : ∀ p ∉ Metric.closedBall (0 : ℝ) b.rOut ×ˢ L,
      b p.1 • (fun k => frameCurl he (fun i y => η y i) k p.2) = 0 := fun p hp => by
    by_cases hp1 : p.2 ∈ L
    · rw [b.zero_of_le_dist (le_of_lt (by simpa [hp1] using hp)), zero_smul]
    · rw [funext (h0 _ hp1), ← Pi.zero_def, smul_zero]
  have hA := (isCompact_closedBall (0 : ℝ) b.rOut).prod hL
  obtain ⟨D₁, hD₁⟩ := exists_derivSize_le he hA 2 hX hX0
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_deriv_le (he := he) (u := u) hdir hn (max D D₁) E
    ((isCompact_closedBall (0 : ℝ) (b.rOut + 1)).prod hB) hA (by
      rw [interior_prod_eq]
      exact prod_mono ((Metric.closedBall_subset_ball (by linarith)).trans
        Metric.ball_subset_interior_closedBall) hLB)
  obtain ⟨_, _, -, -, hI⟩ := exists_integral_eq (he := he) hA
  refine ⟨C * √(1 + D₁ ^ 2 * |E|), ?_, fun l v r z hr hz hm s s' => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_sqrt.2 (le_add_of_nonneg_right
      (by positivity)))
  have hrC : C ≤ r := (le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.2
    (le_add_of_nonneg_right (by positivity)))).trans hr
  have hr0 : 0 < r := by linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  let F' : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, frameCurl he (fun i y => η y i) k p.2 *
      deriv (fun s => (z s).1 p.2 k) p.1, continuous_finsetSum _ fun k _ =>
    ((contMDiff_pi_space.1 hc k).continuous.comp continuous_snd).mul
      (isSmoothFunctionFamily_apply ha k).deriv.continuous⟩
  have h2 := hasDerivAt_flux hdir hη ha
  have h3 : Continuous fun t => ∫ y, F' (t, y) ∂frameVolume e := by
    simpa only [setIntegral_univ] using continuous_setIntegral_frameVolume he univ F'
  have h4 : Continuous fun t =>
      ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e :=
    continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  have h5 := SmoothDivision.hasDerivAt_intervalIntegral_of_continuous
    (F := fun s t => b t *
      ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z (t + s)).1 y ∂frameVolume e)
    (F' := fun s t => b t * ∫ y, F' (t + s, y) ∂frameVolume e)
    (fun s t => (h2 (t + s)).comp_const_add t s |>.const_mul (b t))
    (fun s => b.continuous.mul (h4.comp (continuous_add_const s)))
    ((b.continuous.comp continuous_snd).mul (h3.comp (continuous_snd.add continuous_fst)))
    (-b.rOut) b.rOut
  simp only [intervalIntegral_mul_eq] at h5
  have h6 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h5 s).hasDerivWithinAt) (C := C * √(1 + D₁ ^ 2 * |E|)) (fun s _ => ?_)
    (mem_univ s') (mem_univ s)
  · exact h6
  have hz' := hz.comp_add_const s
  have h7 := h1 _ _ r _ _ hrC (fun p hp => ⟨(hz'.isFieldAt _ _ (hBO hp.2)).mono (le_max_left _ _),
    hz'.isPathAt _ _ (hBO hp.2)⟩) (hz'.setIntegral_le hr0.le ((isCompact_closedBall _ _).prod hB)).2
    hX (fun t y => (hD₁ t y).trans (le_max_right _ _)) hX0
  have ha' : IsSmoothFunctionFamily fun t => (z (t + s)).1 := hz'.smooth.1
  have hi := (hI (fun p => ∑ k, (b p.1 • fun k => frameCurl he (fun i y => η y i) k p.2) k *
    deriv (fun t => (z (t + s)).1 p.2 k) p.1) (continuous_finsetSum _ fun k _ =>
      (isSmoothFunctionFamily_apply hX k).continuous.mul
        (isSmoothFunctionFamily_apply ha' k).deriv.continuous) fun p hp =>
          Finset.sum_eq_zero fun k _ => by rw [hX0 p hp, Pi.zero_apply, zero_mul]).1
  have h8 (t : ℝ) (y : Y) (k : Fin 3) : deriv (fun t => (z (t + s)).1 y k) t =
      deriv (fun t => (z t).1 y k) (t + s) := deriv_comp_add_const (fun t => (z t).1 y k) s t
  rw [integral_prod _ hi] at h7
  simp only [Pi.smul_apply, smul_eq_mul, h8, mul_assoc, ← Finset.mul_sum, integral_const_mul] at h7
  refine h7.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ?_ 1))
    (by linarith))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc (-b.rOut) b.rOut ×ˢ L) fun p hp => ?_]
  swap
  · have h9 := hX0 p fun h => hp ⟨abs_le.1 (by simpa using h.1), h.2⟩
    simp only [h9, norm_zero, zero_pow two_ne_zero, zero_mul]
  rcases L.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [prod_empty, setIntegral_empty]
    positivity
  have hd : IsSmoothFunctionFamily (defect (fun t => l (t + s)) fun t => z (t + s)) :=
    (hz'.isFieldAt 0 x (hLO hx)).smooth_length.sub (isSmoothFunctionFamily_norm_sq hz'.smooth.2)
  have hcont : Continuous fun p : ℝ × Y =>
      r * |defect (fun t => l (t + s)) (fun t => z (t + s)) p.1 p.2| :=
    continuous_const.mul hd.continuous.abs
  have hK := (isCompact_Icc (a := -b.rOut) (b := b.rOut)).prod hL
  have h9 := hm s
  have h10 := setIntegral_comp_add_const (ν := frameVolume e)
    (fun p : ℝ × Y => r * |defect l z p.1 p.2|) L s (-b.rOut) b.rOut
  rw [neg_add_eq_sub, add_comm b.rOut s] at h10
  rw [← h10] at h9
  refine (setIntegral_mono_on
    (((hX.continuous.norm.pow 2).mul hcont).continuousOn.integrableOn_compact hK)
    ((hcont.continuousOn.integrableOn_compact hK).const_mul (D₁ ^ 2)) hK.measurableSet
      fun p hp => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_derivSize 2 _ p.1 p.2).trans (hD₁ p.1 p.2)) 2) (by positivity)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h9.trans (le_abs_self E)) (sq_nonneg _)

include hdir hn in
/-- **The flux at all times**, if it is bounded at an early time and the mass is bounded where the
form is not closed. -/
theorem exists_flux_over (D E : ℝ) {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hσ : HasBoundedDerivs e σ)
    (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    (h0 : ∀ y ∉ L, ∀ k, frameCurl he (fun i y => η y i) k y = 0) (b : ContDiffBump (0 : ℝ)) :
    ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r → IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∈ O, δ ≤ 2 * ‖σ t y‖ → 4 * defect l z t y ≤ l t y) →
      (∀ t, ∀ y ∈ L, v t y = v 0 y ∧ (T ≤ |t| → δ ≤ ‖σ t y‖)) →
      (∀ s, ∫ p in Icc (s - b.rOut) (s + b.rOut) ×ˢ L, r * |defect l z p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ E) →
      (∃ t ≤ -T, |∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e| ≤ E) →
      ∀ s, |∫ t, b t *
        ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z (t + s)).1 y ∂frameVolume e| ≤ C := by
  obtain ⟨κ, hκ, h1⟩ := exists_vacuum_over (he := he) (u := u) hdir hn D E hδ hσ hO hL hLO
  obtain ⟨C₁, h2⟩ := exists_abs_flux_sub_le (he := he) (u := u) hdir hn (4 * D * κ) hL hη h0
  obtain ⟨C₂, hC₂, h3⟩ := exists_abs_mean_sub_le (he := he) (u := u) hdir hn D E hO hL hLO hη h0 b
  set R := b.rOut
  have hR : 0 < R := b.rOut_pos
  set W := ∫ t, b t
  have hW : 0 < W := b.integral_pos
  have hTR : 0 < T + R := by linarith
  have hC₁ := abs_nonneg C₁
  have hE := abs_nonneg E
  have hDκ : 0 ≤ 6 * |D| * κ := by positivity
  have hK₁ : 0 ≤ (|E| + 2 * |C₁|) * W := by positivity
  have hK₂ : 0 ≤ C₂ * (2 * (T + R)) := by positivity
  refine ⟨κ + 6 * |D| * κ + C₂ + ((|E| + 2 * |C₁|) * W + C₂ * (2 * (T + R))), by linarith,
    fun l v r z hr hz hs hv hm ⟨t₀, ht₀, hF⟩ s => ?_⟩
  set Φ := fun t => ∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e
  have hΦ : Continuous Φ := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_flux hdir hη (a := fun t => (z t).1) hz.smooth.1 t).continuousAt
  have h4 {I : Set ℝ} (hI : I.OrdConnected) (hI' : ∀ t ∈ I, T ≤ |t|) {t t' : ℝ} (ht : t ∈ I)
      (ht' : t' ∈ I) : |Φ t' - Φ t| ≤ |C₁| := by
    rcases L.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact (h2 (fun t => (z t).1) (fun _ _ => 0) (v 0) I hz.smooth.1 contMDiff_const hI
        (fun τ _ y hy => hy.elim) t ht t' ht').trans (le_abs_self _)
    refine (h2 (fun t => (z t).1) (alphaField he u v z) (v 0) I hz.smooth.1
      (isSmoothFunctionFamily_alphaField (he := he) (u := u) hdir
        (hz.isFieldAt 0 x (hLO hx)).smooth_direction hz.smooth) hI
        (fun τ hτ y hy => ?_) t ht t' ht').trans (le_abs_self _)
    obtain ⟨h6, h7⟩ := hv τ y hy
    obtain ⟨h8, h9, h10⟩ := h1 l v r z (by linarith) hz hs τ y hy (h7 (hI' τ hτ))
    have hf := hz.isFieldAt τ y (hLO hy)
    obtain ⟨h11, h12⟩ := one_le_norm_alphaField hdir hn hf h8 hκ (by
      nlinarith [le_abs_self D]) h9 h10
    refine ⟨fun h => ?_, ?_, h12⟩
    · rw [h, norm_zero, mul_zero] at h11
      linarith
    · rw [← h6]
      exact imQ_mul_alphaPart hf.eventually_dotProduct_self.self_of_nhds (hn y)
  have h5 {g : ℝ → ℝ} {M : ℝ} (h : ∀ t, |t| ≤ R → |g t| ≤ M) : |∫ t, b t * g t| ≤ M * W := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (b.integrable.const_mul M) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (b.nonneg' t), mul_comm M]
    rcases le_total |t| R with h6 | h6
    · exact mul_le_mul_of_nonneg_left (h t h6) (b.nonneg' t)
    · simp [b.zero_of_le_dist (by simpa using h6)]
  have hi (s : ℝ) : Integrable fun t => b t * Φ (t + s) :=
    (b.continuous.mul (hΦ.comp (continuous_add_const s))).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right
  have h6 (s : ℝ) (hs : s ≤ -(T + R)) : |∫ t, b t * Φ (t + s)| ≤ (|E| + |C₁|) * W := by
    refine h5 fun t ht => ?_
    have h7 := h4 ordConnected_Iic (fun t (ht : t ∈ Iic (-T)) => le_abs.2 (.inr (le_neg.1 ht)))
      (t := t₀) (t' := t + s) ht₀ (by
        have := (abs_le.1 ht).2
        simp only [mem_Iic]
        linarith)
    have h8 := abs_sub_abs_le_abs_sub (Φ (t + s)) (Φ t₀)
    linarith [le_abs_self E]
  have h7 (s : ℝ) (hs : s ≤ T + R) :
      |∫ t, b t * Φ (t + s)| ≤ (|E| + |C₁|) * W + C₂ * (2 * (T + R)) := by
    rcases le_total s (-(T + R)) with h8 | h8
    · linarith [h6 s h8]
    · have h9 := h3 l v r z (by linarith) hz hm s (-(T + R))
      have h10 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩ :
        |s - -(T + R)| ≤ 2 * (T + R)) (by linarith : 0 ≤ C₂)
      have h11 := abs_sub_abs_le_abs_sub (∫ t, b t * Φ (t + s)) (∫ t, b t * Φ (t + -(T + R)))
      linarith [h6 _ le_rfl]
  change |∫ t, b t * Φ (t + s)| ≤ _
  rcases le_total s (T + R) with h8 | h8
  · nlinarith [h7 s h8]
  · have h9 : |∫ t, b t * (Φ (t + s) - Φ (t + (T + R)))| ≤ |C₁| * W := by
      refine h5 fun t ht => h4 ordConnected_Ici (fun t (ht : t ∈ Ici T) => ht.out.trans
        (le_abs_self t)) ?_ ?_ <;>
      · have := (abs_le.1 ht).1
        simp only [mem_Ici]
        linarith
    simp only [mul_sub] at h9
    rw [integral_sub (hi _) (hi _)] at h9
    have h10 := abs_sub_abs_le_abs_sub (∫ t, b t * Φ (t + s)) (∫ t, b t * Φ (t + (T + R)))
    linarith [h7 _ le_rfl]

end SeibergWitten.MovingPath
