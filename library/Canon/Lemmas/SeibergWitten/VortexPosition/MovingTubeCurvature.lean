/-
The curvature of solutions of the Seiberg-Witten equations in the tube of a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMean
import Canon.Lemmas.SeibergWitten.MovingPath.PathParts
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeCurvature

/-!
# The curvature of solutions in the tube of an orbit

In a flat tube the length of the anti-self-dual curvature is at most `r (1 - |α|²)`, up to a
constant. Only the equations and the bounds in the tube are used: the Laplacian of the excess is
large where the excess is large and the spinor is not small, and the spinor is small only on a set
of small measure. So the integral of the excess is bounded in a smaller tube.

## Main result

* `SeibergWitten.VortexPosition.exists_norm_antiSelfDual_le_of_isBoundedOnTube`: the bound of the
  curvature.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The smooth positive part of a function `g` whose Laplacian `L` is at least `c (g - 1)`. -/
private theorem mul_smoothPositivePart_sub_le {c g L L' : ℝ} (hc : 0 ≤ c) (h : c * (g - 1) ≤ L)
    (h' : (1 + g / √(1 + g ^ 2)) * L ≤ L') : c * (smoothPositivePart g - 7) ≤ 2 * L' := by
  have h0 := sqrt_one_add_sq_pos g
  have h1 := abs_le.1 (abs_lt_sqrt_one_add_sq g).le
  have h2 : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  rw [smoothPositivePart]
  set S := √(1 + g ^ 2)
  set θ := 1 + g / S
  have hS : 1 ≤ S := Real.one_le_sqrt.2 (by linarith [sq_nonneg g])
  have hθ : θ * S = S + g := by
    simp only [θ]
    field_simp
  have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (by rw [hθ]; linarith) h0
  have h3 : S + g - 7 ≤ 2 * (θ * (g - 1)) := by
    refine le_of_mul_le_mul_right ?_ h0
    have h4 : 2 * (θ * (g - 1)) * S = 2 * (S + g) * (g - 1) := by rw [← hθ]; ring
    have h5 : 0 ≤ S * (S + g) := mul_nonneg h0.le (by linarith)
    rw [h4]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h hθ0
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable (he) in
/-- **Functions with a large Laplacian**, except where a density `P` is small. -/
private theorem exists_le_of_mul_le_metricLaplacian {U A : Set Y} (hU : IsOpen U)
    (hA : IsCompact A) (hAU : A ⊆ U) : ∃ C, 0 < C ∧ ∀ r, 1 ≤ r → ∀ G P : ℝ → Y → ℝ,
      IsSmoothFunctionFamily G → (∀ t y, 0 ≤ G t y) → (Continuous fun p : ℝ × Y => P p.1 p.2) →
      ∀ N m, 0 ≤ N → (∀ t, ∀ y ∈ U, P t y ∈ Icc 0 2 ∧ G t y ≤ N ∧
        r * P t y * (G t y - 7) ≤ 2 * metricLaplacian he G t y) →
      ∫ p in Icc (-(1 / 2)) (1 / 2) ×ˢ U, |1 - P p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ m →
      ∀ y ∈ A, G 0 y ≤ C * (N / r + N * m + r) := by
  have := isFiniteMeasure_frameVolume he
  set μ := (volume : Measure ℝ).prod (frameVolume e)
  obtain ⟨f₁, hf₁, hf₁01, hf₁A, L₁, hL₁, hL₁O, hf₁L⟩ := exists_cutoff
    (isOpen_Ioo.prod hU : IsOpen (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ U))
    (isCompact_singleton.prod hA : IsCompact ({(0 : ℝ)} ×ˢ A))
    (prod_mono (singleton_subset_iff.2 (by norm_num)) hAU)
  obtain ⟨f₂, hf₂, hf₂01, hf₂L, L₂, hL₂, hL₂O, hf₂0⟩ := exists_cutoff
    (isOpen_Ioo.prod hU) hL₁ hL₁O
  have hc₁ : HasCompactSupport fun p : ℝ × Y => f₁ p.1 p.2 := HasCompactSupport.intro hL₁ hf₁L
  have hc₂ : HasCompactSupport fun p : ℝ × Y => f₂ p.1 p.2 := HasCompactSupport.intro hL₂ hf₂0
  have hT₁ : (tsupport fun p : ℝ × Y => f₁ p.1 p.2) ⊆ L₁ :=
    closure_minimal (fun p hp => by_contra fun h => hp (hf₁L p h)) hL₁.isClosed
  have hL₁₂ : L₁ ⊆ L₂ := fun p hp => by_contra fun h => by
    simpa using (hf₂L p hp).symm.trans (hf₂0 p h)
  obtain ⟨D, hD, hΔ⟩ := exists_bound_of_hasCompactSupport (M := {(0 : ℝ)}) (fun _ => he)
    (isFrameFamily_const he) isCompact_singleton hf₂ hc₂
  obtain ⟨C, hC, H⟩ := exists_pow_mul_le_integral (M := {(0 : ℝ)}) (fun _ => he)
    (isFrameFamily_const he) isCompact_singleton hf₁ hf₁01 hc₁
  set V := μ.real L₂
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨C * (2 * D * V + 14 * V + 8), by positivity,
    fun r hr G P hG hG0 hP N m hN h hm y hy => ?_⟩
  have hr0 : 0 < r := by linarith
  have hO (p : ℝ × Y) (hp : p ∈ L₂) : P p.1 p.2 ∈ Icc 0 2 ∧ G p.1 p.2 ≤ N ∧
      r * P p.1 p.2 * (G p.1 p.2 - 7) ≤ 2 * metricLaplacian he G p.1 p.2 :=
    h p.1 p.2 (hL₂O hp).2
  have hi {g : ℝ × Y → ℝ} (hg : Continuous g) : IntegrableOn g L₂ μ :=
    hg.continuousOn.integrableOn_compact hL₂
  have hP1 : Continuous fun p : ℝ × Y => |1 - P p.1 p.2| := (continuous_const.sub hP).abs
  have hΔG := hf₂.continuous.mul (continuous_metricLaplacian he hG)
  have h1 : ∫ p in L₂, f₂ p.1 p.2 * metricLaplacian he G p.1 p.2 ∂μ ≤ N * D * V := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [hf₂0 p hp, zero_mul],
      MovingPath.integral_mul_metricLaplacian hL₂ hf₂ hG hf₂0]
    refine (le_abs_self _).trans (MovingPath.abs_integral_le (he := he) hL₂ (fun p hp => ?_)
      fun p hp => ?_)
    · rw [MovingPath.metricLaplacian_eq_zero hL₂.isClosed hf₂0 hp, mul_zero]
    · rw [abs_mul, abs_of_nonneg (hG0 _ _)]
      exact mul_le_mul (hO p hp).2.1 (hΔ 0 rfl p.1 p.2).2 (abs_nonneg _) hN
  have h2 : ∫ p in L₂, |1 - P p.1 p.2| ∂μ ≤ m := by
    refine (setIntegral_mono_set ?_ (.of_forall fun p => abs_nonneg _)
      (hL₂O.trans (prod_mono_left Ioo_subset_Icc_self)).eventuallyLE).trans hm
    exact (hP1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_right (subset_univ U))
  have h3 : ∫ p in L₂, f₂ p.1 p.2 * G p.1 p.2 ∂μ ≤ 2 / r * (N * D * V) + 14 * V + N * m := by
    have h4 : ∫ p in L₂, f₂ p.1 p.2 * G p.1 p.2 ∂μ ≤
        ∫ p in L₂, (2 / r * (f₂ p.1 p.2 * metricLaplacian he G p.1 p.2) + 14 +
          N * |1 - P p.1 p.2|) ∂μ := by
      refine setIntegral_mono_on (hi (hf₂.continuous.mul hG.continuous))
        (hi (((continuous_const.mul hΔG).add continuous_const).add (continuous_const.mul hP1)))
        hL₂.measurableSet fun p hp => ?_
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := hO p hp
      obtain ⟨h9, h10⟩ := hf₂01 p.1 p.2
      have h11 : P p.1 p.2 * (G p.1 p.2 - 7) ≤ 2 / r * metricLaplacian he G p.1 p.2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
        linarith
      have h12 := mul_le_mul_of_nonneg_left h11 h9
      have h13 : f₂ p.1 p.2 * P p.1 p.2 ≤ 2 := (mul_le_of_le_one_left h5 h10).trans h6
      have h14 : f₂ p.1 p.2 * G p.1 p.2 * (1 - P p.1 p.2) ≤ N * |1 - P p.1 p.2| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg h9 (hG0 _ _))).trans
          (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hG0 _ _) h10).trans h7)
            (abs_nonneg _))
      linarith
    have h5 : ∫ p in L₂, (2 / r * (f₂ p.1 p.2 * metricLaplacian he G p.1 p.2) + 14 +
        N * |1 - P p.1 p.2|) ∂μ = 2 / r * ∫ p in L₂, f₂ p.1 p.2 * metricLaplacian he G p.1 p.2 ∂μ +
          V * 14 + N * ∫ p in L₂, |1 - P p.1 p.2| ∂μ :=
      (integral_add (hi ((continuous_const.mul hΔG).add continuous_const))
        (hi (continuous_const.mul hP1))).trans (congrArg₂ (· + ·)
          ((integral_add (hi (continuous_const.mul hΔG)) (hi continuous_const)).trans
            (congrArg₂ (· + ·) (integral_const_mul _ _) (setIntegral_const _)))
          (integral_const_mul _ _))
    have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / r)
    have h7 := mul_le_mul_of_nonneg_left h2 hN
    linarith
  have h4 : ∫ p in tsupport fun p : ℝ × Y => f₁ p.1 p.2, G p.1 p.2 ∂μ ≤
      ∫ p in L₂, f₂ p.1 p.2 * G p.1 p.2 ∂μ := by
    rw [setIntegral_congr_fun (g := fun p => f₂ p.1 p.2 * G p.1 p.2)
      hc₁.isCompact.measurableSet fun p hp => by simp [hf₂L p (hT₁ hp)]]
    exact setIntegral_mono_set (hi (hf₂.continuous.mul hG.continuous))
      (.of_forall fun p => mul_nonneg (hf₂01 _ _).1 (hG0 _ _)) (hT₁.trans hL₁₂).eventuallyLE
  have h5 := H 0 rfl G hG hG0 (7 * r) 0 (by positivity) le_rfl (fun p hp => ?_) 0 y
  · rw [show f₁ 0 y = 1 from hf₁A (0, y) ⟨rfl, hy⟩, one_pow, one_mul] at h5
    refine h5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hm0 : 0 ≤ m := (integral_nonneg fun p => abs_nonneg _).trans hm
    have h6 : 0 ≤ N / r := by positivity
    have h7 : 0 ≤ N * m := by positivity
    have h8 : 0 ≤ D * V := by positivity
    have h9 : 2 / r * (N * D * V) = 2 * (D * V) * (N / r) := by ring
    have h10 := mul_nonneg h8 (add_nonneg h7 hr0.le)
    have h11 := mul_nonneg hV (add_nonneg h6 h7)
    have h12 := mul_le_mul_of_nonneg_left hr hV
    linarith
  · obtain ⟨⟨h6, h7⟩, -, h8⟩ := hO p (hL₁₂ (hT₁ hp))
    have h9 := mul_le_mul_of_nonneg_left h7 hr0.le
    have h10 := mul_nonneg (mul_nonneg hr0.le h6) (hG0 p.1 p.2)
    linarith

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hT hν

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The bounds of the excess in a tube. -/
private theorem tubeExcess_bounds {κ r t : ℝ} (hr : 1 ≤ r) (hκ : |κ| ≤ r)
    {z : ℝ → MonopoleFloer.Field Y} {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius)
    (hz : MovingPath.IsBoundedAt he u (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) κ r z t (T p)) :
    ‖(z t).2 (T p)‖ ^ 2 ∈ Icc 0 2 ∧
      smoothPositivePart (tubeExcess he u r z t (T p)) ≤ 2 * (|κ| * r * √r) + 1 ∧
        r * ‖(z t).2 (T p)‖ ^ 2 * (smoothPositivePart (tubeExcess he u r z t (T p)) - 7) ≤ 2 *
          metricLaplacian he (fun t y => smoothPositivePart (tubeExcess he u r z t y)) t (T p) := by
  have hr0 : 0 < r := by linarith
  refine ⟨⟨sq_nonneg _, ?_⟩, smoothPositivePart_le (by positivity) ?_,
    mul_smoothPositivePart_sub_le (by positivity) (le_metricLaplacian_tubeExcess hdir hn
      contMDiff_const (fun _ => by simp) contMDiff_const hT hν hp hr0.le
        (MovingPath.isPathAt_const_iff.1 hz.toIsPathAt))
      (mul_metricLaplacian_le_smoothPositivePart he
        (isSmoothFunctionFamily_tubeExcess hdir hz.smooth) t (T p))⟩
  · have h1 := hz.defect_nonneg
    have h2 : κ / r ≤ 1 := (div_le_one hr0).2 ((le_abs_self κ).trans hκ)
    rw [MovingPath.defect] at h1
    linarith
  · have h1 := smoothNorm_sq (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
    have h2 := smoothNorm_sq (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
    have h3 := smoothNorm_pos (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
    rw [imQ_smul, norm_smul, Real.norm_of_nonneg hr0.le] at h1
    have h4 := hz.excess_le
    rw [MovingPath.excess, MovingPath.defect] at h4
    rw [tubeExcess]
    set X := ‖imQ (antiSelfDual he u (fun t => (z t).1) t (T p))‖
    set S := smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
    have h5 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
    have h6 := (abs_le_of_sq_le_sq' (by rw [h1, mul_pow, mul_pow, h2]; linarith)
      (mul_nonneg hr0.le h3.le)).2
    have h7 := mul_le_mul_of_nonneg_left h4 hr0.le
    have h8 := mul_le_mul_of_nonneg_right (le_abs_self κ) (mul_nonneg hr0.le (Real.sqrt_nonneg r))
    linarith

/-- The bound of the curvature at the time zero. -/
private theorem exists_norm_antiSelfDual_zero_le (κ : ℝ) {d R : ℝ} (hd : d < R) (h0 : 0 < R)
    (hR : R ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z →
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ d → ‖imQ (antiSelfDual he u (fun t => (z t).1) 0 (T p))‖ ≤
        r * (1 - ‖alphaPath he u (fun _ => ![1, 0, 0]) z 0 (T p)‖ ^ 2) + K := by
  obtain ⟨A, hA, hAT, hdA⟩ := (T.shrink h0 hR).exists_isCompact hd
  obtain ⟨C, hC, H⟩ := exists_le_of_mul_le_metricLaplacian he (T.isOpen_image he hR) hA hAT
  refine ⟨1 + |κ| + C * (2 * |κ| + 1 + (2 * |κ| + 1) * |κ| + 1), by positivity,
    fun r hr z hz p hp => ?_⟩
  have hC0 : 0 ≤ C * (2 * |κ| + 1 + (2 * |κ| + 1) * |κ| + 1) := by positivity
  have hr1 : 1 ≤ r := by linarith [abs_nonneg κ]
  have hr0 : 0 < r := by linarith
  have hs : IsSmoothFunctionFamily (tubeExcess he u r z) := isSmoothFunctionFamily_tubeExcess hdir
    (hz.isBoundedAt 0 0 (by simpa using h0)).smooth
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 :=
    (hz.isBoundedAt 0 0 (by simpa using h0)).smooth.2
  have key := H r hr1 (fun t y => smoothPositivePart (tubeExcess he u r z t y))
    (fun t y => ‖(z t).2 y‖ ^ 2) ((isSmoothFunctionFamily_sqrt_one_add_sq hs).add hs)
    (fun t y => (smoothPositivePart_pos _).le) (isSmoothFunctionFamily_norm_sq hφ).continuous
    (2 * (|κ| * r * √r) + 1) (|κ| / r) (by positivity) (fun t y hy => ?_) ?_ (T p) (hdA p hp)
  · have e1 := norm_sq_spinor_eq (he := he) (u := u) (v := fun _ => ![1, 0, 0]) (z := z) hn
      (fun _ => by simp) 0 (T p)
    have e2 := smoothNorm_sq (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) 0 (T p)
    have e3 := smoothNorm_pos (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) 0
      (T p)
    rw [imQ_smul, norm_smul, Real.norm_of_nonneg hr0.le] at e2
    have e4 : r * ‖imQ (antiSelfDual he u (fun t => (z t).1) 0 (T p))‖ ≤
        smoothNorm (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) 0 (T p) :=
      (abs_le_of_sq_le_sq' (by linarith) e3.le).2
    have e5 := (two_mul_le_smoothPositivePart _).trans key
    rw [tubeExcess, e1] at e5
    have e6 : 0 ≤ r ^ 2 * ‖betaPath he u (fun _ => ![1, 0, 0]) z 0 (T p)‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hr0
    have e7 : 0 ≤ r * (1 + |κ|) := by positivity
    have e8 := mul_nonneg hr0.le hC0
    have e9 : √r ≤ r := (le_self_pow₀ (Real.one_le_sqrt.2 hr1) two_ne_zero).trans_eq
      (Real.sq_sqrt hr0.le)
    have e10 : (2 * (|κ| * r * √r) + 1) / r ≤ (2 * |κ| + 1) * r := by
      rw [div_le_iff₀ hr0]
      have := mul_le_mul_of_nonneg_left e9 (by positivity : 0 ≤ 2 * (|κ| * r))
      linarith [one_le_pow₀ hr1 (n := 2)]
    have e11 : (2 * (|κ| * r * √r) + 1) * (|κ| / r) ≤ (2 * |κ| + 1) * |κ| * r := by
      rw [← mul_div_assoc, mul_div_right_comm]
      have := mul_le_mul_of_nonneg_right e10 (abs_nonneg κ)
      linarith
    have e12 := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add e10 e11) r) hC.le
    linarith
  · obtain ⟨q, hq, rfl⟩ := hy
    exact tubeExcess_bounds hdir hn hT hν hr1 (by linarith) (lt_of_lt_of_le hq hR)
      (hz.isBoundedAt t q hq)
  · have h1 := hz.mass_le (-(1 / 2))
    rw [integral_const_mul, show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num] at h1
    exact (le_div_iff₀' hr0).2 (h1.trans (le_abs_self κ))

/-- **In flat tubes** the anti-self-dual curvature is at most `r (1 - |α|²)`, up to a constant. -/
theorem exists_norm_antiSelfDual_le_of_isBoundedOnTube (κ : ℝ) {d R : ℝ} (hd : d < R)
    (hR : R ≤ T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsBoundedOnTube he u T κ R r z →
      ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d → ‖imQ (antiSelfDual he u (fun t => (z t).1) s (T p))‖ ≤
        r * (1 - ‖alphaPath he u (fun _ => ![1, 0, 0]) z s (T p)‖ ^ 2) + K := by
  rcases le_or_gt R 0 with h0 | h0
  · exact ⟨1, one_pos, fun r _ z _ s p hp =>
      absurd ((norm_nonneg p.2).trans hp) (hd.trans_le h0).not_ge⟩
  obtain ⟨K, hK, H⟩ := exists_norm_antiSelfDual_zero_le hdir hn hT hν κ hd h0 hR
  refine ⟨K, hK, fun r hr z hz s p hp => ?_⟩
  have h1 := H r hr _ (hz.comp_add_const s) p hp
  have h2 : antiSelfDual he u (fun t => (z (t + s)).1) 0 (T p) =
      antiSelfDual he u (fun t => (z t).1) s (T p) := by
    have h3 := funext fun k => congrArg (· - MonopoleFloer.starCurvature he u (z (0 + s)).1 (T p) k)
      (deriv_comp_add_const (fun t => (z t).1 (T p) k) s 0)
    refine Eq.trans h3 ?_
    rw [zero_add]
    rfl
  have h3 : alphaPath he u (fun _ => ![1, 0, 0]) (fun t => z (t + s)) 0 (T p) =
      alphaPath he u (fun _ => ![1, 0, 0]) z s (T p) :=
    congrArg (fun t => alphaPath he u (fun _ => ![1, 0, 0]) z t (T p)) (zero_add s)
  rwa [h2, h3] at h1

end SeibergWitten.VortexPosition
