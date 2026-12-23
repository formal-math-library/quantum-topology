/-
The curvature of solutions of the Seiberg-Witten equations in flat tubes.
-/
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueInside
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLaplacian
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual

/-!
# The curvature of solutions in flat tubes

Let `(a, φ)` be a solution with the perturbation `r v - b` for large `r`, with bounded mass, and let
`X` be the anti-self-dual part of its curvature. Everywhere `|X|` is at most `r (1 - |α|²)` up to
terms of lower order. In a flat tube these terms are bounded: the Laplacian of the excess
`|X| - r (1 - |φ|²)` has no terms of lower order there, so the mean value inequality applies.

## Main definition

* `SeibergWitten.VortexPosition.tubeExcess`: the excess, times `r`.

## Main results

* `SeibergWitten.VortexPosition.le_metricLaplacian_tubeExcess`: its Laplacian.
* `SeibergWitten.VortexPosition.exists_tube_norm_antiSelfDual_le`: the bound of the curvature.
-/

open Complex Filter Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The inequality behind the Laplacian of the excess: `P` and `G` are the squares of the lengths of
the spinor and of its derivatives, and `L₁`, `L₂` are the Laplacians. -/
theorem le_of_excess_laplacians {r N x P G L₁ L₂ : ℝ} (hr : 0 ≤ r) (hN : 0 < N)
    (hx : N ^ 2 = 1 + (r * x) ^ 2) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (h1 : r ^ 2 * (r * P * x ^ 2 - 2 * r * x * G) ≤ N * L₁)
    (h2 : 2 * G + r * (P ^ 2 - P) ≤ L₂) :
    r * P * (N - r ^ 2 * (1 - P) - 1) ≤ L₁ + r ^ 2 * L₂ := by
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg (r * x)]
  have hxN : r * x ≤ N := abs_le_of_sq_le_sq' (by linarith) hN.le |>.2
  have h3 : N * (r * P * N - r * P - 2 * r ^ 2 * G) ≤ N * L₁ := by
    refine le_trans ?_ h1
    have e1 : 0 ≤ 2 * r ^ 2 * G * (N - r * x) := mul_nonneg (by positivity) (by linarith)
    have e2 : 0 ≤ r * P * (N - 1) := mul_nonneg (by positivity) (by linarith)
    have e3 := congrArg (r * P * ·) hx
    linarith
  have h4 := le_of_mul_le_mul_left h3 hN
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  linarith

/-- The smooth positive part of a function `g` whose Laplacian `L` is at least `c (g - 1)`. -/
theorem neg_le_of_smoothPositivePart {c g L L' : ℝ} (hc : 0 ≤ c) (h : c * (g - 1) ≤ L)
    (h' : (1 + g / √(1 + g ^ 2)) * L ≤ L') : -(3 * c) ≤ L' := by
  have h0 := sqrt_one_add_sq_pos g
  have h1 := abs_le.1 (abs_lt_sqrt_one_add_sq g).le
  have h2 : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  set S := √(1 + g ^ 2)
  set θ := 1 + g / S
  have hS : 1 ≤ S := Real.one_le_sqrt.2 (by linarith [sq_nonneg g])
  have hθ : θ * S = S + g := by
    simp only [θ]
    field_simp
  have hθ0 : 0 ≤ θ := nonneg_of_mul_nonneg_left (by rw [hθ]; linarith) h0
  have hθ2 : θ ≤ 2 := le_of_mul_le_mul_right (by rw [hθ]; linarith) h0
  have h3 : -1 ≤ θ * g := by
    refine le_of_mul_le_mul_right ?_ h0
    have h4 : θ * g * S = (S + g) * g := by rw [← hθ]; ring
    have h5 : 0 ≤ S * (S + g) := mul_nonneg h0.le (by linarith)
    rw [h4]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h hθ0
  have h5 := mul_le_mul_of_nonneg_left (by linarith : -3 ≤ θ * g - θ) hc
  linarith

/-- The bound of the smooth positive part of the excess: `x` is the length of the curvature, and
`m`, `q` are the squares of the lengths of the parts of the spinor. -/
theorem smoothPositivePart_le_of_bounds {κ κ' l r m q x N : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hl : 0 ≤ l) (hr : 1 ≤ r) (hN : N ≤ 1 + r * x) (hm : 0 ≤ r * (1 - m) + l)
    (hx : x ≤ (r + κ * √r) * (1 - m) + κ) (hq : r * q ≤ κ' * (1 - m + κ' / r)) :
    smoothPositivePart (N - r ^ 2 * (1 - (m + q))) ≤
      (2 * κ + 2 * κ') * r * (r * (1 - m)) +
        ((2 * κ + 2 * κ') * l + 3 + 2 * κ + 2 * κ' ^ 2) * r := by
  have hr0 : 0 < r := by linarith
  have h1 : √r * (1 - m) ≤ r * (1 - m) + l := by
    have e1 : √r ≤ r := (le_self_pow₀ (Real.one_le_sqrt.2 hr) two_ne_zero).trans_eq
      (Real.sq_sqrt hr0.le)
    rcases le_total 0 (1 - m) with h | h
    · linarith [mul_le_mul_of_nonneg_right e1 h]
    · linarith [mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 (Real.sqrt_nonneg r))]
  have h2 : 1 - m ≤ r * (1 - m) + l := by
    rcases le_total 0 (1 - m) with h | h
    · linarith [mul_le_mul_of_nonneg_right hr h]
    · linarith
  have h3 := mul_le_mul_of_nonneg_left hx hr0.le
  have h4 := mul_le_mul_of_nonneg_left hq hr0.le
  have h5 : r * (κ' * (1 - m + κ' / r)) = κ' * (r * (1 - m)) + κ' ^ 2 := by
    field_simp
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hr0.le)
  have h7 : κ' * (r * (1 - m)) ≤ κ' * r * (r * (1 - m) + l) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ' hr0.le)
    linarith
  have h8 : κ' ^ 2 ≤ κ' ^ 2 * r := le_mul_of_one_le_right (sq_nonneg _) hr
  have h9 : N - r ^ 2 * (1 - (m + q)) ≤
      (κ + κ') * r * (r * (1 - m) + l) + (1 + κ + κ' ^ 2) * r := by
    linarith
  refine (smoothPositivePart_le ?_ h9).trans ?_
  · have := mul_nonneg (mul_nonneg (add_nonneg hκ hκ') hr0.le) hm
    positivity
  · linarith

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

/-- **The Laplacian of the length of a path of one-forms** that solves equations of first order, at
a point without curvature. -/
theorem sum_mul_le_of_leftCurvature_eq_zero {w : ℝ → Y → Fin 3 → ℝ}
    {q : Option (Fin 3) → ℝ → Y → ℝ} (hw : IsSmoothFunctionFamily w)
    (hq : ∀ i, IsSmoothFunctionFamily (q i)) {t : ℝ} {y : Y}
    (h0 : ∀ᶠ p in 𝓝 (t, y), FrameHodge.codifferential he (fun i y => w p.1 y i) p.2 =
      q none p.1 p.2)
    (h1 : ∀ k, ∀ᶠ p in 𝓝 (t, y), deriv (fun s => w s p.2 k) p.1 =
      q (some k) p.1 p.2 - frameCurl he (fun i y => w p.1 y i) k p.2)
    (hL : ∀ k, leftCurvature (fun i j m => structureFunction he i j m y) (fun i => spinCoeff he i y)
      (fun i j => frameDeriv e i (spinCoeff he j) y) k = 0) :
    ∑ k, w t y k * (deriv (fun s => q (some k) s y) t -
        frameCurl he (fun i y => q (some i) t y) k y - frameDeriv e k (q none t) y) ≤
      smoothNorm (fun t y => imQ (w t y)) t y *
        metricLaplacian he (smoothNorm fun t y => imQ (w t y)) t y := by
  have hf : IsSmoothFunctionFamily fun t y => imQ (w t y) := hw.clm_comp imQCLM
  have hws := hw.contMDiff t
  have h2 := inner_le_smoothNorm_mul (he := he) hf t y
  rw [inner_add_right, inner_sum_unitDeriv_unitDeriv hws] at h2
  simp only [hL, Ring.lie_def, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero,
    inner_zero_right, zero_sub] at h2
  have hi {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (k : Fin 3) :
      IsSmoothFunctionFamily fun t y => w t y k :=
    hw.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have hw' : IsSmoothFunctionFamily fun t y k => deriv (fun s => w s y k) t :=
    contMDiff_pi_space.2 fun k => (hi hw k).deriv
  have hqs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => q (some i) t y :=
    contMDiff_pi_space.2 fun i => (hq (some i)).contMDiff t
  have hc := isSmoothFunctionFamily_frameCurl (he := he) hw
  have h3 : pathDeriv e none (pathDeriv e none fun t y => imQ (w t y)) t y =
      imQ fun k => deriv (fun s => q (some k) s y) t -
        frameCurl he (fun i y => q (some i) t y) k y +
          frameCurl he (fun i => frameCurl he (fun i y => w t y i) i) k y := by
    have h4 : (pathDeriv e none fun t y => imQ (w t y)) =
        fun t y => imQ fun k => deriv (fun s => w s y k) t :=
      funext fun t => funext fun y => pathDeriv_none_imQ e hw t y
    rw [h4, pathDeriv_none_imQ e hw']
    refine congrArg imQ (funext fun k => ?_)
    have h5 : frameCurl he (fun i y => deriv (fun s => w s y i) t) k y =
        frameCurl he (fun i y => q (some i) t y + -1 * frameCurl he (fun i y => w t y i) i y) k y :=
      frameCurl_congr he (fun i => (h1 i).curry_nhds.self_of_nhds.mono fun x hx => by
        rw [hx]
        ring) k
    have h6 : (fun s => deriv (fun s => w s y k) s) =ᶠ[𝓝 t]
        fun s => q (some k) s y - frameCurl he (fun i y => w s y i) k y :=
      (h1 k).curry_nhds.mono fun s hs => hs.self_of_nhds
    rw [h6.deriv_eq, deriv_fun_sub ((hq (some k)).differentiableAt y t)
      ((hi hc k).differentiableAt y t), deriv_frameCurl hw, h5,
      frameCurl_add_mul (hqs t) (hc.contMDiff t)]
    ring
  have h4 (k : Fin 3) : frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y =
      frameDeriv e k (q none t) y :=
    pathDeriv_congr (f := fun t => FrameHodge.codifferential he fun i y => w t y i) h0 (some k)
  rw [h3, inner_imQ] at h2
  simp only [h4] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}
  {r t : ℝ} {z : ℝ → MonopoleFloer.Field Y} {p : ℝ × ℂ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hT : T.IsAdapted he u v b) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hν in
/-- One-forms that are constant along the tube are closed and have no divergence there. -/
theorem frameCurl_tube {w : Y → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → w (T p) = ![c, 0, 0]) (hp : ‖p.2‖ < T.radius) :
    FrameHodge.codifferential he (fun i y => w y i) (T p) = 0 ∧
      ∀ k, frameCurl he (fun i y => w y i) k (T p) = 0 := by
  have h (i j : Fin 3) : frameDeriv e i (fun y => w y j) (T p) = 0 :=
    LinearTube.frameDeriv_eq_zero ((contMDiff_pi_space.1 hw j).mdifferentiableAt (by simp))
      (fun p hp => congrFun (hc p hp) j) hp i
  constructor
  · simp [FrameHodge.codifferential, h, frameDivergence_tube hν hp]
  · intro k
    simp only [frameCurl, h, structureFunction_tube hν hp, hc p hp, Fin.sum_univ_three]
    fin_cases k <;> simp

variable [CompactSpace Y] [T2Space Y]

include hdir hn hv hb hT hν in
/-- **The Laplacian of the anti-self-dual part of the curvature** in a flat tube. -/
theorem le_mul_metricLaplacian_tube (hp : ‖p.2‖ < T.radius) (hr : 0 ≤ r)
    (hz : IsPathAt he u v b r z t (T p)) (c : ℝ) :
    c ^ 2 * (r * ‖(z t).2 (T p)‖ ^ 2 * ‖imQ (antiSelfDual he u (fun t => (z t).1) t (T p))‖ ^ 2 -
      2 * r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t (T p))‖ *
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t (T p) ^ 2) ≤
      smoothNorm (fun t y => imQ (c • antiSelfDual he u (fun t => (z t).1) t y)) t (T p) *
        metricLaplacian he
          (smoothNorm fun t y => imQ (c • antiSelfDual he u (fun t => (z t).1) t y)) t (T p) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hX := isSmoothFunctionFamily_antiSelfDual (he := he) hdir ha
  set X := antiSelfDual he u fun t => (z t).1
  set q := phaseDeriv he u (fun t => (z t).1) fun t => (z t).2
  have hq (i : Option (Fin 3)) : IsSmoothFunctionFamily (q i) :=
    isSmoothFunctionFamily_phaseDeriv hdir ha hφ i
  have hnear : ∀ᶠ x : ℝ × Y in 𝓝 (t, T p), ∃ p' : ℝ × ℂ, ‖p'.2‖ < T.radius ∧ T p' = x.2 :=
    continuousAt_snd.eventually_mem ((T.isOpen_image he le_rfl).mem_nhds ⟨p, hp, rfl⟩)
  have hsys : ∀ᶠ x : ℝ × Y in 𝓝 (t, T p),
      FrameHodge.codifferential he (fun i y => X x.1 y i) x.2 = 2 * r * q none x.1 x.2 ∧
        ∀ k, deriv (fun s => X s x.2 k) x.1 = 2 * r * q (some k) x.1 x.2 -
          frameCurl he (fun i y => X x.1 y i) k x.2 := by
    filter_upwards [hnear, hz.eventually] with x ⟨p', hp', hx⟩ hz'
    obtain ⟨h1, h2⟩ := antiSelfDual_system hdir hn hv hb hz'
    obtain ⟨h3, h4⟩ := frameCurl_tube (he := he) hν hv hT.field_eq hp'
    obtain ⟨h5, h6⟩ := frameCurl_tube (he := he) (c := 0) hν hb
      (fun p hp => (hT.perturbation_eq p hp).trans (by ext i; fin_cases i <;> rfl)) hp'
    rw [hx] at h3 h4 h5 h6
    refine ⟨?_, fun k => ?_⟩
    · rw [h1, h3, h5]
      ring
    · rw [h2, h4, h6]
      ring
  have hcurl {d : Y → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (s : ℝ) (y : Y) :
      FrameHodge.codifferential he (fun i y => s * d y i) y =
          s * FrameHodge.codifferential he (fun i y => d y i) y ∧
        ∀ k, frameCurl he (fun i y => s * d y i) k y = s * frameCurl he (fun i y => d y i) k y := by
    have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun _ : Y => (0 : Fin 3 → ℝ) := contMDiff_const
    have h1 := codifferential_add_mul (he := he) h0 hd s y
    have h2 := fun k => frameCurl_add_mul (he := he) h0 hd s k y
    have h3 (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 :=
      frameDeriv_fun_const e i _ _
    simp only [Pi.zero_apply, zero_add] at h1 h2
    refine ⟨h1.trans ?_, fun k => (h2 k).trans ?_⟩
    · simp [FrameHodge.codifferential, h3]
    · simp [frameCurl, h3]
  have hi {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (k : Fin 3) :
      IsSmoothFunctionFamily fun t y => w t y k :=
    hw.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have h1 := sum_mul_le_of_leftCurvature_eq_zero (he := he) (w := fun t y => c • X t y)
    (q := fun i t y => 2 * r * c * q i t y) (t := t) (y := T p) (hX.const_smul c)
    (fun i => (hq i).const_smul (2 * r * c)) (hsys.mono fun x hx => ?_)
    (fun k => hsys.mono fun x hx => ?_) (leftCurvature_tube hν hp)
  · have hqs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y i => q (some i) t y :=
      contMDiff_pi_space.2 fun i => (hq (some i)).contMDiff t
    have h2 (k : Fin 3) := phaseDeriv_system (he := he) hdir hn ha hφ k t (T p)
    have h3 (k : Fin 3) : deriv (fun s => 2 * r * c * q (some k) s (T p)) t =
        2 * r * c * deriv (fun s => q (some k) s (T p)) t :=
      deriv_const_mul _ ((hq (some k)).differentiableAt (T p) t)
    have h4 (k : Fin 3) : frameDeriv e k (fun y => 2 * r * c * q none t y) (T p) =
        2 * r * c * frameDeriv e k (q none t) (T p) :=
      congrFun (congrFun (pathDeriv_const_mul (e := e) (2 * r * c) (hq none) (some k)) t) (T p)
    simp only [h3, h4, (hcurl hqs (2 * r * c) (T p)).2] at h1
    refine le_trans ?_ h1
    have h5 := (abs_le.1 (abs_sum_mul_inner_sub_le (hn (T p)) (X t (T p))
      (covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t (T p)) fun k =>
        covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t (T p))).1
    have h6 := gradientNorm_sq (he := he) (u := u) (a := fun t => (z t).1) (f := fun t => (z t).2)
      t (T p)
    rw [Fintype.sum_option] at h6
    rw [← h6] at h5
    have h7 : ∑ k, X t (T p) k * X t (T p) k = ‖imQ (X t (T p))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_imQ]
    set Q : Fin 3 → ℝ := fun k =>
      ⟪covariantPath he u (fun t => (z t).1) (some k) (fun t => (z t).2) t (T p) *
          imQ (direction he u (T p)),
        covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t (T p)⟫ -
      ⟪covariantPath he u (fun t => (z t).1) (some (k + 2)) (fun t => (z t).2) t (T p) *
          imQ (direction he u (T p)),
        covariantPath he u (fun t => (z t).1) (some (k + 1)) (fun t => (z t).2) t (T p)⟫
    have h8 (k : Fin 3) : (c • X t (T p)) k * (2 * r * c * deriv (fun s => q (some k) s (T p)) t -
        2 * r * c * frameCurl he (fun i y => q (some i) t y) k (T p) -
          2 * r * c * frameDeriv e k (q none t) (T p)) =
        c ^ 2 * r * ‖(z t).2 (T p)‖ ^ 2 * (X t (T p) k * X t (T p) k) +
          4 * r * c ^ 2 * (X t (T p) k * Q k) := by
      have h9 := h2 k
      rw [leftCurvature_tube hν hp, zero_mul, zero_mul, inner_zero_left, sub_zero] at h9
      have h10 : X t (T p) k = deriv (fun s => (z s).1 (T p) k) t -
        MonopoleFloer.starCurvature he u (z t).1 (T p) k := rfl
      rw [← h10] at h9
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination 2 * r * c ^ 2 * X t (T p) k * h9
    rw [Finset.sum_congr rfl fun k _ => h8 k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h7]
    have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * r * c ^ 2)
    linarith
  · simp only [Pi.smul_apply, smul_eq_mul, (hcurl (hX.contMDiff _) c _).1, hx.1]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, (hcurl (hX.contMDiff _) c _).2]
    rw [deriv_const_mul _ ((hi hX k).differentiableAt x.2 x.1), hx.2 k]
    ring

/-- The excess of the length of the anti-self-dual curvature in a flat tube, times `r`. -/
def tubeExcess (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) :
    ℝ :=
  smoothNorm (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t y -
    r ^ 2 * (1 - ‖(z t).2 y‖ ^ 2)

omit [CompactSpace Y] [T2Space Y] in
include hdir in
theorem isSmoothFunctionFamily_tubeExcess (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily (tubeExcess he u r z) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have h0 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (1 : ℝ) := contMDiff_const
  exact (isSmoothFunctionFamily_smoothNorm (((isSmoothFunctionFamily_antiSelfDual hdir
    ha).const_smul r).clm_comp imQCLM)).sub ((h0.sub
      (isSmoothFunctionFamily_norm_sq hφ)).const_smul (r ^ 2))

include hdir hn hv hv1 hb hT hν in
/-- **The Laplacian of the excess** in a flat tube. -/
theorem le_metricLaplacian_tubeExcess (hp : ‖p.2‖ < T.radius) (hr : 0 ≤ r)
    (hz : IsPathAt he u v b r z t (T p)) :
    r * ‖(z t).2 (T p)‖ ^ 2 * (tubeExcess he u r z t (T p) - 1) ≤
      metricLaplacian he (tubeExcess he u r z) t (T p) := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have hφ2 := isSmoothFunctionFamily_norm_sq hφ
  have h1 := le_mul_metricLaplacian_tube hdir hn hv hb hT hν hp hr hz r
  have hX : IsSmoothFunctionFamily
      (smoothNorm fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) :=
    isSmoothFunctionFamily_smoothNorm (((isSmoothFunctionFamily_antiSelfDual hdir
      ha).const_smul r).clm_comp imQCLM)
  have h2 := smoothNorm_sq (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
  have h3 := smoothNorm_pos (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t (T p)
  rw [imQ_smul, norm_smul, Real.norm_of_nonneg hr] at h2
  have h5 := pathLaplacian_norm_sq (he := he) (u := u) hdir hn ha hφ t (T p)
  rw [← metricLaplacian_tube (he := he) hν hp, ← gradientNorm_sq,
    covariantLaplacian_eq hdir hn hz, laplacianRemainder_tube hν hp hT, add_zero, inner_smul_right,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h5
  have h6 := (abs_le.1 (abs_real_inner_le_norm ((z t).2 (T p))
    (imQ (v (T p)) * (z t).2 (T p) * imQ (direction he u (T p))))).1
  rw [norm_mul, norm_mul, norm_imQ (hv1 _), norm_imQ (hn _), one_mul, mul_one] at h6
  have f1 : IsSmoothFunctionFamily fun t y => r ^ 2 * ‖(z t).2 y‖ ^ 2 := hφ2.const_smul (r ^ 2)
  have f2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => r ^ 2 := contMDiff_const
  have h7 : tubeExcess he u r z = fun t y =>
      smoothNorm (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t y +
        r ^ 2 * ‖(z t).2 y‖ ^ 2 - r ^ 2 := by
    funext t y
    rw [tubeExcess]
    ring
  have h8 := mul_le_mul_of_nonneg_left h6 hr
  rw [h7, metricLaplacian_sub he (hX.add f1) f2, metricLaplacian_add he hX f1,
    metricLaplacian_const_mul he hφ2, metricLaplacian_const, sub_zero]
  refine le_trans (le_of_eq ?_) (le_of_excess_laplacians hr h3 h2 (sq_nonneg ‖(z t).2 (T p)‖)
    (sq_nonneg _) h1 ?_)
  · ring
  · rw [h5]
    linarith

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hT : T.IsAdapted he u v b) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  [CompactSpace Y] [T2Space Y]

include hdir hn hv hv1 hb hT hν in
/-- **In flat tubes** the anti-self-dual curvature is at most `r (1 - |α|²)`, up to a constant. -/
theorem exists_tube_norm_antiSelfDual_le [MeasurableSpace Y] [BorelSpace Y] (E : ℝ) {d : ℝ}
    (hd : d < T.radius) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z →
      ∀ s (p : ℝ × ℂ), ‖p.2‖ ≤ d → ‖imQ (antiSelfDual he u (fun t => (z t).1) s (T p))‖ ≤
        r * (1 - ‖alphaPath he u v z s (T p)‖ ^ 2) + K := by
  obtain ⟨A, hA, hAU, hdA⟩ := T.exists_isCompact hd
  obtain ⟨C, hC, H⟩ := exists_le_of_le_metricLaplacian_inside he (T.isOpen_image he le_rfl) hA hAU
  obtain ⟨l, hl, h1⟩ := exists_isThickPath_bounds (he := he) hdir hn hv hv1 hb E
  obtain ⟨κ, hκ, h2⟩ := exists_norm_antiSelfDual_le (he := he) hdir hn hv hv1 hb E
  obtain ⟨κ', hκ', h3⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  set V := (frameVolume e).real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  set a := 2 * κ + 2 * κ'
  set c := a * l + 3 + 2 * κ + 2 * κ' ^ 2
  refine ⟨l + κ + κ' + 1 + C * (a * |E| + c * V + 6), by positivity,
    fun r hr z hz s p hp => ?_⟩
  have hC0 : 0 ≤ C * (a * |E| + c * V + 6) := by positivity
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB⟩ := hz.exists_le
  have hφ t y := (h1 r (by linarith) z hz t y).1
  have hX := h2 r (by linarith) z (max B (l * r)) hz.toIsPath
    (fun t y => le_max_of_le_left (hB t y).1)
    (fun t y k => le_max_of_le_right ((h1 r (by linarith) z hz t y).2.1 k)) hz.mass_le
  have hβ := h3 r (by linarith) z B hz.toIsPath fun t y => (hB t y).1
  have hS : IsSmoothFunctionFamily fun t y => smoothPositivePart (tubeExcess he u r z t y) := by
    have := isSmoothFunctionFamily_tubeExcess (he := he) (r := r) hdir hz.smooth
    exact (isSmoothFunctionFamily_sqrt_one_add_sq this).add this
  have hle (t : ℝ) (y : Y) : smoothPositivePart (tubeExcess he u r z t y) ≤
      a * r * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) + c * r := by
    have e1 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
    have e2 := smoothNorm_sq (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) t y
    rw [imQ_smul, norm_smul, Real.norm_of_nonneg hr0.le] at e2
    have e3 := mul_le_mul_of_nonneg_left (hφ t y) hr0.le
    rw [e1, mul_one_add, mul_div_cancel₀ _ hr0.ne'] at e3
    have e4 : 0 ≤ r * ‖betaPath he u v z t y‖ ^ 2 := by positivity
    have e5 : 0 ≤ r * ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ := by positivity
    rw [tubeExcess, e1]
    exact smoothPositivePart_le_of_bounds hκ.le hκ'.le hl.le (by linarith)
      (abs_le_of_sq_le_sq' (by linarith) (by linarith)).2 (by linarith) (hX t y) (hβ t y)
  have key := H _ hS (fun t y => (smoothPositivePart_pos _).le) ⟨a * r * r + c * r, fun t y => by
    refine (hle t y).trans ?_
    gcongr
    exact mul_le_of_le_one_right hr0.le (by linarith [sq_nonneg ‖alphaPath he u v z t y‖])⟩
    (6 * r) (a * r * |E| + c * r * V) (by positivity) (fun t y hy => ?_) (fun s => ?_) s (T p)
    (hdA p hp)
  · have e1 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 s (T p)
    have e2 := smoothNorm_sq (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) s (T p)
    have e3 := smoothNorm_pos (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) s
      (T p)
    rw [imQ_smul, norm_smul, Real.norm_of_nonneg hr0.le] at e2
    have e4 : r * ‖imQ (antiSelfDual he u (fun t => (z t).1) s (T p))‖ ≤
        smoothNorm (fun t y => imQ (r • antiSelfDual he u (fun t => (z t).1) t y)) s (T p) :=
      (abs_le_of_sq_le_sq' (by linarith) e3.le).2
    have e5 := (two_mul_le_smoothPositivePart _).trans key
    rw [tubeExcess, e1] at e5
    have e6 : 0 ≤ r ^ 2 * ‖betaPath he u v z s (T p)‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hr0
    have e7 : 0 ≤ r * (l + κ + κ' + 1) := by positivity
    have e8 := mul_nonneg hr0.le hC0
    linarith
  · obtain ⟨p', hp', rfl⟩ := hy
    have e1 := neg_le_of_smoothPositivePart (by positivity)
      (le_metricLaplacian_tubeExcess hdir hn hv hv1 hb hT hν hp' hr0.le (hz.isPathAt t (T p')))
      (mul_metricLaplacian_le_smoothPositivePart he
        (isSmoothFunctionFamily_tubeExcess (he := he) (r := r) hdir hz.smooth) t (T p'))
    have e2 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left ((hφ t (T p')).trans (add_le_add_right e2 1)) hr0.le]
  · refine (integral_le_of_le_mul_add he hS.continuous ((continuous_const.mul
      (continuous_const.sub (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath
        (he := he) hdir hv hz.smooth)).continuous))) (by linarith) le_rfl (by positivity)
      (by positivity) (fun t _ y => hle t y) (hz.mass_le s)).trans ?_
    gcongr
    exact le_abs_self E

end SeibergWitten.VortexPosition
