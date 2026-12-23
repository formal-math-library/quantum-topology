/-
Stretching the tube about the long orbit of an ellipsoid.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TorusMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The stretch

The lines about the long orbit of an ellipsoid are stretched such that the length of the orbit
changes by a factor. In a box nothing moves. The circles about the orbit turn, and the contact form
changes by a multiple of `dt`.

## Main results

* `SeibergWitten.HeegaardPlug.exists_stretch`.
-/

open Complex Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Waves**: periodic functions of long periods which are `-t` near the origin. Elsewhere they
grow slowly. -/
private theorem exists_wave : ∃ K : ℝ, ∀ δ > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ S : ℝ → ℝ,
    ContDiff ℝ ∞ S ∧ Periodic S n ∧ (∀ t ∈ Icc (-2) 5, S t = -t) ∧ (∀ t, deriv S t ∈ Icc (-1) δ) ∧
      ∀ t, |deriv (deriv S) t| ≤ K := by
  let ψ (y : ℝ) : ℝ := Real.smoothTransition (y - 245)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ'.continuous.continuousOn (s := Icc 0 246))
  refine ⟨2 * (C * 150), fun δ hδ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (12 * (1 + δ) / δ)
  refine ⟨max n₀ 24, fun n hn => ?_⟩
  have hn1 : (24 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn2 : 12 * (1 + δ) / δ ≤ n := hn₀.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  let θ (t : ℝ) : ℝ := 2 * π * (t - 3 / 2) / n
  let Y (t : ℝ) : ℝ := n ^ 2 * (1 - Real.cos (θ t))
  have hY : ContDiff ℝ ∞ Y := by fun_prop
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hθ t : HasDerivAt θ (2 * π / n) t := by
    simpa using (((hasDerivAt_id t).sub_const (3 / 2)).const_mul (2 * π)).div_const (n : ℝ)
  have hY' t : HasDerivAt Y (2 * π * (n * Real.sin (θ t))) t :=
    (((hθ t).cos.const_sub 1).const_mul ((n : ℝ) ^ 2)).congr_deriv (by field_simp)
  have hYp : Periodic Y n := fun t => by
    have h1 : θ (t + n) = θ t + 2 * π := by
      simp only [θ]
      field_simp
      ring
    simp only [Y]
    rw [h1, Real.cos_add_two_pi]
  have hw : ContDiff ℝ ∞ (ψ ∘ Y) := hψ.comp hY
  have hw1 t : ψ (Y t) ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hnear t (ht : t ∈ Icc (-2) 5) : ψ (Y t) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ t)
    have h2 : Y t ≤ 2 * π ^ 2 * (t - 3 / 2) ^ 2 := by
      calc Y t ≤ n ^ 2 * (θ t ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by
            simp only [θ]
            field_simp
    have h3 : (t - 3 / 2) ^ 2 ≤ 49 / 4 := by nlinarith [ht.1, ht.2]
    have h4 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith [sq_nonneg (t - 3 / 2)]
  have hfar t (ht : |t - 3 / 2| ∈ Icc (6 : ℝ) (n / 2)) : ψ (Y t) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h0 : |θ t| ≤ π := by
      simp only [θ]
      rw [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, Nat.abs_cast, div_le_iff₀ (by positivity)]
      nlinarith [ht.2, Real.pi_pos]
    have h1 := Real.cos_le_one_sub_mul_cos_sq h0
    have h2 : 8 * (t - 3 / 2) ^ 2 ≤ Y t := by
      calc _ = n ^ 2 * (2 / π ^ 2 * θ t ^ 2) := by
            simp only [θ]
            field_simp
            ring
        _ ≤ Y t := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 36 ≤ (t - 3 / 2) ^ 2 := by
      rw [← sq_abs]
      nlinarith [ht.1]
    linarith
  let M : ℝ := ∫ t in (0 : ℝ)..n, ψ (Y t)
  have hwi a b : IntervalIntegrable (fun t => ψ (Y t)) volume a b :=
    hw.continuous.intervalIntegrable _ _
  have hwp : Periodic (fun t => ψ (Y t)) n := hYp.comp ψ
  have hM : n - 12 ≤ M := by
    have h1 : M = ∫ t in (3 / 2 - n / 2 : ℝ)..(3 / 2 + n / 2), ψ (Y t) := by
      have h2 := hwp.intervalIntegral_add_eq 0 (3 / 2 - n / 2 : ℝ)
      rwa [zero_add, show (3 / 2 - n / 2 + n : ℝ) = 3 / 2 + n / 2 by ring] at h2
    have h2 : ∫ t in (3 / 2 - n / 2 : ℝ)..(-9 / 2), ψ (Y t) = n / 2 - 6 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1) fun t ht => hfar t ?_]
      · simp
        ring
      · rw [uIcc_of_le (by linarith)] at ht
        rw [abs_of_nonpos (by linarith [ht.2])]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h3 : ∫ t in (15 / 2 : ℝ)..(3 / 2 + n / 2), ψ (Y t) = n / 2 - 6 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1) fun t ht => hfar t ?_]
      · simp
        ring
      · rw [uIcc_of_le (by linarith)] at ht
        rw [abs_of_nonneg (by linarith [ht.1])]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 : 0 ≤ ∫ t in (-9 / 2 : ℝ)..(15 / 2), ψ (Y t) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => (hw1 t).1
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hwi _ (15 / 2)) (hwi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hwi _ (-9 / 2)) (hwi _ _), h2, h3]
    linarith
  have hM0 : 0 < M := by linarith
  let s (t : ℝ) : ℝ := n / M * ψ (Y t) - 1
  have hs : ContDiff ℝ ∞ s := by fun_prop
  let S (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, s u
  have hS' t : HasDerivAt S (s t) t := (hs.continuous.integral_hasStrictDerivAt _ t).hasDerivAt
  have hS'' : deriv S = s := funext fun t => (hS' t).deriv
  have hS : ContDiff ℝ ∞ S := contDiff_infty_iff_deriv.2
    ⟨fun t => (hS' t).differentiableAt, by rwa [hS'']⟩
  refine ⟨S, hS, fun t => ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · have h1 : Periodic s n := fun t => by
      simp only [s]
      rw [hYp]
    have h2 := h1.intervalIntegral_add_eq_add 0 t fun a b => hs.continuous.intervalIntegrable a b
    refine h2.trans (add_eq_left.2 ?_)
    rw [zero_add, intervalIntegral.integral_sub ((hwi _ _).const_mul _) (by simp),
      intervalIntegral.integral_const_mul]
    change n / M * M - _ = 0
    rw [div_mul_cancel₀ _ hM0.ne']
    simp
  · have h1 : S t = ∫ _ in (0 : ℝ)..t, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h2 : u ∈ Icc (-2) 5 := uIcc_subset_Icc (by norm_num) ht hu
      simp only [s]
      rw [hnear u h2]
      ring
    rw [h1]
    simp
  · rw [hS'']
    have h1 : n / M ≤ 1 + δ := by
      rw [div_le_iff₀ hM0]
      rw [div_le_iff₀ hδ] at hn2
      nlinarith
    have h2 : 0 ≤ n / M := by positivity
    constructor
    · have h3 := mul_nonneg h2 (hw1 t).1
      simp only [s]
      linarith
    · have h3 := mul_le_mul h1 (hw1 t).2 (hw1 t).1 (by linarith)
      simp only [s]
      linarith
  · have h1 := (((hψ.differentiable (by simp) (Y t)).hasDerivAt.comp t (hY' t)).const_mul
      (n / M)).sub_const 1
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
    have h2 : |n / M| ≤ 2 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ hM0]
      linarith
    have h3 : |deriv ψ (Y t) * (2 * π * (n * Real.sin (θ t)))| ≤ C * 150 := by
      rcases le_or_gt (Y t) 246 with h4 | h4
      · have h5 : 0 ≤ Y t := mul_nonneg (by positivity) (by linarith [Real.cos_le_one (θ t)])
        have h6 : (n * Real.sin (θ t)) ^ 2 ≤ 23 ^ 2 := by
          have h7 : (n * Real.sin (θ t)) ^ 2 = Y t * (1 + Real.cos (θ t)) := by
            simp only [Y]
            rw [mul_pow, Real.sin_sq]
            ring
          rw [h7]
          nlinarith [Real.cos_le_one (θ t)]
        have h7 := abs_le_of_sq_le_sq h6 (by norm_num)
        rw [abs_mul]
        refine mul_le_mul (hC _ ⟨h5, h4⟩) ?_ (abs_nonneg _) hC0
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg (n * Real.sin (θ t))]
      · have h5 : ψ =ᶠ[𝓝 (Y t)] fun _ => 1 := by
          filter_upwards [lt_mem_nhds h4] with y hy
          exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [h5.deriv_eq, deriv_const, zero_mul, abs_zero]
        positivity
    rw [hS'', show deriv s t = _ from h1.deriv, abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) two_pos.le

/-- A function whose derivative is at least a half is a bijection. -/
private theorem bijective_of_half_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 1 / 2 ≤ f' t) : Bijective f := by
  have h1 : StrictMono f := strictMono_of_hasDerivAt_pos hf fun t => by linarith [h t]
  have h2 : Monotone fun t => f t - t / 2 :=
    monotone_of_hasDerivAt_nonneg (fun t => (hf t).sub ((hasDerivAt_id t).div_const 2))
      fun t => by simpa using h t
  refine ⟨h1.injective, Continuous.surjective
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt) ?_ ?_⟩
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right _ (f 0) (tendsto_id.atTop_div_const two_pos))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h3 := h2 ht
    simp only [id] at h3 ⊢
    linarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_right _ (f 0) (tendsto_id.atBot_div_const two_pos))
    filter_upwards [eventually_le_atBot 0] with t ht
    have h3 := h2 ht
    simp only [id] at h3 ⊢
    linarith

/-- **Diffeomorphisms from angles and heights**: the points of a circle turn by the same angle, and
the heights grow along the lines. -/
private theorem exists_diffeomorph {a R R' : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hR : ContDiff ℝ ∞ R) (hR' : ∀ x t, HasDerivAt (fun t => R (x, t)) (R' (x, t)) t)
    (h : ∀ x t, 0 ≤ x → 1 / 2 ≤ R' (x, t)) :
    ∃ g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ), ∀ p : ℂ × ℝ,
      g p = (exp (a (‖p.1‖ ^ 2 / 4, p.2) * I) * p.1, R (‖p.1‖ ^ 2 / 4, p.2)) := by
  let ξ (p : ℂ × ℝ) : ℝ × ℝ := (‖p.1‖ ^ 2 / 4, p.2)
  have hξ : ContDiff ℝ ∞ ξ := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => ‖p.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
    fun_prop
  let G (p : ℂ × ℝ) : ℂ × ℝ := (exp (a (ξ p) * I) * p.1, R (ξ p))
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p => ((a (ξ p) : ℝ) : ℂ) := ofRealCLM.contDiff.comp (ha.comp hξ)
    exact ((h1.mul contDiff_const).cexp.mul contDiff_fst).prodMk (hR.comp hξ)
  have hn p : ‖(G p).1‖ = ‖p.1‖ := by
    change ‖exp (a (ξ p) * I) * p.1‖ = _
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hRb {x : ℝ} (hx : 0 ≤ x) : Bijective fun t => R (x, t) :=
    bijective_of_half_le (hR' x) fun t => h x t hx
  have hb : Bijective G := by
    refine ⟨fun p p' hp => ?_, fun p => ?_⟩
    · have h1 : ‖p.1‖ = ‖p'.1‖ := by rw [← hn p, hp, hn]
      have h2 : p.2 = p'.2 := by
        refine (hRb (x := ‖p.1‖ ^ 2 / 4) (by positivity)).1 ?_
        have h3 : R (ξ p) = R (ξ p') := congrArg Prod.snd hp
        simpa only [ξ, ← h1] using h3
      have h3 : ξ p = ξ p' := Prod.ext (by simp only [ξ, h1]) h2
      have h4 : exp (a (ξ p) * I) * p.1 = exp (a (ξ p') * I) * p'.1 := congrArg Prod.fst hp
      rw [h3] at h4
      exact Prod.ext (mul_left_cancel₀ (Complex.exp_ne_zero _) h4) h2
    · obtain ⟨t, ht⟩ := (hRb (x := ‖p.1‖ ^ 2 / 4) (by positivity)).2 p.2
      have h1 : ξ (exp (-(a (‖p.1‖ ^ 2 / 4, t) * I)) * p.1, t) = (‖p.1‖ ^ 2 / 4, t) := by
        have h2 := norm_exp_ofReal_mul_I (-a (‖p.1‖ ^ 2 / 4, t))
        push_cast at h2
        simp only [ξ]
        rw [← neg_mul, norm_mul, h2, one_mul]
      refine ⟨(exp (-(a (‖p.1‖ ^ 2 / 4, t) * I)) * p.1, t), ?_⟩
      simp only [G]
      rw [h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      exact Prod.ext rfl ht
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ G := by
    intro p
    have hi : Injective (fderiv ℝ G p) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hG1 := (hG.differentiable (by simp) p).hasFDerivAt
      have hξ1 := (hξ.differentiable (by simp) p).hasFDerivAt
      have ha1 := ((ha.differentiable (by simp) (ξ p)).hasFDerivAt.comp p hξ1)
      have hR1 := ((hR.differentiable (by simp) (ξ p)).hasFDerivAt.comp p hξ1)
      have h1 : (fderiv ℝ ξ p v).1 = 0 := by
        have h2 : (fun p => (ξ p).1) ∘ G = fun p => (ξ p).1 := funext fun p => by
          simp only [comp_apply, ξ, hn]
        have h3 : Differentiable ℝ fun p => (ξ p).1 := hξ.fst.differentiable (by simp)
        have h4 := congrArg (fun f => fderiv ℝ f p v) h2
        rw [fderiv_comp p (h3 _) hG1.differentiableAt, ContinuousLinearMap.comp_apply, hv,
          map_zero, hξ1.fst.fderiv] at h4
        exact h4.symm
      have h2 : (fderiv ℝ ξ p v).2 = v.2 := by
        have h3 := hξ1.snd.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ))
        exact congrArg (fun A => A v) h3
      have h3 : fderiv ℝ R (ξ p) (0, 1) = R' (ξ p) := by
        have h6 : HasDerivAt (fun t : ℝ => ((ξ p).1, t)) (0, 1) (ξ p).2 :=
          (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
        exact ((hR.differentiable (by simp) (ξ p)).hasFDerivAt.comp_hasDerivAt_of_eq _ h6
          rfl).unique (hR' _ _)
      have h4 : v.2 = 0 := by
        have h6 : fderiv ℝ ξ p v = v.2 • (0, 1) := Prod.ext (by simp [h1]) (by simp [h2])
        have h7 := hG1.snd.unique hR1
        have h8 : (fderiv ℝ G p v).2 = fderiv ℝ R (ξ p) (fderiv ℝ ξ p v) :=
          congrArg (fun A => A v) h7
        rw [hv, h6, map_smul, h3] at h8
        refine (mul_eq_zero.1 h8.symm).resolve_right ?_
        have h9 := h (ξ p).1 (ξ p).2 (by positivity)
        exact (one_half_pos.trans_le h9).ne'
      have h5 : fderiv ℝ ξ p v = 0 := Prod.ext h1 (h2.trans h4)
      have h6 := hG1.fst.unique (((ofRealCLM.hasFDerivAt.comp p ha1).mul_const I).cexp.mul
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ)))
      have h7 : v.1 = 0 := by simpa [hv, h5] using congrArg (fun A => A v) h6
      exact Prod.ext h7 h4
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => hG.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G p).toLinearMap)).1 hi⟩
  exact ⟨hl.diffeomorphOfBijective hb, fun p => rfl⟩

/-- The contact form changes by a multiple of the length of the lines. -/
private theorem flatForm_stretch {P S : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hS : ContDiff ℝ ∞ S) {θ : ℝ}
    {g : ℂ × ℝ → ℂ × ℝ} (hgd : ContDiff ℝ ∞ g) (hg : ∀ p : ℂ × ℝ, g p =
      (exp ((2 * π * θ * (deriv P (‖p.1‖ ^ 2 / 4) * S p.2 - p.2) : ℝ) * I) * p.1,
        p.2 + θ * (p.2 + (P (‖p.1‖ ^ 2 / 4) - ‖p.1‖ ^ 2 / 4 * deriv P (‖p.1‖ ^ 2 / 4)) * S p.2)))
    (p v : ℂ × ℝ) : flatForm (g p) ![fderiv ℝ g p v] = flatForm p ![v] +
      θ * (1 - ‖p.1‖ ^ 2 / 4 + P (‖p.1‖ ^ 2 / 4) * deriv S p.2) * v.2 := by
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
  have hX := (((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).div_const 4).differentiable (by simp)
    p.1).hasFDerivAt
  have hγ1 : HasDerivAt (fun s : ℝ => p.1 + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v.1).const_add p.1
  have hγ2 : HasDerivAt (fun s : ℝ => p.2 + s * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hX1 := hX.comp_hasDerivAt_of_eq 0 hγ1 (by simp)
  set x := ‖p.1‖ ^ 2 / 4 with hx
  set x' := fderiv ℝ (fun q : ℂ => ‖q‖ ^ 2 / 4) p.1 v.1
  have hP0 := ((hP.differentiable (by simp) x).hasDerivAt).comp_of_eq 0 hX1 (by simp [hx])
  have hP1 := ((hP'.differentiable (by simp) x).hasDerivAt).comp_of_eq 0 hX1 (by simp [hx])
  have hS1 := ((hS.differentiable (by simp) p.2).hasDerivAt).comp_of_eq 0 hγ2 (by simp)
  have ha1 := (((hP1.mul hS1).sub hγ2).const_mul (2 * π * θ)).ofReal_comp.mul_const I
  have h1 := ha1.cexp.mul hγ1
  have h2 := hγ2.add ((hγ2.add ((hP0.sub (hX1.mul hP1)).mul hS1)).const_mul θ)
  have h3 := ((hgd.differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (hγ1.prodMk hγ2) (by simp))
  have h4 := h3.unique ((h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun s => hg _))
  simp only [comp_apply, Pi.mul_apply, Pi.sub_apply, ofReal_zero, zero_mul, add_zero, ← hx] at h4
  have h5 (a b : ℝ) : (conj (exp (a * I) * p.1) * (exp (a * I) * (b * I) * p.1 +
      exp (a * I) * v.1)).im = 4 * x * b + (conj p.1 * v.1).im := by
    have h6 : conj (exp (a * I)) * exp (a * I) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I, mul_neg,
        neg_add_cancel, Complex.exp_zero]
    have h7 : conj p.1 * p.1 = (4 * x : ℝ) := by
      rw [conj_mul', hx]
      push_cast
      ring
    have h8 : conj (exp (a * I) * p.1) * (exp (a * I) * (b * I) * p.1 + exp (a * I) * v.1) =
        (4 * x * b : ℝ) * I + conj p.1 * v.1 := by
      rw [map_mul]
      push_cast at h7 ⊢
      linear_combination conj p.1 * (b * I * p.1 + v.1) * h6 + b * I * h7
    rw [h8, add_im, im_ofReal_mul, I_im, mul_one]
  rw [h4, hg, flatForm_apply, flatForm_apply]
  simp only [← hx]
  rw [h5]
  field_simp
  ring

/-- **The stretch**: a diffeomorphism from the ellipsoid of an integer `n` to that of `n (1 + θ)`.
It changes the contact form by `θ σ (1 - ‖q‖² / 4) dt`, and it is the identity in the still box. -/
theorem exists_stretch : ∃ K θ₀ : ℝ, 0 < θ₀ ∧ ∀ δ > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ σ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ p, σ p ∈ Icc 0 (1 + δ)) ∧ (∀ p, ‖fderiv ℝ σ p‖ ≤ K) ∧
      ∀ θ ∈ Icc (-θ₀) θ₀, ∃ g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ),
        IsTorusMap n (n * (1 + θ)) g ∧ (∀ p ∈ stillBox, g p = p) ∧
        ∀ p v : ℂ × ℝ, flatForm (g p) ![fderiv ℝ g p v] =
          flatForm p ![v] + θ * σ p * (1 - ‖p.1‖ ^ 2 / 4) * v.2 := by
  let η (x : ℝ) : ℝ := Real.smoothTransition (5 - 25 * x)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hη1 x : η x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη0 {x : ℝ} (hx : 1 / 5 < x) : η =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hη2 {x : ℝ} (hx : x < 4 / 25) : η =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  let P (x : ℝ) : ℝ := (1 - x) * η x
  have hP : ContDiff ℝ ∞ P := by fun_prop
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
  let c (x : ℝ) : ℝ := P x - x * deriv P x
  have hc : ContDiff ℝ ∞ c := hP.sub (contDiff_id.mul hP')
  have hP0 {x : ℝ} (hx : 1 / 5 < x) : deriv P x = 0 ∧ c x = 0 := by
    have h1 : P =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hη0 hx] with y hy
      simp only [P]
      rw [hy, mul_zero]
    have h2 : deriv P x = 0 := by rw [h1.deriv_eq, deriv_const]
    refine ⟨h2, ?_⟩
    simp only [c]
    rw [h2, h1.self_of_nhds, mul_zero, sub_zero]
  have hP1 {x : ℝ} (hx : x < 4 / 25) : deriv P x = -1 ∧ c x = 1 := by
    have h1 : P =ᶠ[𝓝 x] fun x => 1 - x := by
      filter_upwards [hη2 hx] with y hy
      simp only [P]
      rw [hy, mul_one]
    have h2 : deriv P x = -1 := by
      rw [h1.deriv_eq]
      simp
    refine ⟨h2, ?_⟩
    simp only [c]
    rw [h2, h1.self_of_nhds]
    ring
  obtain ⟨C₀, hC₀, hcC⟩ : ∃ C₀ ≥ 0, ∀ x ≥ 0, |c x| ≤ C₀ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuous.continuousOn (s := Icc 0 1))
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    rcases le_or_gt x 1 with h1 | h1
    · exact (hC x ⟨hx, h1⟩).trans (le_max_left _ _)
    · rw [(hP0 (by linarith)).2, abs_zero]
      exact le_max_right _ _
  let w (q : ℂ) : ℝ := η (‖q‖ ^ 2 / 4)
  have hw : ContDiff ℝ ∞ w := hη.comp ((contDiff_norm_sq ℝ).div_const 4)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ q, ‖fderiv ℝ w q‖ ≤ C₁ := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hw.continuous_fderiv (by simp)).continuousOn
    refine ⟨max C 0, fun q => ?_⟩
    rcases le_or_gt ‖q‖ 1 with h1 | h1
    · exact (hC q (mem_closedBall_zero_iff.2 h1)).trans (le_max_left _ _)
    · have h2 : w =ᶠ[𝓝 q] fun _ => 0 := by
        have h3 : Continuous fun q : ℂ => ‖q‖ ^ 2 / 4 := by fun_prop
        filter_upwards [h3.continuousAt.eventually (hη0 (x := ‖q‖ ^ 2 / 4) (by nlinarith))]
          with q' hq' using hq'
      rw [h2.fderiv_eq]
      simp
  obtain ⟨K, hK⟩ := exists_wave
  refine ⟨K + C₁, 1 / (2 * (1 + C₀)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hK (min δ 1) (by positivity)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by
    have h : 1 ≤ n := (le_max_right _ _).trans hn
    positivity
  obtain ⟨S, hS, hSn, hSt, hS', hS''⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hSd : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.1 hS).2
  let σ (p : ℂ × ℝ) : ℝ := 1 + w p.1 * deriv S p.2
  have hσ : ContDiff ℝ ∞ σ := by fun_prop
  have hS1 t : |deriv S t| ≤ 1 := abs_le.2 ⟨(hS' t).1, (hS' t).2.trans (min_le_right _ _)⟩
  refine ⟨σ, hσ, fun p => ?_, fun p => ?_, fun θ hθ => ?_⟩
  · have h1 := hη1 (‖p.1‖ ^ 2 / 4)
    have h2 := hS' p.2
    have h3 := min_le_left δ 1
    simp only [σ, w]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := ((hw.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
      ((hSd.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)
    rw [show fderiv ℝ σ p = _ from (h1.const_add 1).fderiv]
    have h2 : ‖w p.1‖ ≤ 1 := abs_le.2 ⟨by linarith [(hη1 (‖p.1‖ ^ 2 / 4)).1], (hη1 _).2⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul]
      refine (mul_le_mul h2 (mul_le_mul (hS'' p.2) (ContinuousLinearMap.norm_snd_le ..)
        (norm_nonneg _) ((abs_nonneg _).trans (hS'' 0))) (by positivity) zero_le_one).trans_eq ?_
      rw [one_mul, mul_one]
    · rw [norm_smul]
      refine (mul_le_mul (hS1 p.2) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hC₁ p.1) (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _)
          ((norm_nonneg _).trans (hC₁ 0)))) (norm_nonneg _) zero_le_one).trans_eq ?_
      rw [one_mul, mul_one]
  have hR' (x t : ℝ) : HasDerivAt (fun t => t + θ * (t + c x * S t))
      (1 + θ * (1 + c x * deriv S t)) t :=
    (hasDerivAt_id t).add (((hasDerivAt_id t).add
      ((hS.differentiable (by simp) t).hasDerivAt.const_mul _)).const_mul _)
  obtain ⟨g, hg⟩ := exists_diffeomorph (a := fun z => 2 * π * θ * (deriv P z.1 * S z.2 - z.2))
    (R := fun z => z.2 + θ * (z.2 + c z.1 * S z.2))
    (R' := fun z => 1 + θ * (1 + c z.1 * deriv S z.2))
    (by fun_prop) (by fun_prop) hR' fun x t hx => by
      have h1 : |θ * (1 + c x * deriv S t)| ≤ 1 / (2 * (1 + C₀)) * (1 + C₀) := by
        rw [abs_mul]
        refine mul_le_mul (abs_le.2 hθ) ?_ (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans (add_le_add (by simp) ?_)
        rw [abs_mul]
        exact (mul_le_mul (hcC x hx) (hS1 t) (abs_nonneg _) hC₀).trans_eq (mul_one _)
      rw [show 1 / (2 * (1 + C₀)) * (1 + C₀) = 1 / 2 by field_simp] at h1
      linarith [(abs_le.1 h1).1]
  refine ⟨g, ⟨fun p => ?_, fun p hp => ?_⟩, fun p hp => ?_, fun p v => ?_⟩
  · have h1 : exp (-(2 * π * n * I)) = 1 := by
      rw [Complex.exp_neg, inv_eq_one]
      exact Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩
    push_cast
    rw [h1, one_mul, hg, hg]
    simp only
    rw [hSn, ← mul_assoc, ← Complex.exp_add]
    refine Prod.ext (congrArg (· * p.1) (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩)) ?_
    · push_cast
      ring
    · simp only
      ring
  · have h1 := hP0 (x := ‖p.1‖ ^ 2 / 4) (by nlinarith)
    rw [hg, h1.1, h1.2, mul_div_cancel_left₀ _ hn0]
    refine Prod.ext (congrArg (exp · * p.1) ?_) ?_
    · have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      push_cast
      rw [mul_div_cancel_left₀ _ h2]
      ring
    · simp only
      ring
  · have h1 : ‖p.1‖ < 4 / 5 := by
      have h := norm_sub_norm_le p.1 (1 / 2)
      have h2 := mem_ball_iff_norm.1 hp.1
      norm_num at h h2
      linarith
    have h2 := hP1 (x := ‖p.1‖ ^ 2 / 4) (by nlinarith [norm_nonneg p.1])
    rw [hg, h2.1, h2.2, hSt p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩]
    simp
  · rw [flatForm_stretch hP hS g.contMDiff.contDiff hg]
    simp only [σ, w, P]
    ring

end SeibergWitten.HeegaardPlug
