/-
Equations on a closed three-manifold without solutions that grow slowly.
-/
import Canon.Lemmas.MonopoleFloer.Tower.CurlFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarGap

/-!
# Solutions that grow slowly

A path of one-forms that moves by minus its curl consists of closed forms if it decays at both ends
after multiplication by an exponential function.  The equation `B'' = d* d B + ρ ∫ ρ B` of the gauge
directions that are orthogonal to the gauge orbits has no solution that grows less than every
exponential.

## Main results

* `MonopoleFloer.tendsto_exp_mul_integral`: integrals of paths of functions that grow slowly.
* `MonopoleFloer.frameCurl_eq_zero_of_weighted`: the flow of the curl.
* `MonopoleFloer.eq_zero_of_codifferential`: the equation of the gauge directions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Asymptotics FurtherProofs.MonopoleKnot
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace MonopoleFloer

/-- A function that is not negative and grows less than every exponential at both ends vanishes if
its second derivative is at least a positive multiple of it. -/
private theorem eq_zero_of_mul_le_deriv_deriv {E E' E'' : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (h1 : ∀ t, HasDerivAt E (E' t) t) (h2 : ∀ t, HasDerivAt E' (E'' t) t) (h0 : ∀ t, 0 ≤ E t)
    (h : ∀ t, k * E t ≤ E'' t)
    (hb : ∀ η > 0, Tendsto (fun t => Real.exp (η * t) * E t) atBot (𝓝 0))
    (ht : ∀ η > 0, Tendsto (fun t => Real.exp (-η * t) * E t) atTop (𝓝 0)) (t : ℝ) : E t = 0 := by
  set l := √k
  have hl : 0 < l := Real.sqrt_pos.2 hk
  have hl2 : l * l = k := Real.mul_self_sqrt hk.le
  have hexp (c t : ℝ) : HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  have hmono : Monotone E' := monotone_of_hasDerivAt_nonneg h2 fun t =>
    (mul_nonneg hk.le (h0 t)).trans (h t)
  have hF : Monotone fun t => Real.exp (l * t) * (E' t - l * E t) := by
    refine monotone_of_hasDerivAt_nonneg (fun t => (hexp l t).mul ((h2 t).sub ((h1 t).const_mul l)))
      fun t => ?_
    have h3 := mul_nonneg (Real.exp_pos (l * t)).le (sub_nonneg.2 (h t))
    rw [← hl2] at h3
    change 0 ≤ l * Real.exp (l * t) * (E' t - l * E t) + Real.exp (l * t) * (E'' t - l * E' t)
    linarith
  have h3 (t : ℝ) : -E (t - 1) ≤ E' t := by
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope E E' (sub_one_lt t)
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
    rw [sub_sub_cancel, div_one] at hc'
    linarith [hmono hc.2.le, h0 t]
  have h4 (t : ℝ) : 0 ≤ E' t - l * E t := by
    have h5 : Tendsto (fun s => Real.exp l * (Real.exp (l * (s - 1)) * E (s - 1)) +
        l * (Real.exp (l * s) * E s)) atBot (𝓝 0) := by
      simpa [sub_eq_add_neg] using (((hb l hl).comp (tendsto_atBot_add_const_right _ (-1)
        tendsto_id)).const_mul (Real.exp l)).add ((hb l hl).const_mul l)
    refine (mul_nonneg_iff_of_pos_left (Real.exp_pos (l * t))).1 (neg_nonpos.1
      (ge_of_tendsto h5 ((eventually_le_atBot t).mono fun s hs => ?_)))
    have h6 := mul_le_mul_of_nonneg_left (h3 s) (Real.exp_pos (l * s)).le
    have h7 : Real.exp (l * s) = Real.exp l * Real.exp (l * (s - 1)) := by
      rw [← Real.exp_add]
      ring_nf
    have h8 := hF hs
    beta_reduce at h8
    rw [← mul_assoc, ← h7]
    linarith
  have h5 : Monotone fun t => Real.exp (-l * t) * E t :=
    monotone_of_hasDerivAt_nonneg (fun t => (hexp (-l) t).mul (h1 t)) fun t => by
      have h6 := mul_nonneg (Real.exp_pos (-l * t)).le (h4 t)
      change 0 ≤ -l * Real.exp (-l * t) * E t + Real.exp (-l * t) * E' t
      linarith
  exact (nonpos_of_mul_nonpos_right (h5.ge_of_tendsto (ht l hl) t) (Real.exp_pos _)).antisymm (h0 t)

/-- Integrals of a path of functions which grows less than every exponential. -/
theorem tendsto_exp_mul_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : ℝ × Y → ℝ} (hf : ∀ η > 0, f =O[⊤] fun p => Real.exp (η * |p.1|)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t => Real.exp (η * t) * ∫ y, f (t, y) ∂μ) atBot (𝓝 0) ∧
      Tendsto (fun t => Real.exp (-η * t) * ∫ y, f (t, y) ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBigO_top.1 (hf (η / 2) (half_pos hη))
  have h1 (t : ℝ) : ‖∫ y, f (t, y) ∂μ‖ ≤ C * Real.exp (η / 2 * |t|) * μ.real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun y => by simpa using hC (t, y))
  have h2 : Tendsto (fun t => Real.exp (η / 2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (half_pos hη))
  have h3 : Tendsto (fun t => Real.exp (-(η / 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 (half_pos hη)))
  constructor
  · refine squeeze_zero_norm' ((eventually_le_atBot 0).mono fun t ht => ?_)
      (by simpa only [zero_mul] using h2.mul_const (C * μ.real univ))
    have h4 := mul_le_mul_of_nonneg_left (h1 t) (Real.exp_pos (η * t)).le
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine h4.trans_eq ?_
    rw [abs_of_nonpos ht, show Real.exp (η / 2 * t) = Real.exp (η * t) * Real.exp (η / 2 * -t) by
      rw [← Real.exp_add]; ring_nf]
    ring
  · refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_)
      (by simpa only [zero_mul] using h3.mul_const (C * μ.real univ))
    have h4 := mul_le_mul_of_nonneg_left (h1 t) (Real.exp_pos (-η * t)).le
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine h4.trans_eq ?_
    rw [abs_of_nonneg ht, show Real.exp (-(η / 2) * t) = Real.exp (-η * t) * Real.exp (η / 2 * t) by
      rw [← Real.exp_add]; ring_nf]
    ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- For a path of forms which moves by minus its curl the scalar product of the curls at two times
depends on the sum of the times only. -/
private theorem integral_frameCurl_eq {b : ℝ → Y → Fin 3 → ℝ} (hb : IsSmoothFunctionFamily b)
    (hb' : ∀ t y k, deriv (fun s => b s y k) t = -frameCurl he (fun i z => b t z i) k y)
    (r s t : ℝ) :
    ∫ y, ∑ k, frameCurl he (fun i z => b (r + t) z i) k y *
      frameCurl he (fun i z => b (s - t) z i) k y ∂frameVolume e =
      ∫ y, ∑ k, frameCurl he (fun i z => b r z i) k y *
        frameCurl he (fun i z => b s z i) k y ∂frameVolume e := by
  set c : ℝ → Y → Fin 3 → ℝ := fun t y k => frameCurl he (fun i z => b t z i) k y
  have hc (k : Fin 3) : IsSmoothFunctionFamily fun t y => c t y k :=
    isSmoothFunctionFamily_frameCurl he hb k
  have hct (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (c t) :=
    contMDiff_pi_space.2 fun k => (hc k).contMDiff t
  have hc' (t : ℝ) (y : Y) (k : Fin 3) : HasDerivAt (fun s => c s y k)
      (-frameCurl he (fun i z => c t z i) k y) t := by
    refine ((hc k).differentiableAt y t).hasDerivAt.congr_deriv ((deriv_frameCurl he hb k t y).trans
      (Eq.trans ?_ ((SeibergWitten.Cylinder.frameCurl_add_smul (he := he) (c := 0) contMDiff_const
        (hct t) (-1) k y).trans ?_)))
    · simp [hb', c]
    · simp [SeibergWitten.Cylinder.frameCurl_zero_form]
  have hi {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
      Integrable (fun y => ∑ k, a y k * frameCurl he (fun i z => b z i) k y) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
      (contMDiff_pi_space.1 ha k).continuous.mul
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hb) k).continuous)
  have h1 (t : ℝ) : HasDerivAt (fun t => ∫ y, ∑ k, c (r + t) y k * c (s - t) y k ∂frameVolume e)
      0 t := by
    refine (hasDerivAt_integral he (f := fun p : ℝ × Y => ∑ k, c (r + p.1) p.2 k *
      c (s - p.1) p.2 k) (IsSmoothFunctionFamily.sum fun k => ((hc k).comp_left
        (contDiff_const.add contDiff_id)).smul ((hc k).comp_left
          (contDiff_const.sub contDiff_id))) t).congr_deriv ?_
    have h2 := sub_eq_zero.2
      (FrameHodge.integral_sum_mul_frameCurl_comm he (hct (r + t)) (hct (s - t)))
    rw [← integral_sub (hi (hct _) (hct _)) (hi (hct _) (hct _))] at h2
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h2
    refine (HasDerivAt.fun_sum fun k _ => ((hc' (r + t) y k).comp_const_add r t).mul
      ((hc' (s - t) y k).comp_const_sub s t)).deriv.trans ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simpa only [add_zero, sub_zero] using
    is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0

/-- **A path of one-forms that moves by minus its curl** and tends to zero weakly at both ends after
multiplication by an exponential function consists of closed forms. -/
theorem frameCurl_eq_zero_of_weighted {b : ℝ → Y → Fin 3 → ℝ} (hb : IsSmoothFunctionFamily b)
    (hb' : ∀ t y k, deriv (fun s => b s y k) t = -frameCurl he (fun i z => b t z i) k y) {η : ℝ}
    (h : ∀ β : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β →
      Tendsto (fun t => Real.exp (η * t) * ∫ y, ∑ k, b t y k * frameCurl he (fun i z => β z i) k y
        ∂frameVolume e) (atBot ⊔ atTop) (𝓝 0)) (t : ℝ) (y : Y) (k : Fin 3) :
    frameCurl he (fun i z => b t z i) k y = 0 := by
  set c : ℝ → Y → Fin 3 → ℝ := fun t y k => frameCurl he (fun i z => b t z i) k y
  have hc (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (c t) :=
    FrameHodge.contMDiff_frameCurl_pi he (hb.contMDiff t)
  have hcc (t : ℝ) (k : Fin 3) : Continuous fun y => c t y k :=
    (contMDiff_pi_space.1 (hc t) k).continuous
  let P (s : ℝ) : ℝ := ∫ y, ∑ k, b s y k * frameCurl he (fun i z => c t z i) k y ∂frameVolume e
  have hi (r s : ℝ) : Integrable (fun y => ∑ k, c r y k * c s y k) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => (hcc r k).mul (hcc s k))
  have hP (r s : ℝ) (hr : r + s = 2 * t) :
      ∫ y, ∑ k, c r y k * c s y k ∂frameVolume e = ∫ y, ∑ k, c t y k * c t y k ∂frameVolume e := by
    have h1 := integral_frameCurl_eq he hb hb' t t (r - t)
    rwa [add_sub_cancel, show t - (r - t) = s by linarith] at h1
  have hP' (s r : ℝ) (hr : r = 2 * s - t) :
      ∫ y, ∑ k, c s y k * c s y k ∂frameVolume e = P r := by
    have h1 := integral_frameCurl_eq he hb hb' s s (s - t)
    rw [show s + (s - t) = r by rw [hr]; ring, sub_sub_cancel] at h1
    refine h1.symm.trans ?_
    simp only [P]
    rw [FrameHodge.integral_sum_mul_frameCurl_comm he (hb.contMDiff r) (hc t)]
    exact integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have h1 (s : ℝ) : 2 * Real.exp (η * t) * ∫ y, ∑ k, c t y k * c t y k ∂frameVolume e ≤
      Real.exp (η * (t + 2 * s)) * P (t + 2 * s) + Real.exp (η * (t - 2 * s)) * P (t - 2 * s) := by
    rw [← hP (t + s) (t - s) (by ring), ← hP' (t + s) _ (by ring), ← hP' (t - s) _ (by ring),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
    refine integral_mono ((hi _ _).const_mul _) (((hi _ _).const_mul _).add ((hi _ _).const_mul _))
      fun y => ?_
    have h2 : Real.exp (η * t) = Real.exp (η * (t / 2 + s)) * Real.exp (η * (t / 2 - s)) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : Real.exp (η * (t + 2 * s)) = Real.exp (η * (t / 2 + s)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h4 : Real.exp (η * (t - 2 * s)) = Real.exp (η * (t / 2 - s)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    simp only [h2, h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [sq_nonneg (Real.exp (η * (t / 2 + s)) * c (t + s) y k -
      Real.exp (η * (t / 2 - s)) * c (t - s) y k)]
  have h2 : 2 * Real.exp (η * t) * ∫ y, ∑ k, c t y k * c t y k ∂frameVolume e ≤ 0 := by
    have h3 := (h (c t) (hc t)).mono_left le_sup_left
    have h4 := (h (c t) (hc t)).mono_left le_sup_right
    have h5 := (h4.comp (tendsto_atTop_add_const_left _ t (tendsto_id.const_mul_atTop two_pos))).add
      (h3.comp (tendsto_atBot_add_const_left _ t
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 two_pos))))
    rw [add_zero] at h5
    refine ge_of_tendsto' h5 fun s => (h1 s).trans_eq ?_
    simp [P, sub_eq_add_neg]
  have h3 := eq_zero_of_integral_le_zero he (continuous_finsetSum _ fun k _ =>
    (hcc t k).mul (hcc t k)) (fun y => Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      (nonpos_of_mul_nonpos_right h2 (by positivity)) y
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h3 k
    (Finset.mem_univ k))

variable [ConnectedSpace Y]
include he

/-- The square integral of a function is bounded by those of its derivatives and its mean value for
a bounded density. -/
private theorem exists_integral_sq_le (C : ℝ) : ∃ K > 0, ∀ ρ : Y → ℝ, Continuous ρ →
    (∀ y, 0 ≤ ρ y ∧ ρ y ≤ C) → ∫ y, ρ y ∂frameVolume e = 1 →
      ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → K * ∫ y, f y ^ 2 ∂frameVolume e ≤
        ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e +
          (∫ y, ρ y * f y ∂frameVolume e) ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨P, hP, hle⟩ := exists_integral_sq_le_of_integral_eq_zero he
  set V := (frameVolume e).real univ
  have hV : 0 < V :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    integrable_frameVolume he hg
  have hL : 0 < 4 * V + (4 * V * |C| + 2) * P := by positivity
  refine ⟨_, inv_pos.2 hL, fun ρ hρ hρC hρ1 f hf => (inv_mul_le_iff₀ hL).2 ?_⟩
  set a := (∫ y, f y ∂frameVolume e) / V
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => f y - a := hf.sub contMDiff_const
  have hfc := hf.continuous
  have hu2 : Continuous fun y => (f y - a) ^ 2 := hu.continuous.pow 2
  have h0 : ∫ y, f y - a ∂frameVolume e = 0 := by
    rw [integral_sub (hi hfc) (integrable_const a), integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hV.ne', sub_self]
  have hd (i : Fin 3) : frameDeriv e i (fun y => f y - a) = frameDeriv e i f := funext fun y => by
    simp only [sub_eq_add_neg]
    rw [frameDeriv_fun_add e i (hf.mdifferentiable (by simp) y) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  have h1 := hle _ hu h0
  simp only [hd] at h1
  have h2 := integral_mono (hi (hfc.pow 2))
    ((integrable_const (2 * a ^ 2)).add ((hi hu2).const_mul 2)) fun y =>
      (by nlinarith [sq_nonneg (f y - 2 * a)] : f y ^ 2 ≤ 2 * a ^ 2 + 2 * (f y - a) ^ 2)
  have h3 := DiracSystem.sq_integral_mul_le (fun y => (hρC y).1) (hi hρ)
    (hi (hρ.mul hu.continuous)) (hi (hρ.mul hu2))
  have h4 : ∫ y, ρ y * (f y - a) ^ 2 ∂frameVolume e ≤
      |C| * ∫ y, (f y - a) ^ 2 ∂frameVolume e := by
    rw [← integral_const_mul]
    exact integral_mono (hi (hρ.mul hu2)) ((hi hu2).const_mul _) fun y =>
      mul_le_mul_of_nonneg_right ((hρC y).2.trans (le_abs_self C)) (sq_nonneg _)
  have h5 : ∫ y, ρ y * (f y - a) ∂frameVolume e = ∫ y, ρ y * f y ∂frameVolume e - a := by
    simp only [mul_sub]
    rw [integral_sub (f := fun y => ρ y * f y) (hi (hρ.mul hfc)) ((hi hρ).mul_const a),
      integral_mul_const, hρ1, one_mul]
  rw [h5, hρ1, one_mul] at h3
  rw [integral_add' (integrable_const _) ((hi hu2).const_mul 2), integral_const, integral_const_mul,
    smul_eq_mul] at h2
  set m := ∫ y, ρ y * f y ∂frameVolume e
  set U := ∫ y, (f y - a) ^ 2 ∂frameVolume e
  set D := ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e
  have h6 : a ^ 2 ≤ 2 * m ^ 2 + 2 * |C| * U := by nlinarith [sq_nonneg (m - (a - m)), h3.trans h4]
  have hD : 0 ≤ D := integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  calc ∫ y, f y ^ 2 ∂frameVolume e ≤ V * (2 * a ^ 2) + 2 * U := h2
    _ ≤ V * (2 * (2 * m ^ 2 + 2 * |C| * U)) + 2 * U := by gcongr
    _ = 4 * V * m ^ 2 + (4 * V * |C| + 2) * U := by ring
    _ ≤ 4 * V * m ^ 2 + (4 * V * |C| + 2) * (P * D) := by gcongr
    _ ≤ _ := by
      have h7 : 0 ≤ 4 * V * D := by positivity
      have h8 : 0 ≤ (4 * V * |C| + 2) * P * m ^ 2 := by positivity
      linarith

/-- **The equation of a gauge direction** that is orthogonal to the gauge orbits: it has no solution
that grows less than every exponential. -/
theorem eq_zero_of_codifferential {B ρ : ℝ → Y → ℝ} (hB : IsSmoothFunctionFamily B)
    (hρ : ∀ t, Continuous (ρ t)) {C : ℝ} (hρC : ∀ t y, 0 ≤ ρ t y ∧ ρ t y ≤ C)
    (hρ1 : ∀ t, ∫ y, ρ t y ∂frameVolume e = 1)
    (h : ∀ t y, deriv (fun s => deriv (fun r => B r y) s) t =
      codifferential he (fun i => frameDeriv e i (B t)) y +
        ρ t y * ∫ z, ρ t z * B t z ∂frameVolume e)
    (hb : ∀ η > 0, (fun p : ℝ × Y => B p.1 p.2) =O[⊤] fun p => Real.exp (η * |p.1|)) (t : ℝ) :
    B t = 0 := by
  obtain ⟨K, hK, hle⟩ := exists_integral_sq_le he C
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    integrable_frameVolume he hg
  have hB' := hB.deriv
  have key {g : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g) (t : ℝ) :
      HasDerivAt (fun t => ∫ y, B t y * g t y ∂frameVolume e)
        (∫ y, deriv (fun s => B s y) t * g t y + B t y * deriv (fun s => g s y) t
          ∂frameVolume e) t :=
    (hasDerivAt_integral he (hB.smul hg) t).congr_deriv (integral_congr_ae (ae_of_all _ fun y =>
      ((hB.differentiableAt y t).hasDerivAt.mul (hg.differentiableAt y t).hasDerivAt).deriv))
  have h1 (t : ℝ) : ∫ y, B t y * deriv (fun s => deriv (fun r => B r y) s) t ∂frameVolume e =
      ∫ y, ∑ i, frameDeriv e i (B t) y ^ 2 ∂frameVolume e +
        (∫ y, ρ t y * B t y ∂frameVolume e) ^ 2 := by
    have hBt := hB.contMDiff t
    have hc (i : Fin 3) := (hB.frameDeriv he i).contMDiff t
    have hc' (i : Fin 3) := ((hB.frameDeriv he i).frameDeriv he i).contMDiff t
    have h2 := (integral_sum_frameDeriv_mul_eq_neg he (c := fun y i => frameDeriv e i (B t) y)
      (fun i => (hc i).of_le (by simp)) hBt (HasCompactSupport.of_compactSpace _)).2
    rw [← integral_neg] at h2
    simp only [← sq, ← mul_neg] at h2
    simp only [h, mul_add, mul_left_comm (B t _) (ρ t _), ← mul_assoc]
    rw [h2, sq, ← integral_mul_const, ← integral_add]
    · rfl
    · refine hi (hBt.continuous.mul (continuous_finsetSum _ fun i _ => (hc' i).continuous.add
        ((continuous_frameDivergence he i).mul (hc i).continuous)).neg)
    · exact hi (((hρ t).mul hBt.continuous).mul continuous_const)
  have hc (t : ℝ) := (hB.contMDiff t).continuous
  have hc' (t : ℝ) := (hB'.contMDiff t).continuous
  have h2 (t : ℝ) := (key hB' t).congr_deriv (integral_add (f := fun y =>
    deriv (fun s => B s y) t * deriv (fun s => B s y) t) (hi ((hc' t).mul (hc' t)))
      (hi ((hc t).mul (hB'.deriv.contMDiff t).continuous)))
  have h3 (t : ℝ) := (key hB t).congr_deriv (g' := 2 * ∫ y, B t y * deriv (fun s => B s y) t
    ∂frameVolume e) (by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by ring))
  have h4 (η : ℝ) (hη : 0 < η) : (fun p : ℝ × Y => B p.1 p.2 * B p.1 p.2) =O[⊤]
      fun p => Real.exp (η * |p.1|) :=
    ((hb _ (half_pos hη)).mul (hb _ (half_pos hη))).congr_right fun p => by
      rw [← Real.exp_add]
      ring_nf
  have h5 := eq_zero_of_mul_le_deriv_deriv (mul_pos two_pos hK) h3 (fun t => (h2 t).const_mul 2)
    (fun t => integral_nonneg fun y => mul_self_nonneg _) (fun t => ?_)
    (fun η hη => (tendsto_exp_mul_integral h4 hη).1)
      (fun η hη => (tendsto_exp_mul_integral h4 hη).2) t
  · exact funext fun y => mul_self_eq_zero.1 (eq_zero_of_integral_le_zero he ((hc t).mul (hc t))
      (fun y => mul_self_nonneg _) h5.le y)
  · have h6 := hle (ρ t) (hρ t) (hρC t) (hρ1 t) _ (hB.contMDiff t)
    have h7 : 0 ≤ ∫ y, deriv (fun s => B s y) t * deriv (fun s => B s y) t ∂frameVolume e :=
      integral_nonneg fun y => mul_self_nonneg _
    simp only [← sq (B t _)]
    rw [h1]
    linarith

end MonopoleFloer
