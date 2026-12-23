/-
Vortices with a zero at the origin only.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.PlaneVortex.FarDerivatives
import Canon.Lemmas.SeibergWitten.PlaneVortex.Radial
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros
import Canon.Lemmas.SeibergWitten.VortexLine.IsDecaying

/-!
# Vortices with a zero at the origin only

For a vortex `(q, z ^ k exp g)` with real `g` the connection is `k i / z̄` near infinity and the
section is `(z / |z|) ^ k`, up to terms which decay exponentially. So both are bounded with all
their derivatives, and the variation under translations decays exponentially.

## Main results

* `SeibergWitten.VortexLine.exists_bound_pow`: bounds for all derivatives.
* `SeibergWitten.VortexLine.isDecaying_translationMode_pow`: the variation under translations.
* `SeibergWitten.VortexLine.exists_vacuum_eq_pow`: the vortex near infinity.
-/

open Asymptotics Complex Filter SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {g : ℂ → ℝ} {k : ℕ}

/-- The derivatives of a bounded function are bounded near infinity if there its Wirtinger
derivatives are its products with functions whose derivatives are bounded. -/
private theorem isBigO_of_wirtinger {f a b : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) {R : ℝ}
    (h : ∀ w, R < ‖w‖ → wirtinger f w = a w * f w ∧ wirtingerBar f w = b w * f w)
    (h0 : f =O[cocompact ℂ] fun _ => (1 : ℝ))
    (hab : ∀ n, (∀ k ≤ n, iteratedFDeriv ℝ k f =O[cocompact ℂ] fun _ => (1 : ℝ)) →
      iteratedFDeriv ℝ n a =O[cocompact ℂ] (fun _ => (1 : ℝ)) ∧
        iteratedFDeriv ℝ n b =O[cocompact ℂ] fun _ => (1 : ℝ)) (n : ℕ) :
    iteratedFDeriv ℝ n f =O[cocompact ℂ] fun _ => (1 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (isBigO_of_le _ fun z => norm_iteratedFDeriv_zero.le).trans h0
    | succ n =>
      have h1 (k : ℕ) (hk : k ≤ n) := ih k (Nat.lt_succ_of_le hk)
      have h2 (k : ℕ) (hk : k ≤ n) := hab k fun j hj => h1 j (hj.trans hk)
      exact isBigO_iteratedFDeriv_succ hf
        ((LaplacianDecay.iteratedFDeriv_eventuallyEq (fun w hw => (h w hw).1) n).trans_isBigO
          (isBigO_iteratedFDeriv_mul ha hf (fun k hk => (h2 k hk).1) h1))
        ((LaplacianDecay.iteratedFDeriv_eventuallyEq (fun w hw => (h w hw).2) n).trans_isBigO
          (isBigO_iteratedFDeriv_mul hb hf (fun k hk => (h2 k hk).2) h1))

/-- Functions of the plane which decay exponentially with all their derivatives. -/
theorem hasDecay_snd {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, iteratedFDeriv ℝ n f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) :
    HasDecay fun p => f p.2 := by
  refine ⟨c, hc, hf.comp contDiff_snd, fun n => ?_⟩
  obtain ⟨C, hC⟩ := LaplacianDecay.exists_norm_le
    (hf.continuous_iteratedFDeriv (m := n) (mod_cast le_top)) (h n)
  refine ⟨C, fun p => ?_⟩
  have h1 : iteratedFDeriv ℝ n (fun p : ℝ × ℂ => f p.2) p = _ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).iteratedFDeriv_comp_right (n := n)
      (hf.of_le (mod_cast le_top)) p le_rfl
  rw [h1]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ)).trans (hC p.2))

/-- A function which is smooth off the origin becomes smooth after a change near it. -/
private theorem exists_contDiff_eq {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ ∀ z, 1 ≤ ‖z‖ → F z = f z := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  refine ⟨fun z => (1 - χ z) • f z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => ?_⟩
  · obtain rfl | hz := eq_or_ne z 0
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one] with w hw
      simp [hw]
    · exact (contDiffAt_const.sub χ.contDiffAt).smul (hf z hz)
  · dsimp only
    rw [χ.zero_of_le_dist (by simpa using hz), sub_zero, one_smul]

/-- If the derivatives of a function decay exponentially, so do those of its exponential, up to the
constant. -/
private theorem isBigO_exp_sub_one {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ n, iteratedFDeriv ℝ n f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => exp (f z) - 1) =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : f =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) :=
      (isBigO_of_le _ fun z => norm_iteratedFDeriv_zero.ge).trans (h 0)
    have ht : Tendsto (fun z : ℂ => Real.exp (-c * ‖z‖)) (cocompact ℂ) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_norm_cocompact_atTop.const_mul_atTop_of_neg
        (neg_neg_of_pos hc))
    have hE : ContDiff ℝ ∞ fun z => exp (f z) := hf.cexp
    cases n with
    | zero =>
      refine (isBigO_of_le _ fun z => norm_iteratedFDeriv_zero.le).trans
        (.trans (.of_bound 2 ?_) h0)
      filter_upwards [(h0.trans_tendsto ht).norm.eventually_le_const (u := 1) (by simp)] with z hz
        using norm_exp_sub_one_le hz
    | succ n =>
      have hw := contDiff_wirtinger hf
      have h1 (k : ℕ) := isBigO_iteratedFDeriv_wirtinger hf (h (k + 1))
      have h2 {d : ℂ → ℂ} (hd : ContDiff ℝ ∞ d) (hdn : ∀ k, iteratedFDeriv ℝ k d =O[cocompact ℂ]
          fun z => Real.exp (-c * ‖z‖)) : iteratedFDeriv ℝ n (fun z => exp (f z) * d z)
            =O[cocompact ℂ] fun z => Real.exp (-c * ‖z‖) := by
        have h3 : (fun z => exp (f z) * d z) = fun z => (exp (f z) - 1) * d z + d z :=
          funext fun z => by ring
        rw [h3, fun_iteratedFDeriv_add (((hE.sub contDiff_const).mul hd).of_le (mod_cast le_top))
          (hd.of_le (mod_cast le_top))]
        exact (isBigO_iteratedFDeriv_mul (hE.sub contDiff_const) hd (fun k hk =>
          (ih k (Nat.lt_succ_of_le hk)).trans (ht.isBigO_one ℝ)) fun k _ => hdn k).add (hdn n)
      have h3 (z : ℂ) := wirtinger_exp (hf.differentiable (by simp) z)
      refine isBigO_iteratedFDeriv_succ (hE.sub contDiff_const) ?_ ?_
      · convert h2 hw.1 fun k => (h1 k).1 using 3 with z
        rw [← (h3 z).1, wirtinger, wirtinger, fderiv_sub_const]
      · convert h2 hw.2 fun k => (h1 k).2 using 3 with z
        rw [← (h3 z).2, wirtingerBar, wirtingerBar, fderiv_sub_const]

variable (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
  (h : IsVortex κ (realConnection g) fun z => z ^ k * Real.exp (g z))
include hκ hg h

omit hg in
/-- Near infinity `g = -k log |z|` up to a smooth function which decays exponentially. -/
private theorem exists_eq_log : ∃ (R : ℝ) (φ : ℂ → ℝ), 0 < R ∧ ContDiff ℝ ∞ φ ∧
    (∀ n, iteratedFDeriv ℝ n φ =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖)) ∧
      ∀ w, R < ‖w‖ → g w = -(φ w / 2) - k * (Real.log (‖w‖ ^ 2) / 2) := by
  obtain ⟨R, φ, hφ, -, hφw, -, -⟩ := h.exists_potential hκ
  refine ⟨max R 1, φ, lt_max_of_lt_right one_pos, hφ, fun n => ?_, fun w hw => ?_⟩
  · refine (LaplacianDecay.iteratedFDeriv_eventuallyEq (g := -fun w =>
      Real.log (‖w ^ k * (Real.exp (g w) : ℂ)‖ ^ 2)) hφw n).trans_isBigO ?_
    rw [iteratedFDeriv_neg]
    exact (h.isBigO_iteratedFDeriv hκ n).1.neg_left
  · have hw0 : ‖w‖ ≠ 0 := (zero_lt_one.trans ((le_max_right _ _).trans_lt hw)).ne'
    rw [hφw w ((le_max_left _ _).trans_lt hw), norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, Real.log_mul (pow_ne_zero 2
        (pow_ne_zero k hw0)) (pow_ne_zero 2 (Real.exp_ne_zero _)), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring

/-- Near infinity the connection is `k i / z̄` and the covariant derivative of the section vanishes,
up to terms with derivatives which decay exponentially. -/
private theorem exists_eq_inv : ∃ (R : ℝ) (Φ : ℂ → ℂ), 0 < R ∧ ContDiff ℝ ∞ Φ ∧
    (∀ n, iteratedFDeriv ℝ n Φ =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖)) ∧
      ∀ w, R < ‖w‖ → realConnection g w = k * (I * conj w⁻¹) + I * wirtingerBar Φ w ∧
        del (realConnection g) (fun z => z ^ k * Real.exp (g z)) w =
          -(2 * wirtinger Φ w * (w ^ k * Real.exp (g w))) := by
  obtain ⟨R, φ, hR, hφ, hφn, hφw⟩ := exists_eq_log hκ h
  have hΦ : ContDiff ℝ ∞ fun w => (φ w : ℂ) := ofRealCLM.contDiff.comp hφ
  refine ⟨R, fun w => φ w, hR, hΦ, fun n => isBigO_iteratedFDeriv_clm ofRealCLM hφ (hφn n),
    fun w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hR.trans hw)
  have hg1 : DifferentiableAt ℝ (fun w => (g w : ℂ)) w :=
    ofRealCLM.differentiableAt.comp w (hg.differentiable (by simp) w)
  have hφ1 : DifferentiableAt ℝ (fun w => (φ w : ℂ)) w := hΦ.differentiable (by simp) w
  obtain ⟨h1, h2, h3⟩ := wirtinger_comp_norm_sq (f := fun t => Real.log t / 2) (z := w)
    (((Real.hasDerivAt_log (by positivity)).div_const 2).hasDerivWithinAt)
  have h4 : (fun w => (g w : ℂ)) =ᶠ[𝓝 w] fun w => -1 / 2 * (φ w : ℂ) +
      -k * ((Real.log (‖w‖ ^ 2) / 2 : ℝ) : ℂ) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hw] with w hw
    rw [hφw w hw]
    push_cast
    ring
  have h5 : wirtingerBar (fun w => (g w : ℂ)) w =
      -(wirtingerBar (fun w => (φ w : ℂ)) w / 2) - k * (conj w⁻¹ / 2) := by
    rw [(wirtinger_congr h4).2, (wirtinger_add (hφ1.const_mul _) (h1.const_mul _)).2,
      (wirtinger_const_mul _ hφ1).2, (wirtinger_const_mul _ h1).2, h3, Complex.inv_def,
      normSq_eq_norm_sq, map_mul, conj_conj, conj_ofReal]
    push_cast
    ring
  have hc {f : ℂ → ℝ} (hf : DifferentiableAt ℝ (fun w => (f w : ℂ)) w) :
      wirtinger (fun w => (f w : ℂ)) w = conj (wirtingerBar (fun w => (f w : ℂ)) w) := by
    simpa only [conj_ofReal] using (wirtinger_conj hf).1
  have h6 : wirtinger (fun w => (g w : ℂ)) w =
      -(wirtinger (fun w => (φ w : ℂ)) w / 2) - k * (w⁻¹ / 2) := by
    rw [hc hg1, h5, hc hφ1]
    simp [conj_ofNat]
  have h7 : realConnection g w = -(2 * I * wirtingerBar (fun w => (g w : ℂ)) w) := rfl
  have h8 : conj (realConnection g w) = 2 * I * wirtinger (fun w => (g w : ℂ)) w := by
    rw [h7, hc hg1]
    simp [conj_ofNat]
  have h9 : wirtinger (fun z => z ^ k * (Real.exp (g z) : ℂ)) w = k * w ^ (k - 1) * exp (g w) +
      w ^ k * (exp (g w) * wirtinger (fun w => (g w : ℂ)) w) := by
    have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ k) w := differentiableAt_pow k
    simp only [ofReal_exp]
    rw [(wirtinger_mul (hp.restrictScalars ℝ) hg1.cexp).1, (wirtinger_exp hg1).1,
      (wirtinger_of_differentiableAt hp).1, deriv_pow_field]
  have h10 : (k : ℂ) * w ^ (k - 1) = k * (w ^ k * w⁻¹) := by
    cases k with
    | zero => simp
    | succ k => rw [pow_succ, mul_inv_cancel_right₀ hw0, Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [h7, h5]
    ring
  · rw [del, h8, h9, h10, h6, ofReal_exp]
    linear_combination (-2 * w ^ k * exp (g w) *
      (-(wirtinger (fun w => (φ w : ℂ)) w / 2) - k * (w⁻¹ / 2))) * I_sq

/-- All derivatives of the connection and of the section are bounded near infinity. -/
private theorem isBigO_one (n : ℕ) :
    iteratedFDeriv ℝ n (realConnection g) =O[cocompact ℂ] (fun _ => (1 : ℝ)) ∧
      iteratedFDeriv ℝ n (fun z => z ^ k * (Real.exp (g z) : ℂ)) =O[cocompact ℂ]
        fun _ => (1 : ℝ) := by
  obtain ⟨R, Φ, hR, hΦ, hΦn, hw⟩ := exists_eq_inv hκ hg h
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hΦ' := contDiff_wirtinger hΦ
  have hd (n : ℕ) := isBigO_iteratedFDeriv_wirtinger (n := n) hΦ ((hΦn (n + 1)).trans
    (.of_bound 1 (.of_forall fun z => by
      rw [norm_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.sqrt_nonneg κ)) (norm_nonneg z)) :
        (fun z : ℂ => Real.exp (-√κ * ‖z‖)) =O[cocompact ℂ] fun _ => (1 : ℝ)))
  have hc (a : ℂ) {f : ℂ → ℂ} {n : ℕ} (hf : ContDiff ℝ ∞ f)
      (h : iteratedFDeriv ℝ n f =O[cocompact ℂ] fun _ => (1 : ℝ)) :
      iteratedFDeriv ℝ n (fun z => a * f z) =O[cocompact ℂ] fun _ => (1 : ℝ) :=
    isBigO_iteratedFDeriv_clm (.mul ℝ ℂ a) hf h
  have ha {f f' : ℂ → ℂ} {n : ℕ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
      (h : iteratedFDeriv ℝ n f =O[cocompact ℂ] fun _ => (1 : ℝ))
      (h' : iteratedFDeriv ℝ n f' =O[cocompact ℂ] fun _ => (1 : ℝ)) :
      iteratedFDeriv ℝ n (fun z => f z + f' z) =O[cocompact ℂ] fun _ => (1 : ℝ) := by
    rw [fun_iteratedFDeriv_add (hf.of_le (mod_cast le_top)) (hf'.of_le (mod_cast le_top))]
    exact h.add h'
  -- the connection
  obtain ⟨p, hp, hpw⟩ := exists_contDiff_eq (f := fun z => I * conj z⁻¹) fun z hz =>
    contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.comp z (contDiffAt_inv ℝ hz))
  have hp1 (w : ℂ) (h : 1 < ‖w‖) :
      wirtinger p w = 0 * p w ∧ wirtingerBar p w = I * p w * p w := by
    have hi : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) w :=
      differentiableAt_inv (norm_pos_iff.1 (one_pos.trans h))
    have h2 : p =ᶠ[𝓝 w] fun w => I * conj w⁻¹ :=
      (continuous_norm.continuousAt.eventually_const_lt h).mono fun w hw => hpw w hw.le
    have h3 := wirtinger_of_differentiableAt hi
    have h4 := wirtinger_conj (hi.restrictScalars ℝ)
    have h5 : DifferentiableAt ℝ (fun w : ℂ => conj w⁻¹) w :=
      conjCLE.differentiableAt.comp w (hi.restrictScalars ℝ)
    have h6 := wirtinger_const_mul I h5
    rw [(wirtinger_congr h2).1, (wirtinger_congr h2).2, h6.1, h6.2, h4.1, h4.2, h3.1, h3.2,
      hpw w h.le, deriv_inv]
    refine ⟨by simp, ?_⟩
    simp only [map_neg, map_inv₀, map_pow]
    ring_nf
    simp
  have hpn (n : ℕ) : iteratedFDeriv ℝ n p =O[cocompact ℂ] fun _ => (1 : ℝ) := by
    refine isBigO_of_wirtinger hp contDiff_const (contDiff_const.mul hp) hp1 (.of_bound 1 ?_)
      (fun n h => ⟨?_, hc I hp (h n le_rfl)⟩) n
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 1] with z hz
      rw [hpw z hz.le, norm_mul, norm_I, one_mul, RCLike.norm_conj, norm_inv, norm_one, mul_one]
      exact inv_le_one_of_one_le₀ hz.le
    · rw [iteratedFDeriv_fun_zero]
      exact isBigO_zero _ _
  have hqn (n : ℕ) : iteratedFDeriv ℝ n (realConnection g) =O[cocompact ℂ] fun _ => (1 : ℝ) :=
    (LaplacianDecay.iteratedFDeriv_eventuallyEq (R := max R 1) (fun w hw' => by
      rw [(hw w ((le_max_left _ _).trans_lt hw')).1,
        hpw w ((le_max_right _ _).trans hw'.le)]) n).trans_isBigO
      (ha (contDiff_const.mul hp) (contDiff_const.mul hΦ'.2) (hc k hp (hpn n))
        (hc I hΦ'.2 (hd n).2))
  -- the section
  refine ⟨hqn n, isBigO_of_wirtinger hα (a := fun z => -1 * wirtinger Φ z + I / 2 *
    conj (realConnection g z)) (b := fun z => I / 2 * realConnection g z)
      ((contDiff_const.mul hΦ'.1).add (contDiff_const.mul (conjCLE.contDiff.comp hq)))
      (contDiff_const.mul hq) (R := R) (fun w h' => ?_) (.of_bound 1 (.of_forall fun z => by
        simpa using h.norm_le_one z)) (fun n _ => ⟨?_, hc _ hq (hqn n)⟩) n⟩
  · have h1 := (hw w h').2
    have h2 := h.dbar_eq_zero w
    rw [del] at h1
    rw [dbar] at h2
    refine ⟨?_, ?_⟩
    · linear_combination h1 / 2
    · linear_combination h2 / 2
  · exact ha (contDiff_const.mul hΦ'.1) (contDiff_const.mul (conjCLE.contDiff.comp hq))
      (hc _ hΦ'.1 (hd n).1) (hc _ (conjCLE.contDiff.comp hq)
        (isBigO_iteratedFDeriv_clm conjCLE.toContinuousLinearMap hq (hqn n)))

/-- **All derivatives of the vortex** are bounded. -/
theorem exists_bound_pow (n : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n (realConnection g) z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ n (fun z => z ^ k * (Real.exp (g z) : ℂ)) z‖ ≤ C := by
  have h' {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
      (h : iteratedFDeriv ℝ n f =O[cocompact ℂ] fun _ => (1 : ℝ)) :
      ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
    simpa using LaplacianDecay.exists_norm_le (c := 0)
      (hf.continuous_iteratedFDeriv (m := n) (mod_cast le_top)) (by simpa using h)
  obtain ⟨C, hC⟩ := h' h.contDiff_connection (isBigO_one hκ hg h n).1
  obtain ⟨C', hC'⟩ := h' h.contDiff_section (isBigO_one hκ hg h n).2
  exact ⟨max C C', fun z => ⟨(hC z).trans (le_max_left _ _), (hC' z).trans (le_max_right _ _)⟩⟩

/-- **The variation of the vortex under translations** decays exponentially. -/
theorem isDecaying_translationMode_pow : IsDecaying fun _ =>
    translationMode κ (realConnection g) fun z => z ^ k * Real.exp (g z) := by
  obtain ⟨R, Φ, hR, hΦ, hΦn, hw⟩ := exists_eq_inv hκ hg h
  have hα := h.contDiff_section
  have h1 : ContDiff ℝ ∞ fun w => 1 - ‖w ^ k * (Real.exp (g w) : ℂ)‖ ^ 2 :=
    contDiff_const.sub (hα.norm_sq ℝ)
  have h2 := (contDiff_del h.contDiff_connection hα).1
  have h3 := hasDecay_snd (ofRealCLM.contDiff.comp h1) (Real.sqrt_pos.2 hκ) fun n =>
    isBigO_iteratedFDeriv_clm ofRealCLM h1 (h.isBigO_iteratedFDeriv hκ n).2
  have h4 := hasDecay_snd h2 (Real.sqrt_pos.2 hκ) fun n =>
    (LaplacianDecay.iteratedFDeriv_eventuallyEq (g := fun w => -2 * (w ^ k * Real.exp (g w) *
      wirtinger Φ w)) (fun w h => (hw w h).2.trans (by ring)) n).trans_isBigO
        (isBigO_iteratedFDeriv_clm (.mul ℝ ℂ (-2)) (hα.mul (contDiff_wirtinger hΦ).1)
          (isBigO_iteratedFDeriv_mul hα (contDiff_wirtinger hΦ).1
            (fun j _ => (isBigO_one hκ hg h j).2) fun j _ =>
              (isBigO_iteratedFDeriv_wirtinger hΦ (hΦn (j + 1))).1))
  convert (h3.const_mul (I * √(κ / 2))).isDecaying (h4.const_mul 2⁻¹) using 3
  simp [translationMode, div_eq_inv_mul]

/-- **Near infinity** the vortex is trivial up to terms which decay exponentially. -/
theorem exists_vacuum_eq_pow : ∃ a c : ℂ → ℂ, HasDecay (fun p : ℝ × ℂ => a p.2) ∧
    HasDecay (fun p : ℝ × ℂ => c p.2) ∧ ∀ z, 1 ≤ ‖z‖ → realConnection g z + a z = k * I / conj z ∧
      z ^ k * Real.exp (g z) + c z = (z / ‖z‖) ^ k := by
  obtain ⟨R, φ, hR, hφ, hφn, hφw⟩ := exists_eq_log hκ h
  obtain ⟨R', Φ, hR', hΦ, hΦn, hw⟩ := exists_eq_inv hκ hg h
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  obtain ⟨a, ha, haw⟩ := exists_contDiff_eq (f := fun z => k * I / conj z - realConnection g z)
    fun z hz => (contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.inv (by simpa using hz))).sub
      hq.contDiffAt
  obtain ⟨c, hc, hcw⟩ := exists_contDiff_eq
    (f := fun z => (z / ‖z‖) ^ k - z ^ k * Real.exp (g z)) fun z hz =>
      ((contDiffAt_id.mul ((ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)).inv
        (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))).pow k).sub hα.contDiffAt
  refine ⟨a, c, hasDecay_snd ha (Real.sqrt_pos.2 hκ) fun n => ?_,
    hasDecay_snd hc (Real.sqrt_pos.2 hκ) fun n => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · refine (LaplacianDecay.iteratedFDeriv_eventuallyEq (g := fun w => -I * wirtingerBar Φ w)
      (R := max R' 1) (fun w h => ?_) n).trans_isBigO
        (isBigO_iteratedFDeriv_clm (.mul ℝ ℂ (-I)) (contDiff_wirtinger hΦ).2
          (isBigO_iteratedFDeriv_wirtinger hΦ (hΦn (n + 1))).2)
    rw [haw w ((le_max_right _ _).trans h.le), (hw w ((le_max_left _ _).trans_lt h)).1, map_inv₀,
      div_eq_mul_inv]
    ring
  · have h1 : ContDiff ℝ ∞ fun w => (φ w / 2 : ℂ) := (ofRealCLM.contDiff.comp hφ).div_const 2
    have h2 (n : ℕ) : iteratedFDeriv ℝ n (fun w => (φ w / 2 : ℂ)) =O[cocompact ℂ]
        fun z => Real.exp (-√κ * ‖z‖) := by
      simpa [div_eq_inv_mul] using
        isBigO_iteratedFDeriv_clm ((2⁻¹ : ℂ) • ofRealCLM) hφ (hφn n)
    refine (LaplacianDecay.iteratedFDeriv_eventuallyEq (g := fun w => w ^ k * Real.exp (g w) *
      (exp (φ w / 2) - 1)) (R := max R 1) (fun w h' => ?_) n).trans_isBigO
        (isBigO_iteratedFDeriv_mul hα (h1.cexp.sub contDiff_const)
          (fun j _ => (isBigO_one hκ hg h j).2)
          fun j _ => isBigO_exp_sub_one h1 (Real.sqrt_pos.2 hκ) h2 j)
    have h3 : Real.exp (g w) * Real.exp (φ w / 2) = ‖w‖⁻¹ ^ k := by
      have hw0 : 0 < ‖w‖ := one_pos.trans ((le_max_right _ _).trans_lt h')
      rw [← Real.exp_add, hφw w ((le_max_left _ _).trans_lt h'), Real.log_pow,
        ← Real.exp_log (inv_pos.2 hw0), Real.log_inv, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h4 := congrArg ofReal h3
    push_cast at h4
    rw [hcw w ((le_max_right _ _).trans h'.le), div_eq_mul_inv, mul_pow, ← h4]
    push_cast
    ring
  · rw [haw z hz, add_sub_cancel]
  · rw [hcw z hz, add_sub_cancel]

end SeibergWitten.VortexLine
