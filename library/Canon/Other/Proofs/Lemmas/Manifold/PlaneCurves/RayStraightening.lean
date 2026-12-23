import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arcs transversal to the unit circle as rays

Where the zeros of a function cross the unit circle transversally, a diffeomorphism of the plane
that keeps the modulus and fixes the circle makes them rays.

Route: a field that raises the modulus exponentially and is tangent to the level sets of the
function near the crossings is flowed for the logarithm of the modulus.

## Main results

* `Canon.PlaneCurves.exists_rayStraightening`
* `Canon.PlaneCurves.eventually_direction_eq_iff`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real InnerProductSpace

namespace Canon.PlaneCurves

/-- The direction of a point near the unit circle. -/
private theorem continuousAt_direction {u : ℂ} (hu : u ≠ 0) :
    ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) u :=
  continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hu)

/-- Near a point of the circle where the zeros cross it transversally, the zeros on the circle
are that point. -/
theorem eventually_direction_eq_iff {q : ℂ → ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (hq : DifferentiableAt ℝ q u) (hqu : q u = 0) (hreg : fderiv ℝ q u (u * Complex.I) ≠ 0) :
    ∀ᶠ z in 𝓝 u, q (z / (‖z‖ : ℂ)) = 0 ↔ z / (‖z‖ : ℂ) = u := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  let c : ℝ → ℂ := fun θ => u * Complex.exp (θ * Complex.I)
  have hc : HasDerivAt c (u * Complex.I) 0 := by
    simpa [c] using ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      ).const_mul u)
  have hd := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [c])
  have hne := hd.eventually_ne hreg (c := (0 : ℝ))
  let θ : ℂ → ℝ := fun z => Complex.arg (z / (‖z‖ : ℂ) / u)
  have hθ : Tendsto θ (𝓝 u) (𝓝 0) := by
    have h1 : u / (‖u‖ : ℂ) / u = 1 := by simp [hu, hu0]
    have := (Complex.continuousAt_arg (x := u / (‖u‖ : ℂ) / u) (by simp [h1])).tendsto.comp
      ((continuousAt_direction hu0).div_const u)
    simpa [θ, h1, comp_def] using this
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hθ.eventually hne, eventually_ne_nhds hu0] with z hz hz0
  have hdir : z / (‖z‖ : ℂ) = c (θ z) := by
    have hn : ‖z / (‖z‖ : ℂ) / u‖ = 1 := by simp [hu, hz0]
    have h1 := Complex.norm_mul_exp_arg_mul_I (z / (‖z‖ : ℂ) / u)
    rw [hn, Complex.ofReal_one, one_mul] at h1
    show _ = u * Complex.exp (θ z * Complex.I)
    rw [h1, mul_div_cancel₀ _ hu0]
  refine ⟨fun h => ?_, fun h => h ▸ hqu⟩
  by_contra hne'
  refine hz (fun h0 => hne' (by rw [hdir, h0]; simp [c])) ?_
  show q (c (θ z)) = 0
  rw [← hdir, h]

/-- The cutoff equal to one on a wide annulus. -/
private def annulusCutoff (z : ℂ) : ℝ :=
  Real.smoothTransition (18 * ‖z‖ ^ 2 - 1) * Real.smoothTransition (11 - ‖z‖ ^ 2)

private theorem contDiff_annulusCutoff : ContDiff ℝ ∞ annulusCutoff :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

private theorem hasCompactSupport_annulusCutoff : HasCompactSupport annulusCutoff :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 4) fun z hz => by
    have : 16 ≤ ‖z‖ ^ 2 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      nlinarith
    simp [annulusCutoff, Real.smoothTransition.zero_of_nonpos
      (show 11 - ‖z‖ ^ 2 ≤ 0 by linarith)]

private theorem annulusCutoff_eq_one {z : ℂ} (hz : ‖z‖ ^ 2 ∈ Icc (1 / 9) 9) :
    annulusCutoff z = 1 := by
  rw [annulusCutoff, Real.smoothTransition.one_of_one_le (by linarith [hz.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hz.2]), one_mul]

/-- Lines of a field that raises the squared modulus at twice itself times a cutoff multiply it
exponentially while this keeps them in the annulus. -/
private theorem normSq_line {γ : ℝ → ℂ} {v : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (v t) t)
    (hv : ∀ t, ⟪γ t, v t⟫_ℝ = annulusCutoff (γ t) * ‖γ t‖ ^ 2) {t : ℝ}
    (h0 : ∀ s : ℝ, |s| ≤ |t| → ‖γ 0‖ ^ 2 * Real.exp (2 * s) ∈ Icc (1 / 9) 9) :
    ‖γ t‖ ^ 2 = ‖γ 0‖ ^ 2 * Real.exp (2 * t) := by
  set a : ℝ → ℝ := fun s => ‖γ s‖ ^ 2
  set b : ℝ → ℝ := fun s => a s * Real.exp (-(2 * s))
  have ha : ∀ s, HasDerivAt a (2 * (annulusCutoff (γ s) * a s)) s := fun s => by
    simpa only [hv] using (hγ s).norm_sq
  have hb : ∀ s, HasDerivAt b (2 * (annulusCutoff (γ s) - 1) * b s) s := fun s => by
    refine ((ha s).mul ((hasDerivAt_id' s).const_mul (2 : ℝ)).neg.exp).congr_deriv ?_
    simp only [b, Pi.neg_apply]
    ring
  have hmem : ∀ s, 0 ≤ annulusCutoff (γ s) ∧ annulusCutoff (γ s) ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hmono : Monotone a := monotone_of_hasDerivAt_nonneg ha fun s =>
    mul_nonneg zero_le_two (mul_nonneg (hmem s).1 (sq_nonneg _))
  have hanti : Antitone b := antitone_of_hasDerivAt_nonpos hb fun s =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (by linarith [(hmem s).2]))
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hab : ∀ s, a s = b s * Real.exp (2 * s) := fun s => by
    simp [b, mul_assoc, ← Real.exp_add]
  have hb0 : b 0 = a 0 := by simp [b]
  have hone : ∀ s ∈ uIcc 0 t, annulusCutoff (γ s) = 1 := fun s hs => by
    have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    refine annulusCutoff_eq_one ?_
    have h1 := h0 s hst
    have h2 := h0 0 (by simp)
    simp only [mul_zero, Real.exp_zero, mul_one] at h2
    show a s ∈ Icc _ _
    rcases le_total 0 s with hs0 | hs0
    · refine ⟨h2.1.trans (hmono hs0), le_trans ?_ h1.2⟩
      rw [hab s]
      exact mul_le_mul_of_nonneg_right ((hanti hs0).trans_eq hb0) (Real.exp_pos _).le
    · refine ⟨h1.1.trans ?_, (hmono hs0).trans h2.2⟩
      rw [hab s]
      exact mul_le_mul_of_nonneg_right (hb0.symm.trans_le (hanti hs0)) (Real.exp_pos _).le
  have hbt : b t = b 0 := by
    have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := 0)
      (fun s hs => ((hb s).congr_deriv (by simp [hone s hs])).hasDerivWithinAt) (fun _ _ => by simp)
      left_mem_uIcc right_mem_uIcc
    simpa [sub_eq_zero] using this
  show a t = a 0 * Real.exp (2 * t)
  rw [hab t, hbt, hb0]

/-- Flowing for a small time that depends on the modulus, after dividing the modulus by the
exponential of the time, is a diffeomorphism that keeps the modulus. -/
private theorem exists_modulusShift {V : ℂ → ℂ} {g : ℝ → (ℂ ≃ₘ[ℝ] ℂ)}
    (hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2) (hg0 : ∀ x, g 0 x = x)
    (hgadd : ∀ s t x, g (s + t) x = g s (g t x))
    (hgd : ∀ x t, HasDerivAt (fun u => g u x) (V (g t x)) t)
    (hinner : ∀ z, ⟪z, V z⟫_ℝ = annulusCutoff z * ‖z‖ ^ 2) {τ : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hsame : ∀ {a b : ℂ}, ‖a‖ = ‖b‖ → τ a = τ b)
    (hτ0 : ∀ z, τ z = 0 ∨ (‖z‖ ^ 2 ∈ Icc (7 / 8) (9 / 8) ∧ |τ z| ≤ 1 / 4)) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, Ψ z = g (τ z) (Real.exp (-τ z) • z)) ∧ ∀ z, ‖Ψ z‖ = ‖z‖ := by
  have hexp : ∀ x : ℝ, -(1 / 2) ≤ x → x ≤ 1 / 2 → 1 / 2 ≤ Real.exp x ∧ Real.exp x ≤ 2 :=
    fun x h1 h2 => by
    have h3 : 1 / 2 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos x)] at h3
    exact ⟨by linarith [Real.add_one_le_exp x], h3.trans_eq (by norm_num)⟩
  -- a short line multiplies the modulus exponentially
  have hline : ∀ z (t : ℝ), ‖z‖ ^ 2 ∈ Icc (7 / 16) (9 / 4) → |t| ≤ 1 / 4 →
      ‖g t z‖ ^ 2 = ‖z‖ ^ 2 * Real.exp (2 * t) := fun z t hz ht => by
    have := normSq_line (γ := fun s => g s z) (v := fun s => V (g s z)) (hgd z)
      (fun s => hinner _) (t := t) fun s hs => by
      simp only [hg0]
      have hs' := abs_le.1 (hs.trans ht)
      obtain ⟨h2, h1⟩ := hexp (2 * s) (by linarith) (by linarith)
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    simpa only [hg0] using this
  have hscale : ∀ (z : ℂ) (s : ℝ), ‖z‖ ^ 2 ∈ Icc (7 / 8) (9 / 8) → |s| ≤ 1 / 4 →
      ‖Real.exp s • z‖ ^ 2 ∈ Icc (7 / 16) (9 / 4) := fun z s hz hs => by
    have hs' := abs_le.1 hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp s),
      ← Real.exp_add]
    obtain ⟨h2, h1⟩ := hexp (s + s) (by linarith) (by linarith)
    exact ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  have hto : ∀ z, ‖g (τ z) (Real.exp (-τ z) • z)‖ = ‖z‖ ∧
      ‖Real.exp (τ z) • g (-τ z) z‖ = ‖z‖ := fun z => by
    rcases hτ0 z with h | ⟨hz, ht⟩
    · simp [h, hg0]
    · refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_,
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
      · rw [hline _ _ (hscale z _ hz (by rwa [abs_neg])) ht, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _), ← Real.exp_add,
          mul_right_comm, ← Real.exp_add]
        simp [show -τ z + -τ z + 2 * τ z = 0 by ring]
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          hline z _ ⟨by linarith [hz.1], by linarith [hz.2]⟩ (by rwa [abs_neg]), sq (Real.exp _),
          ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        rw [show τ z + τ z + 2 * -τ z = 0 by ring, Real.exp_zero, mul_one]
  have hτn : ContDiff ℝ ∞ fun z => -τ z := hτ.neg
  let Ψ : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := fun z => g (τ z) (Real.exp (-τ z) • z)
      invFun := fun z => Real.exp (τ z) • g (-τ z) z
      left_inv := fun z => by
        simp only [hsame (hto z).1, ← hgadd, neg_add_cancel, hg0, smul_smul, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_smul]
      right_inv := fun z => by
        simp only [hsame (hto z).2, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_smul, ← hgadd, add_neg_cancel, hg0]
      contMDiff_toFun :=
        (hg.comp (hτ.prodMk ((Real.contDiff_exp.comp hτn).smul contDiff_id))).contMDiff
      contMDiff_invFun :=
        ((Real.contDiff_exp.comp hτ).smul (hg.comp (hτn.prodMk contDiff_id))).contMDiff }
  exact ⟨Ψ, fun z => rfl, fun z => (hto z).1⟩

/-- A field that raises the modulus exponentially in the annulus and is tangent to the level sets
of the function near the given points of the circle. -/
private theorem exists_tangentField {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {M : Set ℂ}
    (hM : IsCompact M) (hM1 : ∀ u ∈ M, ‖u‖ = 1)
    (hreg : ∀ u ∈ M, fderiv ℝ q u (u * Complex.I) ≠ 0) :
    ∃ V : ℂ → ℂ, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ z, ⟪z, V z⟫_ℝ = annulusCutoff z * ‖z‖ ^ 2) ∧
      ∀ u ∈ M, ∀ᶠ w in 𝓝 u, fderiv ℝ q w (V w) = 0 := by
  let den : ℂ → ℝ := fun z => fderiv ℝ q z (z * Complex.I)
  let num : ℂ → ℝ := fun z => fderiv ℝ q z z
  have hden : ContDiff ℝ ∞ den :=
    (hq.fderiv_right (by simp)).clm_apply (contDiff_id.mul contDiff_const)
  have hnum : ContDiff ℝ ∞ num := (hq.fderiv_right (by simp)).clm_apply contDiff_id
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ :=
    exists_contDiff_bump hM (isOpen_ne_fun hden.continuous continuous_const) hreg
  let c : ℂ → ℝ := fun z => -(χ z * (num z / den z))
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact (hχ.contDiffAt.mul (hnum.contDiffAt.div hden.contDiffAt (hχs hz))).neg
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
      simp [c, image_eq_zero_of_notMem_tsupport hw]
  let V : ℂ → ℂ := fun z => annulusCutoff z • (z + c z • (z * Complex.I))
  have hV : ContDiff ℝ ∞ V := contDiff_annulusCutoff.smul
    (contDiff_id.add (hc.smul (contDiff_id.mul contDiff_const)))
  have hVc : HasCompactSupport V :=
    hasCompactSupport_annulusCutoff.smul_right (f' := fun z => z + c z • (z * Complex.I))
  have hinner : ∀ z, ⟪z, V z⟫_ℝ = annulusCutoff z * ‖z‖ ^ 2 := fun z => by
    have hperp : ⟪z, z * Complex.I⟫_ℝ = 0 := by simp [Complex.inner]; ring
    simp only [V, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hperp, mul_zero,
      add_zero]
  refine ⟨V, hV, hVc, hinner, fun u hu => ?_⟩
  filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hu),
    ((continuous_norm.pow 2).tendsto u).eventually
      (Icc_mem_nhds (show (1 / 9 : ℝ) < ‖u‖ ^ 2 by norm_num [hM1 u hu])
        (show ‖u‖ ^ 2 < 9 by norm_num [hM1 u hu]))] with w h1 h2
  have hd : den w ≠ 0 := hχs (subset_tsupport _ (by simp [h1]))
  simp only [V, annulusCutoff_eq_one h2, one_smul, map_add, map_smul, smul_eq_mul]
  show num w + -(χ w * (num w / den w)) * den w = 0
  rw [h1]
  field_simp
  ring

/-- **Straightening to rays.** Arcs transversal to the unit circle become rays in coordinates
that keep the modulus and fix the circle. -/
theorem exists_rayStraightening {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {M : Set ℂ} (hM : IsCompact M)
    (hM1 : ∀ u ∈ M, ‖u‖ = 1) (hreg : ∀ u ∈ M, fderiv ℝ q u (u * Complex.I) ≠ 0) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, (∀ z, ‖Ψ z‖ = ‖z‖) ∧ (∀ z, ‖z‖ = 1 → Ψ z = z) ∧
      ∀ u ∈ M, ∀ᶠ z in 𝓝 u, q (Ψ z) = q (z / (‖z‖ : ℂ)) := by
  obtain ⟨V, hV, hVc, hinner, hVM⟩ := exists_tangentField hq hM hM1 hreg
  obtain ⟨g, hg, hg0, hgadd, hgd, -, -⟩ := exists_fieldFlow hV hVc
  -- the time
  let β : ContDiffBump (1 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let τ : ℂ → ℝ := fun z => β (‖z‖ ^ 2) * (Real.log (‖z‖ ^ 2) / 2)
  have hτ : ContDiff ℝ ∞ τ := by
    refine ContDiff.comp (g := fun r : ℝ => β r * (Real.log r / 2))
      (contDiff_iff_contDiffAt.2 fun r => ?_) (contDiff_norm_sq ℝ)
    by_cases hr : r = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show r < 1 / 2 by norm_num [hr])] with s hs
      rw [β.zero_of_le_dist, zero_mul]
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      show (1 / 8 : ℝ) ≤ _
      linarith
    · exact β.contDiff.contDiffAt.mul ((Real.contDiffAt_log.2 hr).div_const 2)
  have hτ0 : ∀ z, τ z = 0 ∨ (‖z‖ ^ 2 ∈ Icc (7 / 8) (9 / 8) ∧ |τ z| ≤ 1 / 4) := fun z => by
    by_cases hz : |‖z‖ ^ 2 - 1| < 1 / 8
    · obtain ⟨h1, h2⟩ := abs_lt.1 hz
      refine .inr ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hpos : (0 : ℝ) < ‖z‖ ^ 2 := by linarith
      have hl1 := Real.log_le_sub_one_of_pos hpos
      have hl2 := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (‖z‖ ^ 2)⁻¹ ≤ 3 / 2 := by
        rw [inv_le_comm₀ hpos (by norm_num)]
        linarith
      rw [abs_mul, abs_of_nonneg β.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith
    · refine .inl (mul_eq_zero_of_left (β.zero_of_le_dist ?_) _)
      rw [Real.dist_eq]
      exact not_lt.1 hz
  obtain ⟨Ψ, hΨ, hΨn⟩ := exists_modulusShift hg hg0 hgadd hgd hinner hτ
    (fun h => by simp only [τ, h]) hτ0
  refine ⟨Ψ, hΨn, fun z hz => ?_, fun u hu => ?_⟩
  · rw [hΨ]
    simp [τ, hz, hg0]
  have hu0 : u ≠ 0 := fun h => by simpa [h] using hM1 u hu
  have hzero := hVM u hu
  have hstay : ∀ᶠ z in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ q (g (s * τ z) (z / (‖z‖ : ℂ))) (V (g (s * τ z) (z / (‖z‖ : ℂ)))) = 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hdir : ContinuousAt (fun p : ℂ × ℝ => g (p.2 * τ p.1) (p.1 / (‖p.1‖ : ℂ))) (u, s) := by
      refine hg.continuous.continuousAt.comp (f := fun p : ℂ × ℝ =>
        (p.2 * τ p.1, p.1 / (‖p.1‖ : ℂ))) (ContinuousAt.prodMk ?_ ?_)
      · exact (continuous_snd.mul (hτ.continuous.comp continuous_fst)).continuousAt
      · exact ContinuousAt.comp (g := fun z : ℂ => z / (‖z‖ : ℂ)) (f := Prod.fst)
          (x := (u, s)) (continuousAt_direction hu0) continuous_fst.continuousAt
    exact hdir.eventually (by simpa [τ, hM1 u hu, hg0] using hzero)
  have hβ : ∀ᶠ z in 𝓝 u, β (‖z‖ ^ 2) = 1 ∧ z ≠ 0 := by
    refine (((continuous_norm.pow 2).tendsto u).eventually (p := fun r => β r = 1) ?_).and
      (eventually_ne_nhds hu0)
    simpa [hM1 u hu, EventuallyEq] using β.eventuallyEq_one
  filter_upwards [hstay, hβ] with z hz ⟨hz1, hz0⟩
  have hτz : τ z = Real.log ‖z‖ := by
    simp only [τ, hz1, one_mul, Real.log_pow]
    push_cast
    ring
  set w := z / (‖z‖ : ℂ)
  have hw : Real.exp (-τ z) • z = w := by
    rw [hτz, Real.exp_neg, Real.exp_log (norm_pos_iff.2 hz0), Complex.real_smul,
      Complex.ofReal_inv, inv_mul_eq_div]
  rw [hΨ, hw]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => q (g (s * τ z) w)) 0 (Icc 0 1) s := by
    intro s hs
    have h := ((hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hgd w (s * τ z)).scomp s ((hasDerivAt_id' s).mul_const (τ z))))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [map_smul, comp_apply, hz s hs, smul_zero]
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by simp) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [hg0, sub_eq_zero] using this

end Canon.PlaneCurves

end
