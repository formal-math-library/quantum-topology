import Canon.Lemmas.Port.Topology.Plane.AnalyticCurve
import Canon.Lemmas.Port.Topology.Plane.EntireApproximation
import Canon.Lemmas.Port.Topology.Plane.Smoothing.DiscImage
import Canon.Lemmas.Port.Topology.Plane.Smoothing.ExpConj
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-!
# Straightening an embedded disc that is smooth near its circle

An embedding of the closed disc that is regular near the circle has the same image as an embedding
regular inside which differs from it by a regular change of variable at every point of the circle:
a close analytic curve inside bounds a conformal image of the disc, which is stretched radially
onto the whole image.

## Main results

* `Port.exists_straightening_of_sphere_subset`: the straightened embedding.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology Real ContDiff

namespace Port

/-- The stretch of logarithmic coordinates that takes the graph of `ρ` to the imaginary axis and
leaves the part left of `-2 ε` fixed. -/
def stretchLog (ρ : ℝ → ℝ) (ε : ℝ) (u : ℂ) : ℂ :=
  u + (-ρ u.im * Real.smoothTransition ((u.re + 2 * ε) / (ρ u.im + 2 * ε)) : ℝ)

variable {ρ : ℝ → ℝ} {ε : ℝ}

/-- Stretching keeps the imaginary part. -/
lemma stretchLog_im (u : ℂ) : (stretchLog ρ ε u).im = u.im := by simp [stretchLog]

/-- The real part of a stretched point. -/
lemma stretchLog_re (u : ℂ) : (stretchLog ρ ε u).re =
    u.re + -ρ u.im * Real.smoothTransition ((u.re + 2 * ε) / (ρ u.im + 2 * ε)) := by
  simp [stretchLog]

/-- The stretch is a bijective regular map of logarithmic coordinates. -/
lemma stretchLog_spec (hρ : ContDiff ℝ ∞ ρ) (hp : Periodic ρ (2 * π))
    (hb : ∀ θ, ρ θ ∈ Ioo (-2 * ε) 0) :
    IsShiftMap (stretchLog ρ ε) ∧ Continuous (stretchLog ρ ε) ∧ Bijective (stretchLog ρ ε) ∧
      (∀ u, IsRegularAt (stretchLog ρ ε) u) ∧
      (∀ u : ℂ, u.re ≤ -2 * ε → stretchLog ρ ε u = u) ∧
      ∀ u : ℂ, ((stretchLog ρ ε u).re < 0 ↔ u.re < ρ u.im) ∧
        ((stretchLog ρ ε u).re ≤ 0 ↔ u.re ≤ ρ u.im) := by
  have hpos : ∀ θ, 0 < ρ θ + 2 * ε := fun θ => by linarith [(hb θ).1]
  have hneg : ∀ θ, 0 < -ρ θ := fun θ => neg_pos.2 (hb θ).2
  have hfix : ∀ u : ℂ, u.re ≤ -2 * ε → stretchLog ρ ε u = u := fun u hu => by
    rw [stretchLog, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos _).le)]
    simp
  set S : ℝ → ℝ → ℝ := fun θ x =>
    x + -ρ θ * Real.smoothTransition ((x + 2 * ε) / (ρ θ + 2 * ε))
  have hSmono : ∀ θ, StrictMono (S θ) := fun θ a b hab => by
    refine add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left ?_ (hneg θ).le)
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (hpos θ).le)
  have hS0 : ∀ θ, S θ (ρ θ) = 0 := fun θ => by
    simp [S, div_self (hpos θ).ne', Real.smoothTransition.one_of_one_le le_rfl]
  have hSre : ∀ u : ℂ, (stretchLog ρ ε u).re = S u.im u.re := stretchLog_re
  have hsm : ContDiff ℝ ∞ (stretchLog ρ ε) := by
    refine contDiff_id.add (ofRealCLM.contDiff.comp ((hρ.comp imCLM.contDiff).neg.mul ?_))
    exact Real.smoothTransition.contDiff.comp ((reCLM.contDiff.add contDiff_const).div
      ((hρ.comp imCLM.contDiff).add contDiff_const) fun u => (hpos _).ne')
  refine ⟨⟨fun u => ?_, -2 * ε, hfix⟩, hsm.continuous, ⟨fun a b hab => ?_, fun w => ?_⟩,
    fun u => ?_, hfix, fun u => ⟨?_, ?_⟩⟩
  · apply Complex.ext <;> simp [stretchLog_re, stretchLog_im, hp u.im]
  · have him : a.im = b.im := by simpa [stretchLog_im] using congrArg im hab
    have hre := congrArg re hab
    rw [hSre, hSre, ← him] at hre
    exact Complex.ext ((hSmono _).injective hre) him
  · have hc : Continuous (S w.im) := by fun_prop
    obtain ⟨x, hx⟩ : ∃ x, S w.im x = w.re := by
      refine hc.surjective ?_ ?_ w.re
      · refine tendsto_atTop_mono (fun x => ?_) tendsto_id
        simp only [S, id_eq]
        nlinarith [hneg w.im,
          Real.smoothTransition.nonneg ((x + 2 * ε) / (ρ w.im + 2 * ε))]
      · refine tendsto_atBot_mono (fun x => ?_)
          (tendsto_id.atBot_add (tendsto_const_nhds (x := -ρ w.im)))
        simp only [S, id_eq]
        nlinarith [hneg w.im,
          Real.smoothTransition.le_one ((x + 2 * ε) / (ρ w.im + 2 * ε))]
    exact ⟨⟨x, w.im⟩, Complex.ext ((hSre _).trans hx) (stretchLog_im _)⟩
  · refine .of_injective rfl hsm.contDiffAt ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have hd : HasFDerivAt (stretchLog ρ ε) (fderiv ℝ (stretchLog ρ ε) u) u :=
      (hsm.differentiable (by simp) u).hasFDerivAt
    set D := fderiv ℝ (stretchLog ρ ε) u
    have him : v.im = 0 := by
      have h1 : HasFDerivAt (fun u => (stretchLog ρ ε u).im) (imCLM.comp D) u :=
        imCLM.hasFDerivAt.comp u hd
      have h2 : HasFDerivAt (fun u => (stretchLog ρ ε u).im) imCLM u :=
        imCLM.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y => stretchLog_im y)
      have h3 := DFunLike.congr_fun (h1.unique h2) v
      simpa [hv] using h3.symm
    have h1 : 0 < (D 1).re := by
      have hl : HasDerivAt (fun t : ℝ => u + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add u
      have h2 : HasDerivAt (fun t : ℝ => (stretchLog ρ ε (u + t)).re) (D 1).re 0 := by
        have h3 : HasFDerivAt (stretchLog ρ ε) D (u + ((0 : ℝ) : ℂ)) := by simpa using hd
        exact (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt 0 hl) :)
      have h3 : HasDerivAt (fun t => S u.im (u.re + t))
          (1 + -ρ u.im * (deriv Real.smoothTransition ((u.re + 2 * ε) / (ρ u.im + 2 * ε)) *
            (1 / (ρ u.im + 2 * ε)))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => u.re + t) 1 0 := (hasDerivAt_id 0).const_add _
        refine hlin.add (HasDerivAt.const_mul _ ?_)
        have h4 : HasDerivAt Real.smoothTransition
            (deriv Real.smoothTransition ((u.re + 2 * ε) / (ρ u.im + 2 * ε)))
            ((u.re + (0 : ℝ) + 2 * ε) / (ρ u.im + 2 * ε)) := by
          rw [add_zero]
          exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        exact h4.comp (0 : ℝ) ((hlin.add_const _).div_const _)
      rw [h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hSre]))]
      have hd0 := Real.smoothTransition.monotone.deriv_nonneg
        (x := (u.re + 2 * ε) / (ρ u.im + 2 * ε))
      have := mul_nonneg (hneg u.im).le (mul_nonneg hd0 (one_div_nonneg.2 (hpos u.im).le))
      linarith
    have hv' : v = v.re • (1 : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hv', map_smul] at hv
    have := congrArg re hv
    simp only [real_smul, re_ofReal_mul, zero_re, mul_eq_zero, h1.ne', or_false] at this
    exact Complex.ext this him
  · rw [hSre, ← hS0 u.im]; exact (hSmono _).lt_iff_lt
  · rw [hSre, ← hS0 u.im]; exact (hSmono _).le_iff_le

/-- An analytic closed curve close inside the circle in the coordinates of `g`, as a graph in
logarithmic coordinates. -/
lemma exists_analytic_graph {g : ℂ → ℂ} {O : Set ℂ} (hg : IsDiscEmbedding g) (hO : IsOpen O)
    (hreg : ∀ z ∈ O, IsRegularAt g z) {ε : ℝ} (hε : 0 < ε)
    (hεO : ∀ u : ℂ, |u.re| ≤ 2 * ε → exp u ∈ O) :
    ∃ (c : ℂ → ℂ) (ρ : ℝ → ℝ), Differentiable ℂ c ∧ (∀ t : ℝ, c (t + 1) = c t) ∧
      (∀ s t : ℝ, c s = c t → ∃ n : ℤ, t = s + n) ∧ (∀ t : ℝ, deriv c t ≠ 0) ∧
      ContDiff ℝ ∞ ρ ∧ Periodic ρ (2 * π) ∧ (∀ θ, ρ θ ∈ Ioo (-2 * ε) 0) ∧
      range (fun t : ℝ => c t) = range fun θ : ℝ => g (exp (ρ θ + θ * I)) := by
  set γ : ℝ → ℂ := fun t => g (exp (-ε + 2 * π * t * I))
  set G := invFunOn g (closedBall 0 1)
  set W := g '' (O ∩ ball 0 1)
  have hWo : IsOpen W := isOpen_image_of_continuousOn_injOn (hO.inter isOpen_ball)
    (hg.continuousOn.mono (inter_subset_right.trans ball_subset_closedBall))
    (hg.injOn.mono (inter_subset_right.trans ball_subset_closedBall))
  have hin : ∀ t : ℝ, exp (-ε + 2 * π * t * I) ∈ O ∩ ball 0 1 := fun t => by
    refine ⟨hεO _ ?_, mem_ball_zero_iff.2 ?_⟩
    · simp only [add_re, neg_re, ofReal_re, mul_re, re_ofNat, im_ofNat, ofReal_im, mul_zero,
        sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, abs_neg]
      rw [abs_of_pos hε]; linarith
    · simp [norm_exp, hε]
  have hG : ∀ p ∈ W, IsRegularAt G p ∧ G p ∈ O ∩ ball 0 1 ∧ g (G p) = p := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hreg z hz.1).invFunOn
      (mem_of_superset (isOpen_ball.mem_nhds hz.2) ball_subset_closedBall) hg.injOn, ?_, ?_⟩
    · show invFunOn g (closedBall 0 1) (g z) ∈ O ∩ ball 0 1
      rwa [hg.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz.2)]
    · exact invFunOn_eq ⟨z, ball_subset_closedBall hz.2, rfl⟩
  have hGγ : ∀ t : ℝ, G (γ t) = exp (-ε + 2 * π * t * I) := fun t =>
    hg.injOn.leftInvOn_invFunOn (ball_subset_closedBall (hin t).2)
  have hγW : ∀ t, γ t ∈ W := fun t => mem_image_of_mem g (hin t)
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (-(ε : ℂ) + 2 * π * s * I))
      (exp (-ε + 2 * π * t * I) * (2 * π * I)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => -(ε : ℂ) + 2 * π * s * I) (2 * π * I) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * π : ℂ)).mul_const I
        ).const_add (-(ε : ℂ))
    exact h1.cexp
  have hγs : ContDiff ℝ 1 γ := contDiff_iff_contDiffAt.2 fun t =>
    ((hreg _ (hin t).1).contDiffAt.of_le (by simp)).comp t
      ((contDiff_const.add (((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const))).cexp
        ).contDiffAt
  have hγp : Periodic γ 1 := fun t => by
    simp only [γ]
    push_cast
    rw [mul_add, add_mul, mul_one, ← add_assoc, exp_add, exp_two_pi_mul_I, mul_one]
  have hγd : ∀ t, fderiv ℝ G (γ t) (deriv γ t) / G (γ t) = 2 * π * I := fun t => by
    have h1 := (hG _ (hγW t)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hγs.differentiable one_ne_zero t).hasDerivAt
    have h2 : HasDerivAt (fun s => G (γ s)) (exp (-ε + 2 * π * t * I) * (2 * π * I)) t :=
      (he t).congr_of_eventuallyEq (Eventually.of_forall hGγ)
    rw [h1.unique h2, hGγ, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  -- what is required of the curve and its velocity
  set Φ : ℂ → ℂ → ℂ := fun p q => fderiv ℝ G p q / G p
  set w : ℝ → ℂ → ℂ := fun t p => G p * exp (ε - 2 * π * t * I)
  have hev : ∀ᶠ x : ℂ × ℂ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, γ t + x.1 ∈ W ∧
      0 < (Φ (γ t + x.1) (deriv γ t + x.2)).im ∧ w t (γ t + x.1) ∈ slitPlane ∧
        |(log (w t (γ t + x.1))).re| < ε / 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hp : ContinuousAt (fun z : (ℂ × ℂ) × ℝ => γ z.2 + z.1.1) (0, t) :=
      (hγs.continuous.continuousAt.comp continuousAt_snd).add continuousAt_fst.fst
    have hp0 : γ t + ((0 : ℂ × ℂ), t).1.1 = γ t := add_zero _
    have hq : ContinuousAt (fun z : (ℂ × ℂ) × ℝ => deriv γ z.2 + z.1.2) (0, t) :=
      ((hγs.continuous_deriv le_rfl).continuousAt.comp continuousAt_snd).add continuousAt_fst.snd
    have hGc := (hG _ (hγW t)).1.continuousAt
    have hDc : ContinuousAt (fderiv ℝ G) (γ t) :=
      ((hG _ (hγW t)).1.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
    have hΦ : ContinuousAt (fun z : (ℂ × ℂ) × ℝ =>
        Φ (γ z.2 + z.1.1) (deriv γ z.2 + z.1.2)) (0, t) :=
      ((hDc.comp_of_eq hp hp0).clm_apply hq).div (hGc.comp_of_eq hp hp0)
        (by rw [hp0, hGγ]; exact exp_ne_zero _)
    have hw : ContinuousAt (fun z : (ℂ × ℂ) × ℝ => w z.2 (γ z.2 + z.1.1)) (0, t) :=
      (hGc.comp_of_eq hp hp0).mul (Continuous.continuousAt (by fun_prop))
    have hw1 : w t (γ t + ((0 : ℂ × ℂ), t).1.1) = 1 := by
      rw [hp0]
      simp only [w, hGγ, ← exp_add]
      ring_nf
      exact exp_zero
    refine (hp.eventually_mem (hWo.mem_nhds (hp0.symm ▸ hγW t))).and
      (((continuous_im.continuousAt.comp hΦ).eventually_const_lt ?_).and
        ((hw.eventually_mem (isOpen_slitPlane.mem_nhds (hw1.symm ▸ one_mem_slitPlane))).and ?_))
    · simp only [comp_apply, Φ, Prod.fst_zero, Prod.snd_zero, add_zero]
      rw [hγd]
      simp [Real.pi_pos]
    · have hl : ContinuousAt (fun z : (ℂ × ℂ) × ℝ => |(log (w z.2 (γ z.2 + z.1.1))).re|) (0, t) :=
        ((continuous_re.continuousAt.comp
          ((continuousAt_clog (hw1.symm ▸ one_mem_slitPlane)).comp hw))).abs
      refine hl.eventually_lt_const ?_
      show |(log (w t (γ t + ((0 : ℂ × ℂ), t).1.1))).re| < ε / 2
      rw [hw1]
      simp [hε]
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨c, hcd, hcp, hnear⟩ := exists_entire_periodic_near hγs hγp (half_pos hδ)
  have hcR : ∀ t : ℝ, HasDerivAt (fun s : ℝ => c s) (deriv c t) t :=
    fun t => (hcd _).hasDerivAt.comp_ofReal
  have hconds : ∀ t : ℝ, c t ∈ W ∧ 0 < (Φ (c t) (deriv c t)).im ∧ w t (c t) ∈ slitPlane ∧
      |(log (w t (c t))).re| < ε / 2 := by
    intro t
    have hcd' : ∀ s : ℝ, deriv c (s + 1) = deriv c s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => c (x + 1)) (deriv c (s + 1)) s := by
        simpa using (hcR (s + 1)).comp_add_const s 1
      exact h1.unique ((hcR s).congr_of_eventuallyEq (Eventually.of_forall fun x => hcp x))
    have hper : Periodic (fun s : ℝ => (c s, deriv c s, w s (c s))) 1 := fun s => by
      have e1 : exp (ε - 2 * π * ((s + 1 : ℝ) : ℂ) * I) = exp (ε - 2 * π * s * I) := by
        rw [show (ε : ℂ) - 2 * π * ((s + 1 : ℝ) : ℂ) * I = ε - 2 * π * s * I + ((-1 : ℤ) : ℂ) *
          (2 * π * I) by push_cast; ring]
        exact exp_periodic.int_mul _ _
      simp only [w, e1]
      push_cast
      rw [hcp, hcd']
    obtain ⟨s, hs, hts⟩ := hper.exists_mem_Ico₀ one_pos t
    simp only [Prod.ext_iff] at hts
    rw [hts.2.2, hts.1, hts.2.1]
    have hmem : ((c s - γ s, deriv c s - deriv γ s) : ℂ × ℂ) ∈ ball 0 δ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt ((hnear s).1.trans_lt (half_lt_self hδ))
        ((hnear s).2.trans_lt (half_lt_self hδ))
    simpa using hδb _ hmem s (Ico_subset_Icc_self hs)
  set ℓ : ℝ → ℂ := fun t => -ε + 2 * π * t * I + log (w t (c t))
  have hℓexp : ∀ t, exp (ℓ t) = G (c t) := fun t => by
    simp only [ℓ]
    rw [exp_add, exp_log (slitPlane_ne_zero (hconds t).2.2.1)]
    simp only [w]
    rw [mul_left_comm, ← exp_add]
    ring_nf
    rw [exp_zero, mul_one]
  have hℓs : ContDiff ℝ ∞ ℓ := contDiff_iff_contDiffAt.2 fun t => by
    have hcs : ContDiffAt ℝ ∞ (fun s : ℝ => c s) t :=
      (((hcd.analyticAt _).contDiffAt (n := ∞)).restrict_scalars ℝ).comp t
        ofRealCLM.contDiff.contDiffAt
    have hlin : ContDiff ℝ ∞ (fun s : ℝ => 2 * π * (s : ℂ) * I) :=
      (contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const
    have hw : ContDiffAt ℝ ∞ (fun s : ℝ => w s (c s)) t :=
      ContDiffAt.mul (ContDiffAt.comp t (g := G) (hG _ (hconds t).1).1.contDiffAt hcs)
        ((contDiff_const (c := (ε : ℂ))).sub hlin).cexp.contDiffAt
    exact (contDiff_const.add hlin).contDiffAt.add (ContDiffAt.comp t (g := log)
      ((contDiffAt_log (n := ∞) (hconds t).2.2.1).restrict_scalars ℝ) hw)
  have hℓd : ∀ t, deriv ℓ t = Φ (c t) (deriv c t) := fun t => by
    have h1 := ((hℓs.differentiable (by simp) t).hasDerivAt).cexp
    have h2 := (hG _ (hconds t).1).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hcR t)
    have h3 := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (hℓexp s).symm))
    show deriv ℓ t = fderiv ℝ G (c t) (deriv c t) / G (c t)
    rw [h3, hℓexp, mul_div_cancel_left₀]
    exact hℓexp t ▸ exp_ne_zero _
  set y : ℝ → ℝ := fun t => (ℓ t).im
  have hys : ContDiff ℝ ∞ y := imCLM.contDiff.comp hℓs
  have hyd : ∀ t : ℝ, HasDerivAt y (Φ (c t) (deriv c t)).im t := fun t => by
    rw [← hℓd]
    exact imCLM.hasFDerivAt.comp_hasDerivAt t (hℓs.differentiable (by simp) t).hasDerivAt
  have hymono : StrictMono y := strictMono_of_deriv_pos fun t => by
    rw [(hyd t).deriv]; exact (hconds t).2.1
  have hshift : ∀ t, ℓ (t + 1) = ℓ t + 2 * π * I := fun t => by
    have e : w (t + 1) (c (t + 1 : ℝ)) = w t (c t) := by
      simp only [w]
      push_cast
      rw [hcp, show (ε : ℂ) - 2 * π * (t + 1) * I = ε - 2 * π * t * I + ((-1 : ℤ) : ℂ) *
        (2 * π * I) by push_cast; ring]
      congr 1
      exact exp_periodic.int_mul _ _
    simp only [ℓ, e]
    push_cast
    ring
  have hy1 : ∀ t, y (t + 1) = y t + 2 * π := fun t => by simp [y, hshift t]
  have hshiftn : ∀ t (n : ℤ), y (t + n) = y t + n * (2 * π) := fun t n => by
    have hp : Periodic (fun t => y t - 2 * π * t) 1 := fun t => by simp only [hy1]; ring
    have := hp.int_mul n t
    simp only [mul_one] at this
    linarith
  have hbound : ∀ t : ℝ, |y t - 2 * π * t| ≤ π := fun t => by
    simp [y, ℓ, abs_arg_le_pi, log_im]
  let Y := (StrictMono.orderIsoOfSurjective y hymono (hys.continuous.surjective
    (tendsto_atTop_mono (fun t => by simp only [id_eq]; linarith [(abs_le.1 (hbound t)).1])
      ((tendsto_id.const_mul_atTop Real.two_pi_pos).atTop_add (tendsto_const_nhds (x := -π))))
    (tendsto_atBot_mono (fun t => by simp only [id_eq]; linarith [(abs_le.1 (hbound t)).2])
      ((tendsto_id.const_mul_atBot Real.two_pi_pos).atBot_add
        (tendsto_const_nhds (x := π)))))).toHomeomorph
  have hYy : ∀ t, Y t = y t := fun t => rfl
  have hYs : ContDiff ℝ ∞ Y.symm :=
    Homeomorph.contDiff_symm_deriv Y (fun t => (hconds t).2.1.ne') hyd hys
  set ρ : ℝ → ℝ := fun θ => (ℓ (Y.symm θ)).re
  have hρeq : ∀ t : ℝ, g (exp (ρ (y t) + y t * I)) = c t := fun t => by
    have : Y.symm (y t) = t := Y.symm_apply_apply t
    simp only [ρ, this, y, re_add_im, hℓexp]
    exact (hG _ (hconds t).1).2.2
  refine ⟨c, ρ, hcd, hcp, fun s t hst => ?_, fun t h0 => ?_, reCLM.contDiff.comp (hℓs.comp hYs),
    fun θ => ?_, fun θ => ?_, ?_⟩
  · have h1 : exp (ℓ s) = exp (ℓ t) := by rw [hℓexp, hℓexp, hst]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1.symm
    refine ⟨n, hymono.injective ?_⟩
    have hn' := congrArg im hn
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, I_re, I_im, mul_re] at hn'
    rw [hshiftn]
    simpa [y] using hn'
  · have := (hconds t).2.1
    simp [Φ, h0] at this
  · have hθ : Y.symm (θ + 2 * π) = Y.symm θ + 1 := Y.injective (by
      rw [Y.apply_symm_apply, hYy, hy1, ← hYy, Y.apply_symm_apply])
    simp only [ρ, hθ, hshift]
    simp
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hconds (Y.symm θ)).2.2.2
    simp only [ρ, ℓ, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one, mul_im,
      re_ofNat, im_ofNat, ofReal_im, zero_mul, add_zero, sub_zero, mem_Ioo]
    constructor <;> linarith
  · ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨y t, hρeq t⟩
    · rintro ⟨θ, rfl⟩
      refine ⟨Y.symm θ, ?_⟩
      have := hρeq (Y.symm θ)
      rw [show y (Y.symm θ) = θ from Y.apply_symm_apply θ] at this
      exact this.symm

/-- **Straightening, smooth circle.** An embedding of the closed disc regular near the circle has
the image of one that is regular inside and differs from it by regular changes of variable at the
circle. -/
theorem exists_straightening_of_sphere_subset {g : ℂ → ℂ} {O : Set ℂ} (hg : IsDiscEmbedding g)
    (hO : IsOpen O) (hreg : ∀ z ∈ O, IsRegularAt g z) (hS : sphere (0 : ℂ) 1 ⊆ O) :
    ∃ F : ℂ → ℂ, IsDiscEmbedding F ∧ F '' ball 0 1 = g '' ball 0 1 ∧
      F '' closedBall 0 1 = g '' closedBall 0 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, IsRegularAt F z) ∧
      ∀ ζ, ‖ζ‖ = 1 → ∀ p, ‖p‖ = 1 → F ζ = g p →
        ∃ Q, IsRegularAt Q ζ ∧ Q ζ = p ∧ ∀ᶠ y in 𝓝[closedBall 0 1] ζ, g (Q y) = F y := by
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hO hS
  obtain ⟨η, hη, hηexp⟩ := Metric.eventually_nhds_iff_ball.1
    ((Real.continuous_exp.continuousAt (x := (0 : ℝ))).eventually_mem (ball_mem_nhds _ hδ))
  set ε := η / 8
  have hε : 0 < ε := by positivity
  have hεO : ∀ u : ℂ, |u.re| ≤ 4 * ε → exp u ∈ O := fun u hu => hδO (mem_thickening_iff.2
    ⟨exp (u.im * I), by simp [norm_exp], by
      have h1 := hηexp u.re (by
        rw [mem_ball, Real.dist_eq, sub_zero]
        exact hu.trans_lt (by simp only [ε]; linarith))
      rw [mem_ball, Real.dist_eq, Real.exp_zero] at h1
      have e : exp u - exp (u.im * I) = ((Real.exp u.re - 1 : ℝ) : ℂ) * exp (u.im * I) := by
        conv_lhs => rw [← re_add_im u, exp_add]
        simp [sub_mul]
      rwa [Complex.dist_eq, e, norm_mul, norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]⟩)
  obtain ⟨c, ρ, hcd, hcp, hcinj, hcd0, hρs, hρp, hρb, hrange⟩ :=
    exists_analytic_graph hg hO hreg hε fun u hu => hεO u (hu.trans (by linarith))
  obtain ⟨hT, hTc, hTb, hTr, hTfix, hTside⟩ := stretchLog_spec hρs hρp hρb
  set Sh := hT.homeomorph hTc hTb
  have hShexp : ∀ u, Sh (exp u) = exp (stretchLog ρ ε u) := hT.expConj_exp
  have hShfix : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-2 * ε) → Sh z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [Sh, expConj]
    conv_lhs => rw [← exp_log h0]
    rw [hShexp, hTfix, exp_log h0]
    rwa [log_re, Real.log_le_iff_le_exp (norm_pos_iff.2 h0)]
  have hShball : ∀ z, ‖Sh z‖ ≤ 1 → ‖z‖ < 1 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    rw [← exp_log h0, hShexp, norm_exp, Real.exp_le_one_iff] at hz
    rw [← exp_log h0, norm_exp, Real.exp_lt_one_iff]
    exact ((hTside _).2.1 hz).trans_lt (hρb _).2
  set g' : ℂ → ℂ := fun z => g (Sh.symm z)
  have hsymm : MapsTo Sh.symm (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (hShball _ (by simpa using mem_closedBall_zero_iff.1 hz)).le
  have hg' : IsDiscEmbedding g' :=
    ⟨hg.continuousOn.comp Sh.symm.continuous.continuousOn hsymm,
      hg.injOn.comp Sh.symm.injective.injOn hsymm⟩
  obtain ⟨F₀, -, -, -, -, -, -, -, -, hF₀c, hF₀i, hF₀S, hF₀L⟩ :=
    exists_conformal_of_analytic hcd hcp hcinj hcd0
  have hF₀ : IsDiscEmbedding F₀ := ⟨hF₀c, hF₀i⟩
  have hS' : F₀ '' sphere 0 1 = g' '' sphere 0 1 := by
    rw [hF₀S, hrange]
    ext p
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨exp (stretchLog ρ ε (ρ θ + θ * I)), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_exp]
        have h1 := hTside (ρ θ + θ * I)
        have e1 : ((ρ θ : ℂ) + θ * I).re = ρ θ := by simp
        have e2 : ((ρ θ : ℂ) + θ * I).im = θ := by simp
        rw [e1, e2] at h1
        rw [le_antisymm (h1.2.2 le_rfl) (not_lt.1 fun h => lt_irrefl _ (h1.1.1 h)), Real.exp_zero]
      · simp only [g', ← hShexp, Homeomorph.symm_apply_apply]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have hz0 : Sh.symm z ≠ 0 := fun h => by
        have h1 := congrArg Sh h
        rw [Homeomorph.apply_symm_apply] at h1
        simp [h1, Sh, expConj] at hz
      set u := log (Sh.symm z)
      have hu : Sh (exp u) = z := by simp [u, exp_log hz0]
      rw [hShexp] at hu
      have hre : (stretchLog ρ ε u).re = 0 := by
        rw [← hu, norm_exp, Real.exp_eq_one_iff] at hz
        exact hz
      have hure : u.re = ρ u.im := le_antisymm ((hTside u).2.1 hre.le)
        (not_lt.1 fun h => ((hTside u).1.2 h).ne hre)
      refine ⟨u.im, ?_⟩
      show g (exp (ρ u.im + u.im * I)) = g (Sh.symm z)
      rw [← hure, re_add_im, exp_log hz0]
  have himcl : F₀ '' closedBall 0 1 = g' '' closedBall 0 1 :=
    (hF₀.image_closedBall_subset hg' hS').antisymm (hg'.image_closedBall_subset hF₀ hS'.symm)
  have himb : F₀ '' ball 0 1 = g' '' ball 0 1 := by
    rw [← closedBall_sdiff_sphere, hF₀i.image_sdiff_subset sphere_subset_closedBall,
      hg'.injOn.image_sdiff_subset sphere_subset_closedBall, himcl, hS']
  set G := invFunOn g (closedBall 0 1)
  set k : ℂ → ℂ := fun y => Sh (G (F₀ y))
  have hk : ∀ y ∈ closedBall (0 : ℂ) 1, G (F₀ y) ∈ closedBall (0 : ℂ) 1 ∧
      g (G (F₀ y)) = F₀ y ∧ k y ∈ closedBall (0 : ℂ) 1 := fun y hy => by
    obtain ⟨z, hz, hze⟩ : F₀ y ∈ g' '' closedBall 0 1 := himcl ▸ mem_image_of_mem F₀ hy
    have e : G (F₀ y) = Sh.symm z := by rw [← hze]; exact hg.injOn.leftInvOn_invFunOn (hsymm hz)
    exact ⟨e ▸ hsymm hz, by rw [e]; exact hze, by simpa [k, e] using hz⟩
  have hkim : ∀ s ⊆ closedBall (0 : ℂ) 1, F₀ '' s = g' '' s →
      (fun y => g (k y)) '' s = g '' s := fun s hs he => by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hze⟩ : F₀ y ∈ g' '' s := he ▸ mem_image_of_mem F₀ hy
      refine ⟨z, hz, ?_⟩
      show g z = g (Sh (G (F₀ y)))
      rw [← hze, show G (g' z) = Sh.symm z from hg.injOn.leftInvOn_invFunOn (hsymm (hs hz)),
        Homeomorph.apply_symm_apply]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hye⟩ : g' z ∈ F₀ '' s := he.symm ▸ mem_image_of_mem g' hz
      refine ⟨y, hy, ?_⟩
      show g (Sh (G (F₀ y))) = g z
      rw [hye, show G (g' z) = Sh.symm z from hg.injOn.leftInvOn_invFunOn (hsymm (hs hz)),
        Homeomorph.apply_symm_apply]
  have hGc : ContinuousOn (fun y => G (F₀ y)) (closedBall 0 1) :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp hF₀c
      fun y hy => ⟨_, (hk y hy).1, (hk y hy).2.1⟩
  -- a regular extension of the change of variable where it is not the identity
  have hext : ∀ y ∈ closedBall (0 : ℂ) 1, Real.exp (-3 * ε) < ‖G (F₀ y)‖ →
      ∃ Q, IsRegularAt Q y ∧ Q =ᶠ[𝓝[closedBall 0 1] y] k ∧ Q y = k y ∧ k y ∈ O := by
    intro y hy hbig
    obtain ⟨L, hL, hL0, hLe⟩ := hF₀L y hy
    have hne : G (F₀ y) ≠ 0 := fun h => by
      rw [h, norm_zero] at hbig
      exact lt_asymm hbig (Real.exp_pos _)
    obtain ⟨z, hz, hze⟩ : F₀ y ∈ g' '' closedBall 0 1 := himcl ▸ mem_image_of_mem F₀ hy
    have e : G (F₀ y) = Sh.symm z := by rw [← hze]; exact hg.injOn.leftInvOn_invFunOn (hsymm hz)
    have hlt : ‖G (F₀ y)‖ < 1 := by
      rw [e]; exact hShball _ (by simpa using mem_closedBall_zero_iff.1 hz)
    set u := log (G (F₀ y))
    have hu : exp u = G (F₀ y) := exp_log hne
    have hure : -3 * ε < u.re := by
      rw [log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.2 hne)]; exact hbig
    have hzO : G (F₀ y) ∈ O := hu ▸ hεO u (abs_le.2 ⟨by linarith, by
      have : u.re < 0 := by rw [log_re]; exact Real.log_neg (norm_pos_iff.2 hne) hlt
      linarith⟩)
    have hle : (stretchLog ρ ε u).re ≤ 0 := by
      have h2 : ‖Sh (exp u)‖ ≤ 1 := by rw [hu]; exact mem_closedBall_zero_iff.1 (hk y hy).2.2
      rwa [hShexp, norm_exp, Real.exp_le_one_iff] at h2
    have hkO : k y ∈ O := by
      show Sh (G (F₀ y)) ∈ O
      rw [← hu, hShexp]
      refine hεO _ (abs_le.2 ⟨?_, hle.trans (by linarith)⟩)
      rw [stretchLog_re]
      have h3 : 0 ≤ -ρ u.im * Real.smoothTransition ((u.re + 2 * ε) / (ρ u.im + 2 * ε)) :=
        mul_nonneg (by linarith [(hρb u.im).2]) (Real.smoothTransition.nonneg _)
      linarith
    have hLy : L y = F₀ y := hLe.self_of_nhdsWithin hy
    have hGr : IsRegularAt G (L y) := by
      rw [hLy, ← (hk y hy).2.1]
      exact (hreg _ hzO).invFunOn (mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall) hg.injOn
    exact ⟨Sh ∘ G ∘ L, (hT.isRegularAt hTr _).comp (hGr.comp (.of_complex hL hL0)),
      hLe.mono fun v hv => by simp [k, hv], by simp [k, hLy], hkO⟩
  refine ⟨fun y => g (k y), ⟨?_, ?_⟩, hkim _ ball_subset_closedBall himb, hkim _ Subset.rfl himcl,
    fun y hy => ?_, fun ζ hζ p hp hFp => ?_⟩
  · exact hg.continuousOn.comp (Sh.continuous.comp_continuousOn hGc) fun y hy => (hk y hy).2.2
  · exact fun a ha b hb hab => hF₀i ha hb (by
      rw [← (hk a ha).2.1, ← (hk b hb).2.1,
        Sh.injective (hg.injOn (hk a ha).2.2 (hk b hb).2.2 hab)])
  · have hyc := ball_subset_closedBall hy
    have hnh : 𝓝[closedBall 0 1] y = 𝓝 y :=
      nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall)
    by_cases hbig : Real.exp (-3 * ε) < ‖G (F₀ y)‖
    · obtain ⟨Q, hQ, hQe, hQy, hkO⟩ := hext y hyc hbig
      refine ((hQy.symm ▸ hreg _ hkO).comp hQ).congr_of_eventuallyEq ?_
      exact (hnh ▸ hQe).mono fun v hv => by simp only [comp_apply, hv]
    · obtain ⟨L, hL, hL0, hLe⟩ := hF₀L y hyc
      refine (IsRegularAt.of_complex hL hL0).congr_of_eventuallyEq ?_
      have hsmall : ∀ᶠ v in 𝓝 y, ‖G (F₀ v)‖ < Real.exp (-2 * ε) := by
        refine (hnh ▸ (hGc y hyc).norm.tendsto).eventually_lt_const
          ((not_lt.1 hbig).trans_lt (Real.exp_lt_exp.2 (by linarith)))
      filter_upwards [hsmall, hnh ▸ hLe,
        hnh ▸ (self_mem_nhdsWithin : closedBall (0 : ℂ) 1 ∈ 𝓝[closedBall 0 1] y)] with v hv hv' hvc
      show g (Sh (G (F₀ v))) = L v
      rw [hShfix _ hv.le, (hk v hvc).2.1, hv']
  · have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    have hkp : k ζ = p := hg.injOn (hk ζ hζc).2.2 (mem_closedBall_zero_iff.2 hp.le) hFp
    have hbig : Real.exp (-3 * ε) < ‖G (F₀ ζ)‖ := by
      refine not_le.1 fun h => ?_
      have h2 := hShfix _ (h.trans (Real.exp_le_exp.2 (by linarith)))
      have h3 : ‖k ζ‖ = 1 := by rw [hkp, hp]
      rw [show k ζ = G (F₀ ζ) from h2] at h3
      rw [h3] at h
      exact absurd h (not_le.2 (Real.exp_lt_one_iff.2 (by linarith)))
    obtain ⟨Q, hQ, hQe, hQy, -⟩ := hext ζ hζc hbig
    exact ⟨Q, hQ, hQy.trans hkp, hQe.mono fun v hv => by rw [hv]⟩

end Port
