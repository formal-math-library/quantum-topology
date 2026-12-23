/-
Coincidences of two curves that are limits of curves without coincidences.
-/
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Coincidences in a limit

Where two curves for the same structures agree, their difference in a chart vanishes to a finite
positive order or identically, and a zero of positive order survives under perturbation, as it
winds.  So if two sequences of continuous maps never agree and converge to the two curves, the
curves agree nowhere or, on a preconnected domain, everywhere.

## Main results

* `CauchyTransform.eventually_eq_zero_or_exists_pow_difference`: the order of a coincidence.
* `CauchyTransform.eqOn_of_limit_of_ne`: coincidences in a limit.
-/

open Set Filter Complex HeegaardFloer Metric
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace CauchyTransform

/-- The difference of two curves through one point is, in the frame of the field, a power times
a factor without zeros, or vanishes. -/
theorem eventually_eq_zero_or_exists_pow_difference {J : ℂ × ℂ → ℂ →L[ℝ] ℂ} {f g : ℂ → ℂ}
    {z₀ : ℂ} (hf : IsCurveAt J f z₀) (hg : IsCurveAt J g z₀) (heq : g z₀ = f z₀) :
    (∀ᶠ z in 𝓝 z₀, g z = f z) ∨ ∃ (m : ℕ) (q : ℂ → ℂ), 0 < m ∧ q z₀ ≠ 0 ∧
      (∀ᶠ z in 𝓝 z₀, ContinuousAt q z) ∧
        ∀ᶠ z in 𝓝 z₀, frame (J (z, f z)) (g z - f z) = (z - z₀) ^ m * q z := by
  set v : ℂ → ℂ := fun z => g z - f z
  obtain ⟨K, t, ht, hLip⟩ := (hf.field.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have hgd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 g z := hg.smooth.eventually (by simp)
  have hfd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 3 f z := hf.smooth.eventually (by simp)
  have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 v z := by
    filter_upwards [hgd, hfd] with z h1 h2
    exact (h1.of_le (by norm_num)).sub (h2.of_le (by norm_num))
  have hg1 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ g z 1‖ ≤ ‖fderiv ℝ g z₀ 1‖ + 1 :=
    (((hg.smooth.fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).norm.eventually_lt continuousAt_const (lt_add_one _)).mono
        fun z hz => hz.le
  have hmemf : ∀ᶠ z in 𝓝 z₀, (z, f z) ∈ t :=
    (continuousAt_id.prodMk hf.smooth.continuousAt).eventually_mem ht
  have hmemg : ∀ᶠ z in 𝓝 z₀, (z, g z) ∈ t := by
    refine (continuousAt_id.prodMk hg.smooth.continuousAt).eventually_mem ?_
    show t ∈ 𝓝 (z₀, g z₀)
    rwa [heq]
  set c : ℝ := K * (‖fderiv ℝ g z₀ 1‖ + 1)
  have hineq : ∀ᶠ z in 𝓝 z₀,
      ‖fderiv ℝ v z I - J (z, f z) (fderiv ℝ v z 1)‖ ≤ c * ‖v z‖ := by
    filter_upwards [hf.equation, hg.equation, hmemf, hmemg, hg1, hgd, hfd]
      with z ef eg h1 h2 h3 h4 h5
    have hd : ∀ a, fderiv ℝ v z a = fderiv ℝ g z a - fderiv ℝ f z a := fun a => by
      show fderiv ℝ (fun z => g z - f z) z a = _
      rw [fderiv_fun_sub (h4.differentiableAt (by norm_num)) (h5.differentiableAt (by norm_num))]
      rfl
    rw [hd, hd, ef, eg, map_sub, sub_sub_sub_cancel_right, ← sub_apply]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hLip.norm_sub_le h2 h1) h3
      (norm_nonneg _) (by positivity))).trans (le_of_eq ?_)
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _), v, c]
    ring
  refine (eventually_eq_zero_or_exists_pow_of_field hf.contDiffAt_field hf.sq_field hf.positive
    hv hineq).imp (fun h => h.mono fun z hz => sub_eq_zero.1 hz) ?_
  rintro ⟨m, q, hq, hqc, hqm⟩
  refine ⟨m, q, Nat.pos_of_ne_zero fun hm => ?_, hq, hqc, hqm⟩
  have h := hqm.self_of_nhds
  simp [v, heq, hm] at h
  exact hq h.symm

/-- A positive power does not have a continuous logarithm on a circle. -/
theorem not_exists_log_pow {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere z₀ r)) :
    ¬ ∀ z ∈ sphere z₀ r, exp (g z) = (z - z₀) ^ m := by
  intro h
  set γ : ℝ → ℂ := fun θ => z₀ + r * exp (θ * I)
  have hγ : ∀ θ, γ θ ∈ sphere z₀ r := fun θ => by
    simp [γ, norm_exp_ofReal_mul_I, abs_of_pos hr]
  set F : ℝ → ℝ := fun θ => (g (γ θ)).im - m * θ
  have hF : Continuous F :=
    (continuous_im.comp (hg.comp_continuous (by fun_prop) hγ)).sub (by fun_prop)
  have hval : ∀ θ, ∃ n : ℤ, F θ = n * (2 * π) := fun θ => by
    have h1 : exp (g (γ θ)) = exp (m * (Real.log r + θ * I)) := by
      rw [h _ (hγ θ), exp_nat_mul, exp_add, ← ofReal_exp, Real.exp_log hr]
      simp [γ]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by simp [F, hn]⟩
  have hconst : F 0 = F (2 * π) := by
    choose n hn using hval
    have hnc : IsLocallyConstant n := by
      refine (IsLocallyConstant.iff_continuous _).2
        (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_)
      refine (hF.div_const (2 * π)).congr fun θ => ?_
      rw [Function.comp_apply, hn, mul_div_cancel_right₀ _ (by positivity)]
    rw [hn, hn, hnc.apply_eq_of_preconnectedSpace 0 (2 * π)]
  have hper : γ (2 * π) = γ 0 := by
    simp only [γ]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [F, hper] at hconst
  have : (m : ℝ) * (2 * π) = 0 := by linarith
  simp [hm.ne', Real.pi_ne_zero] at this

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {W : ℂ → ℂ} {s : Set ℂ} {U₁ U₂ : ℂ → S} {U₁' U₂' : ℕ → ℂ → S}

/-- **Coincidences in a limit.**  Two curves on a preconnected domain that are limits of maps
which never agree agree everywhere as soon as they agree at one point. -/
theorem eqOn_of_limit_of_ne (h₁ : IsSurfaceCurveOn J U₁ W s) (h₂ : IsSurfaceCurveOn J U₂ W s)
    (hs : IsPreconnected s)
    (hl₁ : ∀ z ∈ s, Tendsto (fun a : ℕ × ℂ => U₁' a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₁ z)))
    (hl₂ : ∀ z ∈ s, Tendsto (fun a : ℕ × ℂ => U₂' a.1 a.2) (atTop ×ˢ 𝓝 z) (𝓝 (U₂ z)))
    (hne : ∀ z ∈ s, ∃ N ∈ 𝓝 z, ∀ᶠ n in atTop, ContinuousOn (U₁' n) N ∧ ContinuousOn (U₂' n) N ∧
      ∀ y ∈ N, U₁' n y ≠ U₂' n y) {z₁ : ℂ} (hz₁ : z₁ ∈ s) (h : U₁ z₁ = U₂ z₁) :
    EqOn U₁ U₂ s := by
  have hloc : ∀ z₀ ∈ s, U₁ z₀ = U₂ z₀ → U₁ =ᶠ[𝓝 z₀] U₂ := by
    intro z₀ hz₀ h0
    set φ := chartAt ℂ (U₁ z₀)
    set f := φ ∘ U₁
    set g := φ ∘ U₂
    have hf := isCurveAt_chart h₁ hz₀
    have hg := isCurveAt_chart h₂ hz₀
    rw [← h0] at hg
    have hsrc : ∀ᶠ z in 𝓝 z₀, U₁ z ∈ φ.source ∧ U₂ z ∈ φ.source := by
      refine ((h₁.smooth.continuousOn.continuousAt (h₁.isOpen.mem_nhds hz₀)).eventually_mem
        (φ.open_source.mem_nhds (mem_chart_source ℂ _))).and
        ((h₂.smooth.continuousOn.continuousAt (h₂.isOpen.mem_nhds hz₀)).eventually_mem ?_)
      exact φ.open_source.mem_nhds (h0 ▸ mem_chart_source ℂ _)
    rcases eventually_eq_zero_or_exists_pow_difference hf hg (congrArg φ h0.symm) with
      hz | ⟨m, q, hm, hq, hqc, hqm⟩
    · filter_upwards [hz, hsrc] with z hz hz'
      exact (φ.injOn hz'.2 hz'.1 hz).symm
    exfalso
    set Jf : ℂ → ℂ →L[ℝ] ℂ := fun z =>
      PathCoefficients.coefficients J (U₁ z₀) ((W z).re, f z) with hJf
    obtain ⟨K, hK, hKev⟩ := exists_le_norm_frame (j := Jf) hf.contDiffAt_field.continuousAt
      hf.positive
    obtain ⟨N, hN, hnN⟩ := hne z₀ hz₀
    have hev₁ : ∀ᶠ a in atTop ×ˢ 𝓝 z₀, U₁' a.1 a.2 ∈ φ.source ∧ U₂' a.1 a.2 ∈ φ.source :=
      ((hl₁ z₀ hz₀).eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _))).and
        ((hl₂ z₀ hz₀).eventually_mem (φ.open_source.mem_nhds (h0 ▸ mem_chart_source ℂ _)))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev₁
    have hcj : ∀ᶠ z in 𝓝 z₀, ContinuousAt Jf z :=
      (hf.contDiffAt_field.eventually (by simp)).mono fun z hz => hz.continuousAt
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hpb.and (hsrc.and (hqm.and
      (hqc.and ((hqc.self_of_nhds.eventually_ne hq).and (hKev.and (hcj.and
        ((eventually_mem_set.2 hN).and (eventually_mem_set.2 (h₁.isOpen.mem_nhds hz₀))))))))))
    choose hb hsr hqz hqc' hq0 hKz hjc hbN hbs using hball
    set r := R / 2
    have hr : 0 < r := half_pos hR
    have hsub : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
    have hsph : sphere z₀ r ⊆ ball z₀ R := sphere_subset_closedBall.trans hsub
    -- the differences of the sequences in the frame
    set d : ℕ → ℂ → ℂ := fun n z => frame (Jf z) (φ (U₂' n z) - φ (U₁' n z))
    set d₀ : ℂ → ℂ := fun z => (z - z₀) ^ m * q z
    have hd₀ne : ∀ z ∈ sphere z₀ r, d₀ z ≠ 0 := fun z hz =>
      mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne'))) (hq0 z (hsph hz))
    have hframe : Continuous fun T : ℂ →L[ℝ] ℂ => frame T := by
      unfold frame
      fun_prop
    have hratio : ∀ z ∈ sphere z₀ r,
        ∀ᶠ a in atTop ×ˢ 𝓝 z, z ∈ sphere z₀ r → a.2 ∈ sphere z₀ r →
          ‖d a.1 a.2 / d₀ a.2 - 1‖ < 1 := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := hsr z (hsph hz)
      have hzs : z ∈ s := hbs z (hsph hz)
      have t1 : Tendsto (fun a : ℕ × ℂ => φ (U₂' a.1 a.2) - φ (U₁' a.1 a.2)) (atTop ×ˢ 𝓝 z)
          (𝓝 (φ (U₂ z) - φ (U₁ z))) :=
        ((φ.continuousAt hz2).tendsto.comp (hl₂ z hzs)).sub
          ((φ.continuousAt hz1).tendsto.comp (hl₁ z hzs))
      have t2 : Tendsto (fun a : ℕ × ℂ => frame (Jf a.2)) (atTop ×ˢ 𝓝 z) (𝓝 (frame (Jf z))) :=
        ((hframe.continuousAt.tendsto).comp (hjc z (hsph hz)).tendsto).comp tendsto_snd
      have t3 : Tendsto (fun a : ℕ × ℂ => d₀ a.2) (atTop ×ˢ 𝓝 z) (𝓝 (d₀ z)) :=
        ((((continuousAt_id.sub continuousAt_const).pow m).mul (hqc' z (hsph hz))).tendsto).comp
          tendsto_snd
      have t12 := (isBoundedBilinearMap_apply.continuous.tendsto
        (frame (Jf z), φ (U₂ z) - φ (U₁ z))).comp (t2.prodMk_nhds t1)
      have t4 := ((t12.div t3 (hd₀ne z hz)).sub_const 1).norm
      refine (t4.eventually (gt_mem_nhds ?_)).mono fun a ha _ _ => ha
      have e : frame (Jf z) (φ (U₂ z) - φ (U₁ z)) = d₀ z := hqz z (hsph hz)
      rw [e, div_self (hd₀ne z hz)]
      simp
    have hall : ∀ᶠ n in atTop, ∀ z ∈ sphere z₀ r, ‖d n z / d₀ z - 1‖ < 1 := by
      refine (isCompact_sphere z₀ r).induction_on (p := fun A => ∀ᶠ n in atTop, ∀ z ∈ A,
        z ∈ sphere z₀ r → ‖d n z / d₀ z - 1‖ < 1) ?_ ?_ ?_ ?_ |>.mono fun n hn z hz => hn z hz hz
      · exact Eventually.of_forall fun n z hz => hz.elim
      · exact fun A B hAB hB => hB.mono fun n hn z hz => hn z (hAB hz)
      · exact fun A B hA hB => (hA.and hB).mono fun n hn z hz =>
          hz.elim (hn.1 z) (hn.2 z)
      · intro z hz
        obtain ⟨qa, hqa, qb, hqb, hqab⟩ := eventually_prod_iff.1 (hratio z hz)
        exact ⟨{y | qb y}, mem_nhdsWithin_of_mem_nhds hqb,
          hqa.mono fun n hn y hy hy' => hqab hn hy hz hy'⟩
    obtain ⟨n, hn, hna, hnc₁, hnc₂, hnne⟩ := (hall.and (hpa.and hnN)).exists
    -- logarithms on the discs
    have hdne : ∀ z ∈ ball z₀ R, d n z ≠ 0 := fun z hz h' => by
      have h2 := hKz z hz (φ (U₂' n z) - φ (U₁' n z))
      rw [show frame (Jf z) (φ (U₂' n z) - φ (U₁' n z)) = 0 from h', norm_zero, mul_zero,
        norm_le_zero_iff, sub_eq_zero] at h2
      obtain ⟨e1, e2⟩ := hab hna (hb z hz)
      exact hnne z (hbN z hz) (φ.injOn e1 e2 h2.symm)
    have hdc : ContinuousOn (d n) (ball z₀ R) := fun z hz => by
      obtain ⟨e1, e2⟩ := hab hna (hb z hz)
      have hcN : ball z₀ R ⊆ N := fun y hy => hbN y hy
      exact ((hframe.continuousAt.comp (hjc z hz)).continuousWithinAt).clm_apply
        (((φ.continuousAt e2).comp_continuousWithinAt ((hnc₂.mono hcN) z hz)).sub
          ((φ.continuousAt e1).comp_continuousWithinAt ((hnc₁.mono hcN) z hz)))
    have hsimple : IsSimplyConnected (ball z₀ R) := by
      have := (convex_ball z₀ R).contractibleSpace ⟨z₀, mem_ball_self hR⟩
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hLc, hL⟩ := exists_continuousOn_eqOn_exp_comp hsimple isOpen_ball hdc
      (by rintro ⟨z, hz, h'⟩; exact hdne z hz h')
    obtain ⟨Lq, hLqc, hLq⟩ := exists_continuousOn_eqOn_exp_comp hsimple isOpen_ball
      (g := q) (fun z hz => (hqc' z hz).continuousWithinAt)
      (by rintro ⟨z, hz, h'⟩; exact hq0 z hz h')
    refine not_exists_log_pow (z₀ := z₀) hr hm
      (g := fun z => L z - log (d n z / d₀ z) - Lq z) ?_ fun (z : ℂ) (hz : z ∈ sphere z₀ r) => ?_
    · refine ((hLc.mono hsph).sub (ContinuousOn.clog ?_ fun z hz => ?_)).sub (hLqc.mono hsph)
      · exact (hdc.mono hsph).div (fun z hz => (((continuousAt_id.sub continuousAt_const).pow m).mul
          (hqc' z (hsph hz))).continuousWithinAt) hd₀ne
      · have h' := mem_slitPlane_of_norm_lt_one (hn z hz)
        rwa [add_sub_cancel] at h'
    · have h1 : d n z / d₀ z ≠ 0 := div_ne_zero (hdne z (hsph hz)) (hd₀ne z hz)
      have e1 : exp (L z) = d n z := hL (hsph hz)
      have e2 : exp (Lq z) = q z := hLq (hsph hz)
      rw [exp_sub, exp_sub, exp_log h1, e1, e2]
      have := hdne z (hsph hz)
      have := hq0 z (hsph hz)
      have := hd₀ne z hz
      simp only [d₀] at *
      field_simp
  have hopen : IsOpen {z ∈ s | U₁ z = U₂ z} := isOpen_iff_mem_nhds.2 fun z hz =>
    inter_mem (h₁.isOpen.mem_nhds hz.1) (hloc z hz.1 hz.2)
  intro z hz
  have hsub := hs.subset_of_closure_inter_subset hopen ⟨z₁, hz₁, hz₁, h⟩ (fun y hy => ⟨hy.2, by
    have := mem_closure_iff_nhdsWithin_neBot.1 hy.1
    refine tendsto_nhds_unique (f := U₂) (l := 𝓝[{z ∈ s | U₁ z = U₂ z}] y) (a := U₁ y) (b := U₂ y)
      ?_ ?_
    · exact ((h₁.smooth.continuousOn.continuousAt (h₁.isOpen.mem_nhds hy.2)).mono_left
        nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun x hx => hx.2)
    · exact (h₂.smooth.continuousOn.continuousAt (h₂.isOpen.mem_nhds hy.2)).mono_left
        nhdsWithin_le_nhds⟩)
  exact (hsub hz).2

end CauchyTransform

end
