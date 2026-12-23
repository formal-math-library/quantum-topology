/-
The denominator of the recursion kernel is not zero.
-/
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder
import Canon.Lemmas.StatementNotions.EynardOrantin.Unique
import Canon.Lemmas.TopologicalRecursion.Reparametrise

/-!
# Conjugate points are separated by `v`

Near a ramification point the functions `m²` and `ℓ` separate the points.  The first agrees at
conjugate points, so that the second does not.  Hence `v(p) - v(p̄)`, by which the recursion kernel
is divided, is not zero.

## Main result

* `EynardOrantin.SpectralCurve.eventually_chartIntegral_ne_zero`: this claim.
-/

noncomputable section

open Filter TopologicalRecursion Metric
open scoped Topology Manifold

namespace EynardOrantin

/-- The exponential of the integral of a logarithmic derivative is the quotient of the values. -/
theorem eventually_exp_valueDiff {f dy : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a ≠ 0)
    (hd : dy =ᶠ[𝓝 a] logDeriv f) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (a, a), Complex.exp (valueDiff dy x.1 x.2) = f x.1 / f x.2 := by
  obtain ⟨G, hG, hG', hv⟩ := exists_valueDiff_eq_sub ((hf.deriv.div hf h0).congr hd.symm)
  have h1 : ∀ᶠ z in 𝓝 a, HasDerivAt (fun z => f z * Complex.exp (-G z)) 0 z ∧ f z ≠ 0 := by
    filter_upwards [hf.eventually_analyticAt, hG.eventually_analyticAt, hG', hd,
      hf.continuousAt.eventually_ne h0] with z h2 h3 h4 h5 h6
    refine ⟨(h2.differentiableAt.hasDerivAt.mul
      h3.differentiableAt.hasDerivAt.fun_neg.cexp).congr_deriv ?_, h6⟩
    rw [h4, h5, logDeriv_apply]
    field_simp
    ring
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [hv, prod_mem_nhds (ball_mem_nhds a hε) (ball_mem_nhds a hε)] with x h2 h3
  have h4 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
    (fun u hu => (hb u hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hb u hu).1.deriv) h3.1 h3.2
  simp only [Complex.exp_neg] at h4
  rw [h2, Complex.exp_sub, div_eq_div_iff (Complex.exp_ne_zero _) (hb _ h3.2).2]
  have := Complex.exp_ne_zero (G x.1)
  have := Complex.exp_ne_zero (G x.2)
  field_simp at h4
  linear_combination -h4

/-- A meromorphic function whose logarithmic derivative has no pole has no zero or pole. -/
theorem exists_eq_of_logDeriv {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a)
    (h : meromorphicOrderAt f a ≠ ⊤)
    (hd : Tendsto (fun z => (z - a) * logDeriv f z) (𝓝[≠] a) (𝓝 0)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧ f =ᶠ[𝓝[≠] a] g := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
  suffices h0 : n = 0 by
    subst h0
    exact ⟨g, hg, hg0, hfg.mono fun z hz => by simpa using hz⟩
  have hfg' : f =ᶠ[𝓝[≠] a] fun z => (z - a) ^ n * g z := hfg
  have h1 : ∀ᶠ z in 𝓝[≠] a, (z - a) * logDeriv f z = n + (z - a) * logDeriv g z := by
    filter_upwards [hfg'.nhdsNE_deriv, hfg', self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hg0),
      mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt] with z h3 h4 h5 h6 h7
    have h8 : z - a ≠ 0 := sub_ne_zero.2 h5
    have h9 : HasDerivAt (fun z => (z - a) ^ n * g z)
        (n * (z - a) ^ (n - 1) * 1 * g z + (z - a) ^ n * deriv g z) z :=
      (HasDerivAt.comp (h := fun z => z - a) z (hasDerivAt_zpow n _ (Or.inl h8))
        ((hasDerivAt_id z).sub_const a)).mul h7.differentiableAt.hasDerivAt
    rw [logDeriv_apply, h3, h9.deriv, h4, logDeriv_apply, zpow_sub_one₀ h8]
    have := zpow_ne_zero n h8
    field_simp
  have h3 : Tendsto (fun z => (n : ℂ) + (z - a) * logDeriv g z) (𝓝[≠] a) (𝓝 n) := by
    have : ContinuousAt (fun z => (n : ℂ) + (z - a) * logDeriv g z) a := by
      have := (hg.deriv.div hg hg0).continuousAt
      exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul this)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact_mod_cast tendsto_nhds_unique (h3.congr' (h1.mono fun z hz => hz.symm)) hd

namespace SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {S : SpectralCurve x ℓ A B d}

/-- Near a ramification point `v` takes different values at conjugate points, so that the recursion
kernel has no zero in its denominator. -/
theorem eventually_chartIntegral_ne_zero {a : X} (ha : a ∈ S.ramification) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), chartIntegral S.dv a (S.conj a z) z ≠ 0 := by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
    S.isDeckInvolution_conj a ha
  set c := extChartAt 𝓘(ℂ) a a with hc
  set φ := (extChartAt 𝓘(ℂ) a).symm
  have hlim : Tendsto (S.conj a) (𝓝 c) (𝓝 c) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  have hpair : Tendsto (fun z => (z, S.conj a z)) (𝓝[≠] c) (𝓝 (c, c)) :=
    (tendsto_id.prodMk_nhds hlim).mono_left nhdsWithin_le_nhds
  have hd : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Supplements.ExponentialCurve.exponent_ne_zero S)
  have hdu : (fun z => d * chartCoeff S.du a z) =ᶠ[𝓝 c] logDeriv (x ∘ φ) := by
    filter_upwards [chartCoeff_du x a (c := d)] with z hz
    exact (congrArg ((d : ℂ) * ·) hz).trans (mul_div_cancel₀ _ hd)
  have hord : meromorphicOrderAt (x ∘ φ) c ≠ ⊤ := fun h => by
    have h1 : x ∘ φ =ᶠ[𝓝[≠] c] fun _ => 0 := meromorphicOrderAt_eq_top_iff.1 h
    have h2 : chartCoeff S.du a =ᶠ[𝓝[≠] c] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hdu, h1] with z h2 h3
      rw [logDeriv_apply, h3, div_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left hd
    have h3 : chartCoeff S.du a =ᶠ[𝓝 c] fun _ => 0 := (eventually_nhdsWithin_iff.1 h2).mono
      fun z hz => by
        by_cases h : z = c
        · rw [h]
          exact hσ.2.2.2.2.2.1
        · exact hz h
    exact hσ.2.2.2.2.2.2 (by rw [h3.deriv_eq, deriv_const])
  have hdu' : Tendsto (fun z => (z - c) * (d * chartCoeff S.du a z)) (𝓝 c) (𝓝 0) := by
    have h1 : Tendsto (fun z => (z - c) * (d * chartCoeff S.du a z)) (𝓝 c)
        (𝓝 ((c - c) * (d * chartCoeff S.du a c))) :=
      ((continuous_id.sub continuous_const).tendsto c).mul
        (tendsto_const_nhds.mul hσ.2.2.2.2.1.continuousAt.tendsto)
    rwa [sub_self, zero_mul] at h1
  obtain ⟨y, hy, hy0, hxy⟩ := exists_eq_of_logDeriv (S.meromorphic a).1 hord
    ((hdu'.congr' (hdu.mono fun z hz => congrArg ((z - c) * ·) hz)).mono_left nhdsWithin_le_nhds)
  have hdy : (fun z => d * chartCoeff S.du a z) =ᶠ[𝓝 c] logDeriv y := by
    refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (analyticAt_const.mul hσ.2.2.2.2.1).continuousAt (hy.deriv.div hy hy0).continuousAt).1 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hdu, hxy, hxy.nhdsNE_deriv] with z h2 h3 h4
    have h5 : logDeriv (x ∘ φ) z = logDeriv y z := by
      rw [logDeriv_apply, logDeriv_apply]
      exact congrArg₂ _ h4 h3
    exact h2.trans h5
  obtain ⟨hℓ, hℓ0⟩ := S.regular a ha
  have hdv : chartCoeff S.dv a =ᶠ[𝓝 c] logDeriv (ℓ ∘ φ) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a] with z hz using chartCoeff_dlog ℓ hz
  have hσ' : Tendsto (S.conj a) (𝓝[≠] c) (𝓝[≠] c) := tendsto_nhdsWithin_iff.2
    ⟨hlim.mono_left nhdsWithin_le_nhds, hσ.eventually_ne.mono fun _ hz => hz.2⟩
  obtain ⟨s, hs, hinj⟩ := S.exists_finite_injOn
  have hs' := eventually_symm_notMem hs a
  have ht := extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a
  filter_upwards [hpair.eventually (eventually_exp_valueDiff hy hy0 hdy),
    hpair.eventually (eventually_exp_valueDiff hℓ (by rwa [Function.comp_apply, extChartAt_to_inv])
      hdv), mem_nhdsWithin_of_mem_nhds hσ.eventually_valueDiff_eq_zero, hs', hσ'.eventually hs',
    hxy, hσ'.eventually hxy, mem_nhdsWithin_of_mem_nhds ht, mem_nhdsWithin_of_mem_nhds (hlim ht),
    hσ.eventually_ne] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have key : ∀ {f : ℂ → ℂ}, 1 = f z / f (S.conj a z) → f z = f (S.conj a z) := fun {f} h =>
    eq_of_div_eq_one h.symm
  have e1 : valueDiff (fun z => d * chartCoeff S.du a z) z (S.conj a z) = 0 := by
    rw [valueDiff, intervalIntegral.integral_const_mul, mul_left_comm]
    exact mul_eq_zero_of_right _ h3
  have e2 : valueDiff (chartCoeff S.dv a) z (S.conj a z) = 0 := h11
  rw [e1, Complex.exp_zero] at h1
  rw [e2, Complex.exp_zero] at h2
  exact h10.1 ((extChartAt 𝓘(ℂ) a).symm.injOn h9 h8
    (hinj h5 h4 (Prod.ext (h7.trans ((key h1).symm.trans h6.symm)) (key h2).symm)))

end SpectralCurve

end EynardOrantin
