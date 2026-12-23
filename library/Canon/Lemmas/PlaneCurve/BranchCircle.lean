/-
Small circles on an analytic curve through the origin of `ℂ²`.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Small spheres meet an analytic curve in circles

Let `γ` be an analytic curve in `ℂ²` with `γ 0 = 0`, not identically zero.  It is `z ↦ z ^ m • g z`
with `g 0 ≠ 0`, so that `z ↦ |g z| ^ (1 / m) • z` is a change of the parameter which keeps the
argument and turns the distance of `γ z` from the origin into `|z| ^ m`.  Hence every small sphere
about the origin meets the curve in one circle, which depends smoothly on the radius and runs as
the boundary of the part of the curve in the ball.

## Main results

* `PlaneCurve.exists_radialInverse`: the inverse of this change of parameter.
* `PlaneCurve.exists_branchCircles`: the circles, their smoothness, their orientation and the
  fact that they exhaust the points of the curve on the sphere.
-/

noncomputable section

open Metric Set Filter Function
open scoped Topology ContDiff ComplexConjugate

namespace PlaneCurve

/-- The squared distance from the origin, pulled back along a smooth map, is smooth. -/
theorem contDiffAt_normSq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ × ℂ} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => Complex.normSq (g y).1 + Complex.normSq (g y).2) x := by
  have h : ∀ {h : E → ℂ}, ContDiffAt ℝ ∞ h x →
      ContDiffAt ℝ ∞ (fun y => Complex.normSq (h y)) x := fun hh => by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x hh).mul
      (Complex.reCLM.contDiff.contDiffAt.comp x hh)).add
      ((Complex.imCLM.contDiff.contDiffAt.comp x hh).mul
        (Complex.imCLM.contDiff.contDiffAt.comp x hh))
  exact (h (contDiffAt_fst.comp x hg)).add (h (contDiffAt_snd.comp x hg))

/-- The change of parameter of an analytic curve through the origin that keeps the argument and
makes the distance from the origin a power of the modulus, inverted near zero: the real part of
`⟪γ, z γ'⟫` is positive on its image, off zero. -/
theorem exists_radialInverse {γ : ℂ → ℂ × ℂ} (hγ : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0)
    (hne : ¬∀ᶠ z in 𝓝 0, γ z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ (m : ℕ) (Ψ : ℂ → ℂ) (R r : ℝ), 0 < m ∧ 0 < R ∧ 0 < r ∧
      ContDiffOn ℝ ∞ Ψ (ball 0 R) ∧ InjOn Ψ (ball 0 R) ∧
      (∀ w ∈ ball 0 R, Ψ w ∈ U ∧ AnalyticAt ℂ γ (Ψ w) ∧ (∃ c : ℝ, 0 < c ∧ Ψ w = c • w) ∧
        Complex.normSq (γ (Ψ w)).1 + Complex.normSq (γ (Ψ w)).2 = ‖w‖ ^ (2 * m) ∧
        (w ≠ 0 → 0 < (conj (γ (Ψ w)).1 * (Ψ w * (deriv γ (Ψ w)).1) +
          conj (γ (Ψ w)).2 * (Ψ w * (deriv γ (Ψ w)).2)).re)) ∧
      ∀ t ∈ ball 0 r, ∃ w ∈ ball 0 R, Ψ w = t := by
  obtain ⟨n, g, hg, hg0, heq⟩ := hγ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [sub_zero] at heq
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h => hg0 ?_
    have := heq.self_of_nhds
    rw [h0, h, pow_zero, one_smul] at this
    exact this.symm
  set N : ℂ → ℝ := fun z => Complex.normSq (g z).1 + Complex.normSq (g z).2 with hN
  have hN0 : 0 < N 0 := by
    refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      fun h => hg0 ?_
    rw [eq_comm, hN, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _), Complex.normSq_eq_zero, Complex.normSq_eq_zero] at h
    exact Prod.ext h.1 h.2
  set p : ℝ := (2 * n : ℝ)⁻¹ with hp
  set Φ : ℂ → ℂ := fun z => (N z ^ p) • z with hΦdef
  set D : ℂ → ℝ := fun z => ((n : ℂ) * (conj (g z).1 * (g z).1 + conj (g z).2 * (g z).2) +
    (conj (g z).1 * (z * (deriv g z).1) + conj (g z).2 * (z * (deriv g z).2))).re with hD
  have hgC : ∀ {z}, AnalyticAt ℂ g z → ContDiffAt ℝ ∞ g z := fun h =>
    (h.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hNC : ∀ {z}, AnalyticAt ℂ g z → ContDiffAt ℝ ∞ N z := fun h =>
    contDiffAt_normSq_add (hgC h)
  have hΦC : ∀ {z}, AnalyticAt ℂ g z → 0 < N z → ContDiffAt ℝ ∞ Φ z := fun h hz =>
    ((hNC h).rpow_const_of_ne hz.ne').smul contDiffAt_id
  -- the derivative at the origin
  set c₀ : ℝ := N 0 ^ p with hc₀
  have hc₀pos : 0 < c₀ := Real.rpow_pos_of_pos hN0 _
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ c₀ hc₀pos.ne').toContinuousLinearEquiv
  have hd : HasFDerivAt Φ (e : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun z => N z ^ p) (fderiv ℝ (fun z => N z ^ p) 0) 0 :=
      (((hNC hg).rpow_const_of_ne hN0.ne').differentiableAt (by simp)).hasFDerivAt
    refine (h1.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
    ext v
    simp [e, hc₀]
  have hΦ0 : ContDiffAt ℝ ∞ Φ 0 := hΦC hg hN0
  set P := hΦ0.toOpenPartialHomeomorph Φ hd (by simp) with hP
  have hPc : ∀ z, P z = Φ z := fun z =>
    congrFun (hΦ0.toOpenPartialHomeomorph_coe hd (by simp)) z
  have h0s : (0 : ℂ) ∈ P.source := hΦ0.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hΦz : Φ 0 = 0 := smul_zero _
  have h0t : (0 : ℂ) ∈ P.target := by
    have := P.map_source h0s
    rwa [hPc, hΦz] at this
  have hsymm0 : P.symm 0 = 0 := by
    have := P.left_inv h0s
    rwa [hPc, hΦz] at this
  -- a good neighbourhood in the source
  have hder : ∀ᶠ z in 𝓝 (0 : ℂ),
      fderiv ℝ Φ z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) := by
    have hc : ContinuousAt (fderiv ℝ Φ) 0 :=
      (hΦ0.fderiv_right (m := 0) (by simp)).continuousAt
    exact hc.preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, hd.fderiv.symm⟩)
  have hDpos : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < D z := by
    have hcont : ContinuousAt D 0 := by
      have h1 := hg.continuousAt
      have h2 := hg.deriv.continuousAt
      simp only [hD]
      fun_prop
    refine hcont.eventually (lt_mem_nhds ?_)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hD, ← Complex.normSq_eq_conj_mul_self]
    simpa using mul_pos hn' hN0
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U ∧ z ∈ P.source ∧ AnalyticAt ℂ γ z ∧ AnalyticAt ℂ g z ∧
      0 < N z ∧ (∀ᶠ y in 𝓝 z, γ y = y ^ n • g y) ∧ 0 < D z ∧
      fderiv ℝ Φ z ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) := by
    filter_upwards [hU, P.open_source.mem_nhds h0s, hγ.eventually_analyticAt,
      hg.eventually_analyticAt, (hNC hg).continuousAt.eventually (lt_mem_nhds hN0),
      heq.eventually_nhds, hDpos, hder] with z h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hev' : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ P.target ∧ _ :=
    (eventually_of_mem (P.open_target.mem_nhds h0t) fun w hw => hw).and
      ((P.continuousAt_symm h0t).tendsto.eventually (by rw [hsymm0]; exact hev))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev'
  have hmap : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ P.source ∧ Φ t ∈ ball (0 : ℂ) R := by
    refine (eventually_of_mem (P.open_source.mem_nhds h0s) fun t ht => ht).and
      (hΦ0.continuousAt.preimage_mem_nhds ?_)
    rw [hΦz]
    exact ball_mem_nhds _ hR
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hmap
  refine ⟨n, P.symm, R, r, hn, hR, hr, fun w hw => ?_, ?_, fun w hw => ?_, fun t ht => ?_⟩
  · obtain ⟨hwt, -, -, -, hga, hNw, -, -, f', hf'⟩ := hball w hw
    have hC := hΦC hga hNw
    have hPf : (P : ℂ → ℂ) = Φ := funext hPc
    refine (P.contDiffAt_symm hwt (f₀' := f') ?_ (by rw [hPf]; exact hC)).contDiffWithinAt
    rw [hPf, hf']
    exact (hC.differentiableAt (by simp)).hasFDerivAt
  · exact P.symm.injOn.mono fun w hw => (hball w hw).1
  · obtain ⟨hwt, hzU, -, hγa, hga, hNz, heqz, hDz, -⟩ := hball w hw
    set z := P.symm w
    have hw' : w = (N z ^ p) • z := by
      rw [show (N z ^ p) • z = Φ z from rfl, ← hPc, P.right_inv hwt]
    have hcpos : 0 < N z ^ p := Real.rpow_pos_of_pos hNz _
    refine ⟨hzU, hγa, ⟨(N z ^ p)⁻¹, inv_pos.2 hcpos, ?_⟩, ?_, fun hw0 => ?_⟩
    · rw [hw', smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
    · have h1 : ‖w‖ ^ (2 * n) = N z * ‖z‖ ^ (2 * n) := by
        rw [hw', norm_smul, Real.norm_of_nonneg hcpos.le, mul_pow, ← Real.rpow_natCast (_ ^ p),
          ← Real.rpow_mul hNz.le]
        congr 1
        rw [hp, Nat.cast_mul, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      rw [h1, heqz.self_of_nhds, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, ← mul_add, mul_comm (N z), map_pow, Complex.normSq_eq_norm_sq,
        ← pow_mul]
    · have hz0 : z ≠ 0 := fun h => hw0 (by rw [hw', h, smul_zero])
      have hd' : HasDerivAt γ ((n * z ^ (n - 1)) • g z + z ^ n • deriv g z) z := by
        refine HasDerivAt.congr_of_eventuallyEq (f := fun y => y ^ n • g y) ?_ heqz
        exact ((hasDerivAt_pow n z).smul hga.differentiableAt.hasDerivAt).congr_deriv
          (add_comm _ _)
      have hzn : z * z ^ (n - 1) = z ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hd'.deriv, heqz.self_of_nhds]
      refine lt_of_lt_of_eq (mul_pos (Complex.normSq_pos.2 (pow_ne_zero n hz0)) hDz) ?_
      rw [hD, ← Complex.re_ofReal_mul, Complex.normSq_eq_conj_mul_self]
      congr 1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
      linear_combination (-(n : ℂ) * conj (z ^ n) *
        (conj (g z).1 * (g z).1 + conj (g z).2 * (g z).2)) * hzn
  · obtain ⟨hts, htR⟩ := hrball t ht
    exact ⟨Φ t, htR, by rw [← hPc, P.left_inv hts]⟩

/-- **Small spheres meet an analytic curve through the origin in circles.**  For each small
`ε > 0` the parameters `t` near zero with `|γ t| = ε` form a circle `θ ↦ τ ε θ`, smooth in both
variables, along which the curve runs positively: the imaginary part of the Hermitian product of
position and velocity is positive. -/
theorem exists_branchCircles {γ : ℂ → ℂ × ℂ} (hγ : AnalyticAt ℂ γ 0) (h0 : γ 0 = 0)
    (hne : ¬∀ᶠ z in 𝓝 0, γ z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ (τ : ℝ → ℝ → ℂ) (ε₀ r : ℝ), 0 < ε₀ ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => τ q.1 q.2) (Ioo 0 ε₀ ×ˢ univ) ∧
      ∀ ε ∈ Ioo 0 ε₀, Periodic (τ ε) (2 * Real.pi) ∧
        (∀ θ, τ ε θ ∈ U ∧ τ ε θ ≠ 0 ∧ AnalyticAt ℂ γ (τ ε θ) ∧
          Complex.normSq (γ (τ ε θ)).1 + Complex.normSq (γ (τ ε θ)).2 = ε ^ 2 ∧
          0 < (conj (γ (τ ε θ)).1 * (deriv (τ ε) θ * (deriv γ (τ ε θ)).1) +
            conj (γ (τ ε θ)).2 * (deriv (τ ε) θ * (deriv γ (τ ε θ)).2)).im) ∧
        (∀ s t, τ ε s = τ ε t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        ∀ t ∈ ball (0 : ℂ) r, Complex.normSq (γ t).1 + Complex.normSq (γ t).2 = ε ^ 2 →
          ∃ θ, τ ε θ = t := by
  obtain ⟨m, Ψ, R, r, hm, hR, hr, hΨ, hinj, hw, hcover⟩ := exists_radialInverse hγ h0 hne hU
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set ρ : ℝ → ℝ := fun ε => ε ^ (m : ℝ)⁻¹ with hρ
  set c : ℝ → ℝ → ℂ := fun ε θ => (ρ ε : ℂ) * Complex.exp (θ * Complex.I) with hc
  have hρpos : ∀ {ε}, 0 < ε → 0 < ρ ε := fun h => Real.rpow_pos_of_pos h _
  have hρpow : ∀ {ε}, 0 < ε → ρ ε ^ (2 * m) = ε ^ 2 := fun {ε} h => by
    rw [hρ, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul h.le, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (2 : ℝ), inv_mul_cancel_left₀ hm'.ne', Real.rpow_two]
  have hnorm : ∀ {ε}, 0 < ε → ∀ θ, ‖c ε θ‖ = ρ ε := fun h θ => by
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρpos h).le]
  have hε₀ : 0 < R ^ (m : ℝ) := Real.rpow_pos_of_pos hR _
  have hmem : ∀ {ε}, ε ∈ Ioo 0 (R ^ (m : ℝ)) → ∀ θ, c ε θ ∈ ball (0 : ℂ) R := fun {ε} h θ => by
    rw [mem_ball_zero_iff, hnorm h.1]
    exact (Real.rpow_inv_lt_iff_of_pos h.1.le hR.le hm').2 h.2
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Ψ (c q.1 q.2)) (Ioo 0 (R ^ (m : ℝ)) ×ˢ univ) := by
    refine hΨ.comp (fun q hq => ContDiffAt.contDiffWithinAt ?_) fun q hq => hmem hq.1 q.2
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (contDiffAt_fst.rpow_const_of_ne hq.1.1.ne')).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q contDiffAt_snd).mul contDiffAt_const).cexp
  refine ⟨fun ε θ => Ψ (c ε θ), R ^ (m : ℝ), r, hε₀, hr, hsm, fun ε hε => ⟨fun θ => ?_,
    fun θ => ?_, fun s t h => ?_, fun t ht hsq => ?_⟩⟩
  · simp only [hc, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  · set τ : ℝ → ℂ := fun θ => Ψ (c ε θ) with hτdef
    obtain ⟨hτU, hγa, ⟨a, ha, haeq⟩, hsq, hre⟩ := hw _ (hmem hε θ)
    have hc0 : c ε θ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hρpos hε.1).ne')
      (Complex.exp_ne_zero _)
    have hτ0 : τ θ ≠ 0 := by rw [hτdef]; simp only; rw [haeq]; exact smul_ne_zero ha.ne' hc0
    have hsqall : ∀ u, Complex.normSq (γ (τ u)).1 + Complex.normSq (γ (τ u)).2 = ε ^ 2 :=
      fun u => by rw [(hw _ (hmem hε u)).2.2.2.1, hnorm hε.1, hρpow hε.1]
    refine ⟨hτU, hτ0, hγa, hsqall θ, ?_⟩
    have hτd : HasDerivAt τ (deriv τ θ) θ := by
      have h := hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (s := univ) fun u _ => ⟨hε, mem_univ u⟩
      exact ((contDiffOn_univ.1 h).differentiable (by simp) θ).hasDerivAt
    set T := deriv τ θ
    set A := conj (γ (τ θ)).1 * (τ θ * (deriv γ (τ θ)).1) +
      conj (γ (τ θ)).2 * (τ θ * (deriv γ (τ θ)).2)
    set w := T / τ θ
    -- the argument of `τ` is the parameter
    have hwim : w.im = 1 := by
      set q : ℝ → ℂ := fun u => Complex.exp (-(u * Complex.I)) * τ u with hq
      have hreal : ∀ u, (q u).im = 0 := fun u => by
        obtain ⟨b, -, hb⟩ := (hw _ (hmem hε u)).2.2.1
        rw [hq]
        simp only [hτdef]
        rw [hb, hc, Complex.real_smul]
        rw [mul_left_comm, mul_left_comm (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero, mul_one]
        simp
      have hqd : HasDerivAt q (Complex.exp (-(θ * Complex.I)) * (T - Complex.I * τ θ)) θ := by
        have h1 : HasDerivAt (fun u : ℝ => Complex.exp (-(u * Complex.I)))
            (Complex.exp (-(θ * Complex.I)) * -(1 * Complex.I)) θ :=
          (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).neg).cexp
        exact (h1.mul hτd).congr_deriv (by ring)
      have him : (Complex.exp (-(θ * Complex.I)) * (T - Complex.I * τ θ)).im = 0 := by
        have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hqd
        have h2 : Complex.imCLM ∘ q = fun _ => (0 : ℝ) := funext fun u => hreal u
        rw [h2] at h1
        exact h1.unique (hasDerivAt_const θ 0)
      have hq0 : q θ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hτ0
      have hw_eq : w = Complex.exp (-(θ * Complex.I)) * (T - Complex.I * τ θ) / q θ +
          Complex.I := by
        rw [hq]
        field_simp
        ring_nf
        exact div_mul_cancel₀ _ hτ0
      rw [hw_eq, Complex.add_im, Complex.I_im, Complex.div_im, him, hreal θ]
      simp
    have hAw : conj (γ (τ θ)).1 * (T * (deriv γ (τ θ)).1) +
        conj (γ (τ θ)).2 * (T * (deriv γ (τ θ)).2) = A * w := by
      simp only [A, w]
      field_simp
    -- the distance from the origin is constant
    have hort : (A * w).re = 0 := by
      have hγd : HasDerivAt (fun u => γ (τ u)) (T • deriv γ (τ θ)) θ :=
        hγa.differentiableAt.hasDerivAt.scomp θ hτd
      have h1 : HasDerivAt (fun u => (γ (τ u)).1) (T * (deriv γ (τ θ)).1) θ := hγd.fst
      have h2 : HasDerivAt (fun u => (γ (τ u)).2) (T * (deriv γ (τ θ)).2) θ := hγd.snd
      have hs := (h1.star.mul h1).add (h2.star.mul h2)
      have hconst : ((fun u => star (γ (τ u)).1) * (fun u => (γ (τ u)).1) +
          (fun u => star (γ (τ u)).2) * fun u => (γ (τ u)).2) = fun _ => ((ε ^ 2 : ℝ) : ℂ) := by
        funext u
        simp [← Complex.normSq_eq_conj_mul_self, ← hsqall u]
      rw [hconst] at hs
      have hzero := congrArg Complex.re (hs.unique (hasDerivAt_const θ _))
      rw [← hAw]
      simp only [RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.zero_re] at hzero ⊢
      linarith
    rw [hAw, Complex.mul_im, hwim]
    rw [Complex.mul_re, hwim] at hort
    have hA : 0 < A.re := hre hc0
    rw [show A.im = A.re * w.re by linarith]
    nlinarith [mul_nonneg hA.le (sq_nonneg w.re)]
  · have h1 := hinj (hmem hε s) (hmem hε t) h
    simp only [hc] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρpos hε.1).ne') h1)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · obtain ⟨u, hu, rfl⟩ := hcover t ht
    refine ⟨Complex.arg u, ?_⟩
    have hu' : ‖u‖ = ρ ε := by
      refine (pow_left_inj₀ (norm_nonneg _) (hρpos hε.1).le
        (Nat.mul_ne_zero two_ne_zero hm.ne')).1 ?_
      rw [hρpow hε.1, ← (hw u hu).2.2.2.1, hsq]
    simp only [hc, ← hu', Complex.norm_mul_exp_arg_mul_I]

end PlaneCurve
