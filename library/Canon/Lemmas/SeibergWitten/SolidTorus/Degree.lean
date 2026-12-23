/-
The degree of a monopole on the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Radial
import Canon.Lemmas.SeibergWitten.SolidTorus.RadialVortex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The degree of a monopole on the twisted solid torus

Around the circle of square radius `σ` the phase of `α` winds by `w` less a term of the connection
which tends to zero at the core.  So the limit of `w` there is an integer; it is not negative as
`|α|` is bounded, and `|α|² / 4 r` is the radial vortex of this degree.

## Main results

* `SeibergWitten.SolidTorus.IsTorusMonopole.exists_int_tendsto`: the limit is an integer.
* `SeibergWitten.SolidTorus.IsTorusMonopole.exists_isRadialVortex_alphaSq`: the vortex.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology MeasureTheory

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The point at radius `ρ` and angle `θ`. -/
def circlePoint (ρ θ : ℝ) : Fin 3 → ℝ := ![0, ρ * Real.cos θ, ρ * Real.sin θ]

theorem coreDistSq_circlePoint (ρ θ : ℝ) : coreDistSq (circlePoint ρ θ) = ρ ^ 2 := by
  simp [coreDistSq, circlePoint]
  linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ

theorem continuous_circlePoint : Continuous fun p : ℝ × ℝ => circlePoint p.1 p.2 :=
  continuous_pi fun i => by fin_cases i <;> simp [circlePoint] <;> fun_prop

theorem hasDerivAt_circlePoint (ρ θ : ℝ) :
    HasDerivAt (circlePoint ρ) ![0, -(ρ * Real.sin θ), ρ * Real.cos θ] θ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [circlePoint] using hasDerivAt_const θ (0 : ℝ)
  · simpa [circlePoint] using (Real.hasDerivAt_cos θ).const_mul ρ
  · simpa [circlePoint] using (Real.hasDerivAt_sin θ).const_mul ρ

/-- The angular component of `a - c`, halved. -/
def angularGauge (q : ℝ → ℝ) (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (ρ θ : ℝ) : ℝ :=
  let y := circlePoint ρ θ
  (-(ρ * Real.sin θ) * (a y 1 - scaleDeriv q 2 y) +
    ρ * Real.cos θ * (a y 2 + scaleDeriv q 1 y)) / (2 * scale q y)

variable (h : IsTorusMonopole hqs hq s ℓ r η ψ a)
  (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ)
  (hs : Irrational (s * ℓ / (2 * Real.pi)))

include h

theorem IsTorusMonopole.continuous_angularGauge :
    Continuous fun p : ℝ × ℝ => angularGauge q a p.1 p.2 := by
  have ha : ∀ k, Continuous fun y => a y k := fun k =>
    (continuous_apply k).comp h.contDiff_gauge.continuous
  have hc := continuous_circlePoint
  have hg := fun i => (contDiff_scaleDeriv hqs hq i).continuous.comp hc
  refine Continuous.div₀ ?_ (continuous_const.mul ((contDiff_scale hqs hq).continuous.comp hc))
    fun p => mul_ne_zero two_ne_zero (scale_pos hq _).ne'
  exact ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).neg.mul
      (((ha 1).comp hc).sub (hg 2))).add
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).mul
      (((ha 2).comp hc).add (hg 1)))

include hK hs

/-- The phase around a circle: with `λ = -w + angularGauge`, `α` turns at the speed `λ`. -/
theorem IsTorusMonopole.hasDerivAt_circle (hr : 0 < r) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    HasDerivAt (fun t => (ψ (circlePoint ρ t)).re)
        (-((-profileFlux ψ (ρ ^ 2) + angularGauge q a ρ θ) * (ψ (circlePoint ρ θ)).imI)) θ ∧
      HasDerivAt (fun t => (ψ (circlePoint ρ t)).imI)
        ((-profileFlux ψ (ρ ^ 2) + angularGauge q a ρ θ) * (ψ (circlePoint ρ θ)).re) θ := by
  set y := circlePoint ρ θ with hy
  have hσ : (0 : ℝ) < ρ ^ 2 := by positivity
  have hcd : coreDistSq y = ρ ^ 2 := coreDistSq_circlePoint ρ θ
  have hψd := h.contDiff_spinor.differentiable (by norm_num) y
  set F := fun z => Cylinder.alphaSq (ψ z) with hF
  obtain ⟨D, -, hD, -, -⟩ := h.hasDerivAt_profile hK hs hσ
  have hFd : HasFDerivAt F (D • ((2 * y 1) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
      (2 * y 2) • ContinuousLinearMap.proj 2)) y := by
    rw [← hcd] at hD
    exact (hD.comp_hasFDerivAt y (hasFDerivAt_coreDistSq y)).congr_of_eventuallyEq
      (.of_forall fun z => h.alphaSq_eq_profile hK hs z)
  have hFk : ∀ k, frameD q s k F y =
      2 * ((ψ y).re * (frameD q s k ψ y).re + (ψ y).imI * (frameD q s k ψ y).imI) := fun k =>
    (frameD_sq_add_sq hqs hq h.contDiff_spinor (coordCLM 0) (coordCLM 1) y k).1
  have k1 := hFk 1
  have k2 := hFk 2
  simp [frameD, hFd.fderiv, frameField] at k1 k2
  obtain ⟨-, -, e2, e3⟩ := h.alpha_equations hK y
  simp [spinScalar] at e2 e3
  set g := scale q y with hg
  have hg0 : g ≠ 0 := (scale_pos hq y).ne'
  have hv : (![0, -(ρ * Real.sin θ), ρ * Real.cos θ] : Fin 3 → ℝ) =
      (-(ρ * Real.sin θ) / g) • frameField q s 1 y + (ρ * Real.cos θ / g) • frameField q s 2 y := by
    funext i
    fin_cases i <;> simp [frameField, ← hg] <;> field_simp
  have hcomp : ∀ i : Fin 4, HasDerivAt (fun t => coordCLM i (ψ (circlePoint ρ t)))
      (-(ρ * Real.sin θ) / g * coordCLM i (frameD q s 1 ψ y) +
        ρ * Real.cos θ / g * coordCLM i (frameD q s 2 ψ y)) θ := fun i => by
    refine ((coordCLM i).hasFDerivAt.comp y hψd.hasFDerivAt |>.comp_hasDerivAt θ
      (hasDerivAt_circlePoint ρ θ)).congr_deriv ?_
    rw [hv, map_add, map_smul, map_smul]
    rfl
  have hw : profileFlux ψ (ρ ^ 2) = ρ ^ 2 * D / Cylinder.alphaSq (ψ y) := by
    rw [profileFlux, hD.deriv, ← hcd, ← h.alphaSq_eq_profile hK hs y]
  have hf : Cylinder.alphaSq (ψ y) ≠ 0 := by
    rw [h.alphaSq_eq_profile hK hs y, hcd]
    exact (h.profile_pos hK hs hr hσ).ne'
  have hag : angularGauge q a ρ θ = (-(ρ * Real.sin θ) * (a y 1 - scaleDeriv q 2 y) +
    ρ * Real.cos θ * (a y 2 + scaleDeriv q 1 y)) / (2 * g) := rfl
  have hy1 : y 1 = ρ * Real.cos θ := rfl
  have hy2 : y 2 = ρ * Real.sin θ := rfl
  rw [hy1] at k1
  rw [hy2] at k2
  have hcs := Real.cos_sq_add_sin_sq θ
  set u := (ψ y).re
  set v := (ψ y).imI
  set C := Real.cos θ
  set S := Real.sin θ
  set A₁ := a y 1 - scaleDeriv q 2 y
  set A₂ := a y 2 + scaleDeriv q 1 y
  set p₁ := (frameD q s 1 ψ y).re
  set n₁ := (frameD q s 1 ψ y).imI
  set p₂ := (frameD q s 2 ψ y).re
  set n₂ := (frameD q s 2 ψ y).imI
  have hone : u * p₁ + v * n₁ = g * D * (ρ * C) := by
    simp only [u, v, p₁, n₁, frameD, frameField]
    simp
    linear_combination -(1 / 2 : ℝ) * k1
  have htwo : u * p₂ + v * n₂ = g * D * (ρ * S) := by
    simp only [u, v, p₂, n₂, frameD, frameField]
    simp
    linear_combination -(1 / 2 : ℝ) * k2
  have hfe : Cylinder.alphaSq (ψ y) = u ^ 2 + v ^ 2 := rfl
  rw [hw, hag, hfe]
  rw [hfe] at hf
  have hp₁ : p₁ = g * D * ρ * (u * C - v * S) / (u ^ 2 + v ^ 2) - A₁ / 2 * v := by
    field_simp
    linear_combination 2 * u * hone - 2 * v * htwo - 2 * u * v * e3 + 2 * v ^ 2 * e2
  have hn₁ : n₁ = g * D * ρ * (v * C + u * S) / (u ^ 2 + v ^ 2) + A₁ / 2 * u := by
    field_simp
    linear_combination 2 * v * hone + 2 * u * htwo + 2 * u ^ 2 * e3 - 2 * u * v * e2
  have hp₂ : p₂ = n₁ - A₁ / 2 * u - A₂ / 2 * v := by linear_combination -e3
  have hn₂ : n₂ = -(p₁ + A₁ / 2 * v) + A₂ / 2 * u := by linear_combination e2
  constructor
  · refine (hcomp 0).congr_deriv ?_
    show -(ρ * S) / g * p₁ + ρ * C / g * p₂ = _
    rw [hp₂, hn₁, hp₁]
    field_simp
    linear_combination 2 * ρ * D * g * v * hcs
  · refine (hcomp 1).congr_deriv ?_
    show -(ρ * S) / g * n₁ + ρ * C / g * n₂ = _
    rw [hn₂, hn₁, hp₁]
    field_simp
    linear_combination -2 * ρ * D * g * u * hcs

/-- **The limit of the flux at the core is an integer.** -/
theorem IsTorusMonopole.exists_int_tendsto (hr : 0 < r) {l : ℝ}
    (hl : Tendsto (profileFlux ψ) (𝓝[>] 0) (𝓝 l)) : ∃ n : ℤ, l = n := by
  set J : ℝ → ℝ := fun ρ => (∫ θ in (0 : ℝ)..2 * Real.pi, angularGauge q a ρ θ) / (2 * Real.pi)
  have hJc : Continuous J :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => angularGauge q a ρ θ) h.continuous_angularGauge 0 (2 * Real.pi)).div_const _
  have hJ0 : J 0 = 0 := by simp [J, angularGauge]
  have hint : ∀ ρ, 0 < ρ → -profileFlux ψ (ρ ^ 2) + J ρ ∈ range ((↑) : ℤ → ℝ) := fun ρ hρ => by
    set w := profileFlux ψ (ρ ^ 2)
    set μ := fun θ => -w + angularGauge q a ρ θ
    have hμc : Continuous μ :=
      continuous_const.add (h.continuous_angularGauge.comp (continuous_const.prodMk continuous_id))
    set Φ := fun θ => ∫ t in (0 : ℝ)..θ, μ t
    set z : ℝ → ℂ := fun θ => ⟨(ψ (circlePoint ρ θ)).re, (ψ (circlePoint ρ θ)).imI⟩
    have hz : ∀ θ, HasDerivAt (fun θ => z θ * Complex.exp (-(Φ θ : ℂ) * Complex.I)) 0 θ :=
        fun θ => by
      obtain ⟨h1, h2⟩ := h.hasDerivAt_circle hK hs hr hρ θ
      have hzd : HasDerivAt z ((μ θ : ℂ) * Complex.I * z θ) θ := by
        have := (h1.ofReal_comp).add (h2.ofReal_comp.mul_const Complex.I)
        refine (this.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
        · exact (Complex.re_add_im (z t)).symm
        · apply Complex.ext <;> simp [μ, z, w]
      have he := ((((hμc.integral_hasStrictDerivAt 0 θ).hasDerivAt).ofReal_comp).neg.mul_const
        Complex.I).cexp
      refine (hzd.mul he).congr_deriv ?_
      ring
    have hconst := is_const_of_deriv_eq_zero (fun θ => (hz θ).differentiableAt)
      (fun θ => (hz θ).deriv) (2 * Real.pi) 0
    have hper : z (2 * Real.pi) = z 0 := by simp [z, circlePoint]
    have hz0 : z 0 ≠ 0 := fun e => by
      have hp := h.profile_pos hK hs hr (by positivity : (0 : ℝ) < ρ ^ 2)
      rw [← coreDistSq_circlePoint ρ 0, ← h.alphaSq_eq_profile hK hs] at hp
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp [z] at e1 e2
      simp [Cylinder.alphaSq, e1, e2] at hp
    simp only [hper, Φ, intervalIntegral.integral_same, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero] at hconst
    have hexp := mul_left_cancel₀ hz0 hconst
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
    have hn' := congrArg Complex.im hn
    simp at hn'
    refine ⟨-n, ?_⟩
    have hμi : (∫ t in (0 : ℝ)..2 * Real.pi, μ t) =
        2 * Real.pi * -w + ∫ t in (0 : ℝ)..2 * Real.pi, angularGauge q a ρ t := by
      simp only [μ]
      have hc : Continuous fun θ => angularGauge q a ρ θ :=
        h.continuous_angularGauge.comp (continuous_const.prodMk continuous_id)
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_const]
      simp
    have hpi := Real.pi_ne_zero
    simp only [J, Int.cast_neg]
    rw [hμi] at hn'
    field_simp
    linarith
  have hlim : Tendsto (fun ρ => -profileFlux ψ (ρ ^ 2) + J ρ) (𝓝[>] 0) (𝓝 (-l)) := by
    have hsq : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) => pow_pos hρ 2⟩
    simpa [hJ0] using ((hl.comp hsq).neg).add ((hJc.tendsto 0).mono_left nhdsWithin_le_nhds)
  obtain ⟨n, hn⟩ := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim
    (eventually_nhdsWithin_of_forall hint)
  exact ⟨-n, by push_cast; linarith⟩

/-- **`|α|² / 4 r` is the radial vortex of some degree `k ≥ 0`.** -/
theorem IsTorusMonopole.exists_isRadialVortex_alphaSq (hr : 0 < r) :
    ∃ (k : ℕ) (v w : ℝ → ℝ), IsRadialVortex (fun σ => q σ * (r / 4)) k v w ∧
      ∀ y, Cylinder.alphaSq (ψ y) = 4 * r * coreDistSq y ^ k * Real.exp (v (coreDistSq y)) := by
  set P : ℝ → ℝ := fun σ => q σ / 4 * (profile ψ σ / 4 - r)
  have hPc : Continuous P := (hqs.continuous.div_const 4).mul
    ((h.continuous_profile.div_const 4).sub continuous_const)
  set I : ℝ → ℝ := fun σ => ∫ x in (0 : ℝ)..σ, P x
  have hId : ∀ σ, HasDerivAt I (P σ) σ := fun σ => (hPc.integral_hasStrictDerivAt 0 σ).hasDerivAt
  set l := profileFlux ψ 1 - I 1
  have hpos := fun {σ : ℝ} (hσ : 0 < σ) => h.profile_pos hK hs hr hσ
  have hflux : ∀ σ, 0 < σ → profileFlux ψ σ = l + I σ := fun σ hσ => by
    have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => profileFlux ψ x - I x) 0 (Ioi 0) x :=
      fun x hx => (((h.hasDerivAt_flux_of_pos hK hs hx (hpos hx)).sub (hId x)).congr_deriv
        (sub_self _)).hasDerivWithinAt
    have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
      (fun x _ => by simp) (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.2 one_pos) (show σ ∈ Ioi 0 from hσ)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    linarith
  have hI0 : Tendsto I (𝓝[>] 0) (𝓝 0) := ((continuous_iff_continuousAt.2
    fun σ => (hId σ).continuousAt).tendsto' 0 0 (by simp [I])).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (profileFlux ψ) (𝓝[>] 0) (𝓝 l) := by
    have := (tendsto_const_nhds (x := l)).add hI0
    rw [add_zero] at this
    exact this.congr' (eventually_nhdsWithin_of_forall fun σ hσ => (hflux σ hσ).symm)
  obtain ⟨n, hn⟩ := h.exists_int_tendsto hK hs hr hl
  -- `|α|` is bounded near the core, so the degree is not negative
  have hg : Continuous (segmentMean P) := continuous_segmentMean hPc
  set U : ℝ → ℝ := fun σ => ∫ x in (1 : ℝ)..σ, segmentMean P x
  have hUd : ∀ σ, HasDerivAt U (segmentMean P σ) σ := fun σ =>
    (hg.integral_hasStrictDerivAt 1 σ).hasDerivAt
  set C := Real.log (profile ψ 1)
  have hlog : ∀ σ, 0 < σ → Real.log (profile ψ σ) = C + l * Real.log σ + U σ := fun σ hσ => by
    have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt
        (fun x => Real.log (profile ψ x) - l * Real.log x - U x) 0 (Ioi 0) x := fun x hx => by
      refine ((((h.hasDerivAt_log_profile hK hs hx (hpos hx)).sub
        ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul l)).sub (hUd x)).congr_deriv
          ?_).hasDerivWithinAt
      rw [segmentMean_eq (ne_of_gt hx), hflux x hx]
      simp only [I]
      field_simp
      ring
    have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
      (fun x _ => by simp) (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.2 one_pos) (show σ ∈ Ioi 0 from hσ)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    simp [U] at this
    linarith
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun σ => (hUd σ).continuousAt
  have hprof : ∀ σ, 0 < σ → profile ψ σ = Real.exp (C + U σ) * σ ^ n := fun σ hσ => by
    rw [← Real.exp_log (hpos hσ), hlog σ hσ, ← Real.rpow_intCast, Real.rpow_def_of_pos hσ,
      ← Real.exp_add, hn]
    ring_nf
  have hn0 : 0 ≤ n := by
    by_contra hneg
    push Not at hneg
    have hexp : Tendsto (fun σ => Real.exp (C + U σ)) (𝓝[>] 0) (𝓝 (Real.exp (C + U 0))) :=
      ((Real.continuous_exp.comp (continuous_const.add hUc)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨m, hm⟩ := Int.eq_negSucc_of_lt_zero hneg
    have hprod : Tendsto (fun σ => profile ψ σ * σ ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def] using
        ((h.continuous_profile.mul (continuous_pow (m + 1))).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
    refine (Real.exp_pos (C + U 0)).ne' (tendsto_nhds_unique hexp (hprod.congr' ?_))
    refine eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) => ?_
    show profile ψ σ * σ ^ (m + 1) = Real.exp (C + U σ)
    rw [hprof σ hσ, hm, zpow_negSucc, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hσ.ne'), mul_one]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  set v : ℝ → ℝ := fun σ => C + U σ - Real.log (4 * r)
  have h4r : 0 < 4 * r := by linarith
  have heq : ∀ σ, 0 < σ → profile ψ σ = 4 * r * σ ^ k * Real.exp (v σ) := fun σ hσ => by
    rw [hprof σ hσ, zpow_natCast]
    simp only [v, Real.exp_sub, Real.exp_log h4r]
    field_simp
  have heq' : ∀ σ, 0 ≤ σ → profile ψ σ = 4 * r * σ ^ k * Real.exp (v σ) := fun σ hσ => by
    rcases hσ.lt_or_eq with hσ | rfl
    · exact heq σ hσ
    have hc2 : Continuous fun σ => 4 * r * σ ^ k * Real.exp (v σ) :=
      (continuous_const.mul (continuous_pow k)).mul
        (Real.continuous_exp.comp ((continuous_const.add hUc).sub continuous_const))
    exact tendsto_nhds_unique
      ((h.continuous_profile.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (((hc2.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun σ hσ => (heq σ hσ).symm))
  refine ⟨k, v, fun σ => profileFlux ψ σ - l,
    ⟨((continuous_const.add hUc).sub continuous_const).continuousWithinAt, fun σ hσ => ?_,
      fun σ hσ => ?_, ?_, ?_⟩, fun y => ?_⟩
  · refine (((hUd σ).const_add C).sub_const (Real.log (4 * r))).congr_deriv ?_
    rw [segmentMean_eq hσ.ne', hflux σ hσ, add_sub_cancel_left]
  · refine ((h.hasDerivAt_flux_of_pos hK hs hσ (hpos hσ)).sub_const l).congr_deriv ?_
    rw [heq σ hσ]
    ring
  · simpa using hl.sub_const l
  · have := h.tendsto_profile.div_const (4 * r)
    rw [div_self h4r.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    rw [heq σ hσ]
    field_simp
  · rw [h.alphaSq_eq_profile hK hs, heq' _ (coreDistSq_nonneg y)]

end SeibergWitten.SolidTorus

end
