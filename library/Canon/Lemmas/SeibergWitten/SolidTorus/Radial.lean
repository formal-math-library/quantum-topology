/-
The profile of a monopole on the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Monopole
import Canon.Lemmas.SeibergWitten.SolidTorus.Rotation

/-!
# The profile of a monopole on the twisted solid torus

`|α|²` is a function `f` of `σ`; it is positive off the core and `w = σ f' / f` has derivative
`(q / 4) (f / 4 - r)`.

## Main definitions

* `SeibergWitten.SolidTorus.profile`, `SeibergWitten.SolidTorus.profileFlux`: `f` and `w`.

## Main results

* `SeibergWitten.SolidTorus.IsTorusMonopole.alphaSq_eq_profile`: radial symmetry.
* `SeibergWitten.SolidTorus.IsTorusMonopole.profile_pos`: positivity.
* `SeibergWitten.SolidTorus.IsTorusMonopole.hasDerivAt_profile`: the equation.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {hqs : ContDiff ℝ ∞ q} {hq : ∀ σ, 0 ≤ σ → 0 < q σ}
  {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
  {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} {a : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- The point of the radius at square distance `σ`. -/
def radialPoint (σ : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt σ, 0]

theorem continuous_radialPoint : Continuous radialPoint :=
  continuous_pi fun i => by fin_cases i <;> simp [radialPoint] <;> fun_prop

theorem hasDerivAt_radialPoint {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt radialPoint ((1 / (2 * Real.sqrt σ)) • Pi.single 1 1) σ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [radialPoint] using hasDerivAt_const σ (0 : ℝ)
  · simpa [radialPoint] using Real.hasDerivAt_sqrt hσ.ne'
  · simpa [radialPoint] using hasDerivAt_const σ (0 : ℝ)

theorem coreDistSq_radialPoint {σ : ℝ} (hσ : 0 ≤ σ) : coreDistSq (radialPoint σ) = σ := by
  simp [coreDistSq, radialPoint, Real.sq_sqrt hσ]

/-- The square of the norm of `α` on the radius. -/
def profile (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (σ : ℝ) : ℝ := Cylinder.alphaSq (ψ (radialPoint σ))

/-- The flux `σ f' / f`. -/
def profileFlux (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (σ : ℝ) : ℝ := σ * deriv (profile ψ) σ / profile ψ σ

theorem profile_nonneg (σ : ℝ) : 0 ≤ profile ψ σ := by
  unfold profile Cylinder.alphaSq
  positivity

/-- The square of the norm of `α` is twice differentiable. -/
theorem contDiff_alphaSq (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 2 fun y => Cylinder.alphaSq (ψ y) :=
  (((coordCLM 0).contDiff.comp hψ).pow 2).add (((coordCLM 1).contDiff.comp hψ).pow 2)

variable (h : IsTorusMonopole hqs hq s ℓ r η ψ a)
  (hK : ∀ σ, 0 ≤ σ → 0 < r / 2 + gaussCurvature q σ)

include h

theorem IsTorusMonopole.continuous_profile : Continuous (profile ψ) :=
  (contDiff_alphaSq h.contDiff_spinor).continuous.comp continuous_radialPoint

/-- The profile tends to `4 r`. -/
theorem IsTorusMonopole.tendsto_profile : Tendsto (profile ψ) atTop (𝓝 (4 * r)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.alpha_end (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun σ hσ => ?_⟩
  have h0 : 0 ≤ σ := (le_max_right T 0).trans hσ
  have := hT (radialPoint σ) (by rw [coreDistSq_radialPoint h0]; exact (le_max_left T 0).trans hσ)
  rw [Real.dist_eq, profile]
  linarith

include hK

/-- `|α|²` is constant along the first field. -/
theorem IsTorusMonopole.frameD_alphaSq_zero (y : Fin 3 → ℝ) :
    frameD q s 0 (fun z => Cylinder.alphaSq (ψ z)) y = 0 := by
  have h2 := h.alpha_equations hK y
  obtain ⟨e0, e1, -, -⟩ := h2
  simp at e0 e1
  show frameD q s 0 (fun z => coordCLM 0 (ψ z) ^ 2 + coordCLM 1 (ψ z) ^ 2) y = 0
  rw [(frameD_sq_add_sq hqs hq h.contDiff_spinor (coordCLM 0) (coordCLM 1) y 0).1]
  simp
  linear_combination (ψ y).re * e0 + (ψ y).imI * e1

variable (hs : Irrational (s * ℓ / (2 * Real.pi)))

include hs

/-- **Radial symmetry.** -/
theorem IsTorusMonopole.alphaSq_eq_profile (y : Fin 3 → ℝ) :
    Cylinder.alphaSq (ψ y) = profile ψ (coreDistSq y) :=
  eq_radial_of_frameD_zero hs ((contDiff_alphaSq h.contDiff_spinor).differentiable (by norm_num))
    (fun z => by rw [h.periodic_spinor]) (h.frameD_alphaSq_zero hK) y

/-- The two derivatives of the profile, with the equation between them. -/
theorem IsTorusMonopole.hasDerivAt_profile {σ : ℝ} (hσ : 0 < σ) :
    ∃ D E : ℝ, HasDerivAt (profile ψ) D σ ∧ HasDerivAt (fun t => t * deriv (profile ψ) t) E σ ∧
      E * profile ψ σ - σ * D ^ 2 = q σ / 4 * (profile ψ σ / 4 - r) * profile ψ σ ^ 2 := by
  set F := fun y => Cylinder.alphaSq (ψ y) with hFdef
  have hF : ContDiff ℝ 2 F := contDiff_alphaSq h.contDiff_spinor
  set D1 : ℝ → ℝ := fun τ => fderiv ℝ F (radialPoint τ) (Pi.single 1 1) with hD1
  have hf : ∀ τ, 0 < τ → HasDerivAt (profile ψ) (D1 τ / (2 * Real.sqrt τ)) τ := fun τ hτ => by
    refine ((hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_radialPoint hτ)).congr_deriv ?_
    rw [map_smul, smul_eq_mul]
    simp [D1]
    ring
  set t := Real.sqrt σ
  have ht : 0 < t := Real.sqrt_pos.2 hσ
  set y := radialPoint σ
  set D11 := fderiv ℝ (fderiv ℝ F) y (Pi.single 1 1) (Pi.single 1 1)
  have hD1' : HasDerivAt D1 (D11 / (2 * t)) σ := by
    have h1 := ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      y).hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_radialPoint hσ)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single 1 1 : Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt σ h1
    refine h2.congr_deriv ?_
    rw [map_smul, map_smul, smul_eq_mul]
    simp [D11, t]
    ring
  refine ⟨D1 σ / (2 * t), 1 / (4 * t) * D1 σ + D11 / 4, hf σ hσ, ?_, ?_⟩
  · have h2 : HasDerivAt (fun τ => Real.sqrt τ / 2 * D1 τ)
        (1 / (4 * t) * D1 σ + D11 / 4) σ :=
      (((Real.hasDerivAt_sqrt hσ.ne').div_const 2).mul hD1').congr_deriv (by field_simp; ring)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hσ] with τ hτ
    rw [(hf τ hτ).deriv]
    have := Real.mul_self_sqrt (le_of_lt hτ)
    have := (Real.sqrt_pos.2 hτ).ne'
    field_simp
    linear_combination -(D1 τ) * Real.sq_sqrt (le_of_lt hτ)
  -- the equation at the point of the radius
  have hy : y = ![0, t, 0] := rfl
  have hcd : coreDistSq y = σ := coreDistSq_radialPoint hσ.le
  have h22 := fderiv_fderiv_two_of_radial (q := q) (fun e => hs.ne_zero (by simp [e])) hF
    (h.alphaSq_eq_profile hK hs) (h.frameD_alphaSq_zero hK) t
  rw [← hy] at h22
  have hx2 : fderiv ℝ F y (Pi.single 2 1) = 0 := by
    have hh := h.frameD_alphaSq_zero hK y
    have hxx : fderiv ℝ F y (Pi.single 0 1) = 0 := by
      have hline : HasDerivAt (fun τ : ℝ => F (y + τ • Pi.single 0 1))
          (fderiv ℝ F y (Pi.single 0 1)) 0 := by
        have h1 : HasDerivAt (fun τ : ℝ => y + τ • (Pi.single 0 1 : Fin 3 → ℝ))
            (Pi.single 0 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 3 → ℝ)).const_add y
        have := (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 h1
        simpa [Function.comp_def] using this
      refine hline.unique ((hasDerivAt_const (0 : ℝ) (F y)).congr_of_eventuallyEq
        (.of_forall fun τ => ?_))
      show F (y + τ • Pi.single 0 1) = F y
      simp only [hFdef]
      rw [h.alphaSq_eq_profile hK hs, h.alphaSq_eq_profile hK hs y]
      simp [coreDistSq]
    have he : frameField q s 0 y = Pi.single 0 1 - (s * t) • (Pi.single 2 1 : Fin 3 → ℝ) := by
      funext i
      fin_cases i <;> simp [frameField, hy]
    rw [frameD, he, map_sub, map_smul, hxx, zero_sub, neg_eq_zero, smul_eq_mul] at hh
    exact (mul_eq_zero.1 hh).resolve_left
      (mul_ne_zero (fun e => hs.ne_zero (by simp [e])) ht.ne')
  have hlap := (h.laplacians y).2
  obtain ⟨e0, e1, e2, e3⟩ := h.alpha_equations hK y
  obtain ⟨hJ, hK', -⟩ := h.beta_zero hK y
  have hsq := fun k => 
    frameD_sq_add_sq (s := s) hqs hq h.contDiff_spinor (coordCLM 0) (coordCLM 1) y k
  have hfirst : ∀ k, frameD q s k F y =
      2 * ((ψ y).re * (frameD q s k ψ y).re + (ψ y).imI * (frameD q s k ψ y).imI) := fun k =>
    (hsq k).1
  have hsecond : ∀ k, frameD q s k (frameD q s k F) y =
      2 * ((frameD q s k ψ y).re ^ 2 + (frameD q s k ψ y).imI ^ 2 +
        (ψ y).re * (frameD q s k (frameD q s k ψ) y).re +
        (ψ y).imI * (frameD q s k (frameD q s k ψ) y).imI) := fun k => (hsq k).2
  have hF00 : frameD q s 0 (frameD q s 0 F) y = 0 := by
    rw [show frameD q s 0 F = fun _ => (0 : ℝ) from funext (h.frameD_alphaSq_zero hK)]
    simp [frameD]
  have hg1 : frameField q s 1 y = scale q y • Pi.single 1 1 := by simp [frameField]
  have hg2 : frameField q s 2 y = scale q y • Pi.single 2 1 := by simp [frameField]
  have hF1 : frameD q s 1 F y = scale q y * D1 σ := by
    rw [frameD, hg1, map_smul, smul_eq_mul]
  have hF2 : frameD q s 2 F y = 0 := by
    rw [frameD, hg2, map_smul, hx2, smul_zero]
  have hF11 : frameD q s 1 (frameD q s 1 F) y =
      scale q y ^ 2 * D11 + scaleDeriv q 1 y * scale q y * D1 σ := by
    rw [fderiv_deriv_frameField hqs hq hF, fderiv_frameField hqs hq]
    simp [hg1, D11, D1, y]
    ring
  have hF22 : frameD q s 2 (frameD q s 2 F) y =
      scale q y ^ 2 * fderiv ℝ (fderiv ℝ F) y (Pi.single 2 1) (Pi.single 2 1) := by
    rw [fderiv_deriv_frameField hqs hq hF, fderiv_frameField hqs hq]
    simp [hg2, hx2]
    ring
  simp [Fin.sum_univ_three, spinScalar, Cylinder.alphaSq] at hlap e0 e1 e2 e3
  have hfv : profile ψ σ = (ψ y).re ^ 2 + (ψ y).imI ^ 2 := rfl
  set g := scale q y with hg
  set d22 := fderiv ℝ (fderiv ℝ F) y (Pi.single 2 1) (Pi.single 2 1)
  set f := profile ψ σ with hf'
  rw [hJ, hK'] at hlap
  have hq1 : g ^ 2 * q σ = 1 := by rw [← hcd]; exact scale_sq hq y
  have hsum := hsecond 0
  rw [hF00] at hsum
  have h1 := hsecond 1
  rw [hF11] at h1
  have h2 := hsecond 2
  rw [hF22] at h2
  have k1 := hfirst 1
  rw [hF1] at k1
  have k2 := hfirst 2
  rw [hF2] at k2
  set M1 := (frameD q s 1 ψ y).re + (a y 1 - scaleDeriv q 2 y) / 2 * (ψ y).imI
  set N1 := (frameD q s 1 ψ y).imI - (a y 1 - scaleDeriv q 2 y) / 2 * (ψ y).re
  set M2 := (frameD q s 2 ψ y).re + (a y 2 + scaleDeriv q 1 y) / 2 * (ψ y).imI
  set N2 := (frameD q s 2 ψ y).imI - (a y 2 + scaleDeriv q 1 y) / 2 * (ψ y).re
  have hdot : (ψ y).re * M1 + (ψ y).imI * N1 = g * D1 σ / 2 := by
    simp only [M1, N1]
    linear_combination -(1 / 2 : ℝ) * k1
  have hcross : (ψ y).re * N1 - (ψ y).imI * M1 = 0 := by
    have : (ψ y).re * M2 + (ψ y).imI * N2 = 0 := by
      simp only [M2, N2]
      linear_combination -(1 / 2 : ℝ) * k2
    linear_combination this + (ψ y).re * e3 - (ψ y).imI * e2
  have hnorm : f * (M1 ^ 2 + N1 ^ 2) = g ^ 2 * D1 σ ^ 2 / 4 := by
    rw [hfv]
    linear_combination ((ψ y).re * M1 + (ψ y).imI * N1 + g * D1 σ / 2) * hdot +
      ((ψ y).re * N1 - (ψ y).imI * M1) * hcross
  have hnorm2 : M2 ^ 2 + N2 ^ 2 = M1 ^ 2 + N1 ^ 2 := by rw [e2, e3]; ring
  rw [e0, e1, hnorm2] at hlap
  have hσt : σ = t ^ 2 := (Real.sq_sqrt hσ.le).symm
  rw [hfv] at hnorm
  have key : g ^ 2 * (D11 + d22) * f = g ^ 2 * D1 σ ^ 2 + (f / 4 - r) * f ^ 2 := by
    rw [hfv]
    linear_combination ((ψ y).re ^ 2 + (ψ y).imI ^ 2) * (hsum + h1 + h2 + 2 * hlap -
      scaleDeriv q 1 y * k1 - scaleDeriv q 2 y * k2) + 4 * hnorm
  have key2 : (D11 + d22) * f = D1 σ ^ 2 + q σ * (f / 4 - r) * f ^ 2 := by
    linear_combination q σ * key - ((D11 + d22) * f - D1 σ ^ 2) * hq1
  have h22' : t * d22 = D1 σ := h22
  rw [div_pow, hσt]
  field_simp
  rw [← hσt]
  linear_combination 16 * t * key2 - 16 * f * h22'

/-- The flux has derivative `(q / 4) (f / 4 - r)` where the profile is positive. -/
theorem IsTorusMonopole.hasDerivAt_flux_of_pos {σ : ℝ} (hσ : 0 < σ) (hf : 0 < profile ψ σ) :
    HasDerivAt (profileFlux ψ) (q σ / 4 * (profile ψ σ / 4 - r)) σ := by
  obtain ⟨D, E, hD, hE, heq⟩ := h.hasDerivAt_profile hK hs hσ
  refine ((hE.div hD hf.ne').congr_deriv ?_)
  rw [hD.deriv, div_eq_iff (pow_ne_zero 2 hf.ne')]
  linear_combination heq

/-- The logarithm of the profile has derivative `w / σ`. -/
theorem IsTorusMonopole.hasDerivAt_log_profile {σ : ℝ} (hσ : 0 < σ) (hf : 0 < profile ψ σ) :
    HasDerivAt (fun t => Real.log (profile ψ t)) (profileFlux ψ σ / σ) σ := by
  obtain ⟨D, -, hD, -, -⟩ := h.hasDerivAt_profile hK hs hσ
  refine (hD.log hf.ne').congr_deriv ?_
  rw [profileFlux, hD.deriv]
  field_simp

/-- **The profile is positive off the core.** -/
theorem IsTorusMonopole.profile_pos (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) : 0 < profile ψ σ := by
  refine (profile_nonneg σ).lt_of_ne fun hzero => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.tendsto_profile.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < 4 * r)))
  set Z := {t | σ ≤ t ∧ profile ψ t = 0}
  have hbdd : BddAbove Z := ⟨N, fun t ht => le_of_not_ge fun hle => (hN t hle).ne' ht.2⟩
  have hZc : IsClosed Z := isClosed_Ici.inter (isClosed_eq h.continuous_profile continuous_const)
  set c := sSup Z
  obtain ⟨hσc, hc0⟩ : c ∈ Z := hZc.csSup_mem ⟨σ, le_rfl, hzero.symm⟩ hbdd
  have hc : 0 < c := hσ.trans_le hσc
  have hgt : ∀ t, c < t → 0 < profile ψ t := fun t ht =>
    (profile_nonneg t).lt_of_ne fun e => ht.not_ge (le_csSup hbdd ⟨hσc.trans ht.le, e.symm⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := c) (b := c + 1)).exists_bound_of_continuousOn
    (f := fun t => q t / 4 * (profile ψ t / 4 - r))
    ((hqs.continuous.div_const 4).mul
      ((h.continuous_profile.div_const 4).sub continuous_const)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (left_mem_Icc.2 (by linarith)))
  set B := |profileFlux ψ (c + 1)| + M
  have hw : ∀ t ∈ Ioc c (c + 1), profileFlux ψ t ≤ B := fun t ht => by
    have := (convex_Icc t (c + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := profileFlux ψ) (fun x hx => (h.hasDerivAt_flux_of_pos hK hs
        (hc.trans (ht.1.trans_le hx.1)) (hgt x (ht.1.trans_le hx.1))).hasDerivWithinAt)
      (fun x hx => hM x ⟨(ht.1.trans_le hx.1).le, hx.2⟩) (right_mem_Icc.2 ht.2)
      (left_mem_Icc.2 ht.2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2] : t - (c + 1) ≤ 0)]
      at this
    have h1 := (le_abs_self (profileFlux ψ t - profileFlux ψ (c + 1))).trans this
    have h2 := mul_le_of_le_one_right hM0 (by linarith [ht.1] : -(t - (c + 1)) ≤ 1)
    linarith [le_abs_self (profileFlux ψ (c + 1))]
  have hlow : ∀ t ∈ Ioc c (c + 1), profile ψ (c + 1) * Real.exp (-(B / c)) ≤ profile ψ t :=
      fun t ht => by
    have hB : 0 ≤ B / c := div_nonneg (add_nonneg (abs_nonneg _) hM0) hc.le
    have := (convex_Icc t (c + 1)).image_sub_le_mul_sub_of_deriv_le
      (f := fun x => Real.log (profile ψ x)) (C := B / c)
      (fun x hx => (h.hasDerivAt_log_profile hK hs (hc.trans (ht.1.trans_le hx.1))
        (hgt x (ht.1.trans_le hx.1))).continuousAt.continuousWithinAt)
      (fun x hx => (h.hasDerivAt_log_profile hK hs
        (hc.trans (ht.1.trans_le (interior_subset hx).1))
        (hgt x (ht.1.trans_le (interior_subset hx).1))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        have hcx : c < x := ht.1.trans_le hx'.1
        rw [(h.hasDerivAt_log_profile hK hs (hc.trans hcx) (hgt x hcx)).deriv]
        refine (div_le_div_of_nonneg_right (hw x ⟨hcx, hx'.2⟩) (hc.trans hcx).le).trans ?_
        exact div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) hM0) hc hcx.le)
      t (left_mem_Icc.2 ht.2) (c + 1) (right_mem_Icc.2 ht.2) ht.2
    have h1 : B / c * (c + 1 - t) ≤ B / c := mul_le_of_le_one_right hB (by linarith [ht.1])
    rw [← Real.exp_log (hgt t ht.1), ← Real.exp_log (hgt (c + 1) (by linarith)), ← Real.exp_add]
    gcongr
    linarith
  have hlim : Tendsto (profile ψ) (𝓝[>] c) (𝓝 0) :=
    hc0 ▸ (h.continuous_profile.tendsto c).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_of_mem (Ioc_mem_nhdsGT (by linarith : c < c + 1)) hlow)
  linarith [mul_pos (hgt (c + 1) (by linarith)) (Real.exp_pos (-(B / c)))]

end SeibergWitten.SolidTorus

end
