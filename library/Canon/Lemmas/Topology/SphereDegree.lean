/-
A linear isometry whose restriction to the unit sphere is homotopic to the identity has
determinant one; reflections of spheres are not homotopic to the identity.
-/
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Linear isometries homotopic to the identity on the sphere

Let `E` be a finite-dimensional real inner product space (for `E = EuclideanSpace ℝ (Fin (n + 1))`
its unit sphere is `S^n`). The main result is that a linear isometry `R` of `E` whose restriction
to the unit sphere is homotopic to the inclusion of the sphere, through maps into `E` without
zeros, has determinant `1`. In particular a reflection of `S^n` in a hyperplane is not homotopic
to the identity, in every dimension.

## Main statements

* `SphereDegree.integral_det_fderiv_eq_volume`: a `C¹` map `f : E → E` that sends the closed unit
  ball into itself and fixes the unit sphere pointwise satisfies
  `∫ x in ball 0 1, det (fderiv ℝ f x) = volume (ball 0 1)`.
* `SphereDegree.integral_det_fderiv_eq_det_mul`: if `f` agrees on the sphere with a linear
  isometry `R` instead, the integral is `det R * volume (ball 0 1)`.
* `SphereDegree.det_eq_one_of_homotopy`, `SphereDegree.det_eq_one_of_homotopic`: the main result,
  for a homotopy given as a map on `unitInterval × sphere 0 1` and as a homotopy of continuous
  self-maps of the sphere.
* `SphereDegree.not_homotopic_id_of_eq_reflection`: the reflection in the hyperplane orthogonal to
  a nonzero vector is not homotopic to the identity of the sphere.
* `SphereDegree.coordReflection`, `SphereDegree.not_homotopic_id_of_eq_coordReflection`: the same
  for the reflection of `EuclideanSpace ℝ (Fin n)` that changes the sign of one coordinate.

## Method

The first statement is `Brouwer.integral_det_one_add_fderiv_eq`, the analytic argument of Milnor
and Rogers for the no-retraction theorem run for self-maps of the ball: for small `t ≥ 0` the maps
`x ↦ x + t (f x - x)` are bijections of the open ball with positive Jacobian determinant, the
integral of that determinant is a polynomial in `t`, and Lagrange interpolation carries its value
to `t = 1`. For the main result a homotopy from the identity to `R` is spread over the spherical
shells `1/2 ≤ ‖x‖ ≤ 2/3`, smoothed and normalised. This gives a `C¹` self-map of the ball which is
`R` on the unit sphere, has values of norm one outside the ball of radius `1/3`, and agrees near
the origin with the map `x ↦ (1 - φ x) • x / ‖x‖` for a bump function `φ`. Both maps have the same
Jacobian determinant everywhere (it vanishes where the values have norm one), the second one
fixes the unit sphere, and comparing the two integrals gives `det R = 1`.
-/

open Set Metric MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace SphereDegree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dividing a vector by its norm gives a vector of norm at most one. -/
theorem norm_inv_smul_le (v : E) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Dividing a nonzero vector by its norm gives a unit vector. -/
theorem norm_inv_smul_eq_one {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

variable [FiniteDimensional ℝ E]

/-- A `C¹` map of a finite-dimensional real inner product space to itself that sends the closed
unit ball into itself and fixes the unit sphere pointwise has a Jacobian determinant whose
integral over the unit ball is the volume of the ball. -/
theorem integral_det_fderiv_eq_volume [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → f x = x) :
    ∫ x in ball (0 : E) 1, (fderiv ℝ f x).det ∂μ = (μ (ball (0 : E) 1)).toReal := by
  have h := Brouwer.integral_det_one_add_fderiv_eq μ (g := fun x => f x - x) (hf.sub contDiff_id)
    (fun x hx => by simpa using hball x hx) (fun x hx => by simp [hsph x hx])
  rw [← h]
  congr 1
  funext x
  have h1 : fderiv ℝ (fun x => f x - x) x = fderiv ℝ f x - 1 :=
    ((hf.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
  rw [h1, add_sub_cancel]

/-- A `C¹` map of a finite-dimensional real inner product space to itself that sends the closed
unit ball into itself and agrees on the unit sphere with a linear isometry `R` has a Jacobian
determinant whose integral over the unit ball is `det R` times the volume of the ball. -/
theorem integral_det_fderiv_eq_det_mul [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (R : E ≃ₗᵢ[ℝ] E) {f : E → E} (hf : ContDiff ℝ 1 f)
    (hball : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hsph : ∀ x, ‖x‖ = 1 → f x = R x) :
    ∫ x in ball (0 : E) 1, (fderiv ℝ f x).det ∂μ =
      LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) * (μ (ball (0 : E) 1)).toReal := by
  have hc : ContDiff ℝ 1 fun x => R.symm (f x) := R.symm.contDiff.comp hf
  have h := integral_det_fderiv_eq_volume μ hc
    (fun x hx => by rw [R.symm.norm_map]; exact hball x hx)
    (fun x hx => by rw [hsph x hx, R.symm_apply_apply])
  have hd : ∀ x, (fderiv ℝ (fun x => R.symm (f x)) x).det =
      LinearMap.det (R.symm.toLinearEquiv : E →ₗ[ℝ] E) * (fderiv ℝ f x).det := by
    intro x
    have h1 : HasFDerivAt (fun x => R.symm (f x))
        ((R.symm.toContinuousLinearEquiv : E →L[ℝ] E).comp (fderiv ℝ f x)) x :=
      (R.symm.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt.comp x
        (hf.differentiable one_ne_zero x).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rfl
  have hmul : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) *
      LinearMap.det (R.symm.toLinearEquiv : E →ₗ[ℝ] E) = 1 :=
    LinearEquiv.det_mul_det_symm R.toLinearEquiv
  simp_rw [hd, integral_const_mul] at h
  rw [← h, ← mul_assoc, hmul, one_mul]

/-- Let `R` be a linear isometry of a finite-dimensional real inner product space. If the
restriction of `R` to the unit sphere can be joined to the inclusion of the sphere by a homotopy
`H` through maps that never vanish, then `det R = 1`. Here the homotopy is a function on
`ℝ × E`, continuous on the product of the unit interval with the unit sphere. -/
theorem det_eq_one_of_homotopy_continuousOn (R : E ≃ₗᵢ[ℝ] E) (H : ℝ × E → E)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1))
    (hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1, H p ≠ 0)
    (h0 : ∀ u ∈ sphere (0 : E) 1, H (0, u) = u)
    (h1 : ∀ u ∈ sphere (0 : E) 1, H (1, u) = R u) :
    LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  borelize E
  -- a bump function equal to one near the origin and vanishing outside the ball of radius 1/3
  let φ : ContDiffBump (0 : E) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  have hφ1 : ∀ x : E, ‖x‖ ≤ 1 / 6 → φ x = 1 := fun x hx =>
    φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
  have hφ0 : ∀ x : E, 1 / 3 ≤ ‖x‖ → φ x = 0 := fun x hx =>
    φ.zero_of_le_dist (by rwa [dist_zero_right])
  have hφc : ContDiff ℝ 1 (fun x => φ x) := φ.contDiff
  have hφle : ∀ x : E, ‖1 - φ x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [φ.nonneg (x := x), φ.le_one (x := x)]
  have hne0 : ∀ x : E, ∀ c : ℝ, 0 < c → c ≤ ‖x‖ → x ≠ 0 := by
    rintro x c hc hx rfl
    rw [norm_zero] at hx
    linarith
  have hu : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := fun x hx =>
    mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)
  have hlt : ∀ (c : ℝ) (x : E), ‖x‖ < c → ∀ᶠ y in 𝓝 x, ‖y‖ < c := fun c x hx =>
    (isOpen_lt continuous_norm continuous_const).eventually_mem hx
  have hgt : ∀ (c : ℝ) (x : E), c < ‖x‖ → ∀ᶠ y in 𝓝 x, c < ‖y‖ := fun c x hx =>
    (isOpen_lt continuous_const continuous_norm).eventually_mem hx
  -- the homotopy parameter as a function of the radius
  set s : ℝ → ℝ := fun ρ => max 0 (min 1 (6 * ρ - 3)) with hs
  have hsc : Continuous s := by fun_prop
  have hs01 : ∀ ρ, s ρ ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hs0 : ∀ ρ, ρ ≤ 1 / 2 → s ρ = 0 := by
    intro ρ hρ
    simp only [hs]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hs1 : ∀ ρ, 2 / 3 ≤ ρ → s ρ = 1 := by
    intro ρ hρ
    simp only [hs]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- the homotopy spread over the shells around the origin, normalised
  set K : E → E := fun x => ‖H (s ‖x‖, ‖x‖⁻¹ • x)‖⁻¹ • H (s ‖x‖, ‖x‖⁻¹ • x) with hK
  have hq : ∀ x : E, x ≠ 0 → (s ‖x‖, ‖x‖⁻¹ • x) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1 :=
    fun x hx => ⟨hs01 _, hu x hx⟩
  have hHq : ContinuousOn (fun x : E => H (s ‖x‖, ‖x‖⁻¹ • x)) {x : E | x ≠ 0} := by
    refine hH.comp ?_ (fun x hx => hq x hx)
    refine ContinuousOn.prodMk (hsc.comp continuous_norm).continuousOn ?_
    exact (continuousOn_id.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr hx)).smul continuousOn_id
  have hKc : ContinuousOn K {x : E | x ≠ 0} :=
    (hHq.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hne _ (hq x hx))).smul hHq
  have hKnorm : ∀ x : E, x ≠ 0 → ‖K x‖ = 1 := fun x hx =>
    norm_inv_smul_eq_one (hne _ (hq x hx))
  have hKin : ∀ x : E, x ≠ 0 → ‖x‖ ≤ 1 / 2 → K x = ‖x‖⁻¹ • x := by
    intro x hx hρ
    simp only [hK]
    rw [hs0 _ hρ, h0 _ (hu x hx), norm_inv_smul_eq_one hx, inv_one, one_smul]
  have hKout : ∀ x : E, 2 / 3 ≤ ‖x‖ → K x = ‖x‖⁻¹ • R x := by
    intro x hρ
    have hx : x ≠ 0 := hne0 x _ (by norm_num) hρ
    have h2 : ‖R (‖x‖⁻¹ • x)‖ = 1 := by
      rw [R.norm_map]
      exact norm_inv_smul_eq_one hx
    simp only [hK]
    rw [hs1 _ hρ, h1 _ (hu x hx), h2, inv_one, one_smul, map_smul]
  -- the comparison map and the continuous model of the map to be built
  set Ψ : E → E := fun x => (1 - φ x) • (‖x‖⁻¹ • x) with hΨ
  set F₀ : E → E := fun x => (1 - φ x) • K x with hF₀
  have hΨc : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h2 : Ψ =ᶠ[𝓝 (0 : E)] fun _ => (0 : E) := by
        filter_upwards [hlt (1 / 6) 0 (by rw [norm_zero]; norm_num)] with y hy
        simp only [hΨ]
        rw [hφ1 y hy.le, sub_self, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
    · exact (contDiffAt_const.sub hφc.contDiffAt).smul
        (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
  have hΨunit : ∀ x : E, 1 / 3 ≤ ‖x‖ → Ψ x = ‖x‖⁻¹ • x := by
    intro x hρ
    simp only [hΨ]
    rw [hφ0 x hρ, sub_zero, one_smul]
  have hΨnorm : ∀ x : E, 1 / 3 ≤ ‖x‖ → ‖Ψ x‖ = 1 := by
    intro x hρ
    rw [hΨunit x hρ]
    exact norm_inv_smul_eq_one (hne0 x _ (by norm_num) hρ)
  have hΨball : ∀ x : E, ‖x‖ ≤ 1 → ‖Ψ x‖ ≤ 1 := by
    intro x _
    simp only [hΨ]
    rw [norm_smul]
    calc ‖1 - φ x‖ * ‖‖x‖⁻¹ • x‖ ≤ 1 * 1 :=
          mul_le_mul (hφle x) (norm_inv_smul_le x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hΨsph : ∀ x : E, ‖x‖ = 1 → Ψ x = x := by
    intro x hρ
    rw [hΨunit x (by rw [hρ]; norm_num), hρ, inv_one, one_smul]
  have hF₀c : Continuous F₀ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h2 : (fun _ => (0 : E)) =ᶠ[𝓝 (0 : E)] F₀ := by
        filter_upwards [hlt (1 / 6) 0 (by rw [norm_zero]; norm_num)] with y hy
        simp only [hF₀]
        rw [hφ1 y hy.le, sub_self, zero_smul]
      exact continuousAt_const.congr h2
    · exact (continuousAt_const.sub hφc.continuous.continuousAt).smul
        (hKc.continuousAt (isOpen_ne.mem_nhds hx))
  have hF₀in : ∀ x : E, ‖x‖ ≤ 1 / 2 → F₀ x = Ψ x := by
    intro x hρ
    by_cases hx : x = 0
    · subst hx
      simp only [hF₀, hΨ]
      rw [hφ1 0 (by rw [norm_zero]; norm_num), sub_self, zero_smul, zero_smul]
    · simp only [hF₀, hΨ]
      rw [hKin x hx hρ]
  have hF₀out : ∀ x : E, 2 / 3 ≤ ‖x‖ → F₀ x = ‖x‖⁻¹ • R x := by
    intro x hρ
    simp only [hF₀]
    rw [hφ0 x (by linarith), sub_zero, one_smul, hKout x hρ]
  have hF₀norm : ∀ x : E, 1 / 3 ≤ ‖x‖ → ‖F₀ x‖ = 1 := by
    intro x hρ
    simp only [hF₀]
    rw [hφ0 x hρ, sub_zero, one_smul, hKnorm x (hne0 x _ (by norm_num) hρ)]
  have hsmooth : ContDiffOn ℝ (1 : ℕ∞) F₀ ({x : E | ‖x‖ < 1 / 2} ∪ {x : E | 2 / 3 < ‖x‖}) := by
    rintro x (hx | hx)
    · have h2 : F₀ =ᶠ[𝓝 x] Ψ := by
        filter_upwards [hlt _ x hx] with y hy
        exact hF₀in y (le_of_lt hy)
      have h3 : ContDiffAt ℝ (1 : ℕ∞) Ψ x := by exact_mod_cast hΨc.contDiffAt
      exact (h3.congr_of_eventuallyEq h2).contDiffWithinAt
    · have hx0 : x ≠ 0 := hne0 x _ (by norm_num) (le_of_lt hx)
      have h2 : F₀ =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ • R y := by
        filter_upwards [hgt _ x hx] with y hy
        exact hF₀out y (le_of_lt hy)
      have h3 : ContDiffAt ℝ (1 : ℕ∞) (fun y : E => ‖y‖⁻¹ • R y) x :=
        ((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)).smul R.contDiff.contDiffAt
      exact (h3.congr_of_eventuallyEq h2).contDiffWithinAt
  -- smooth approximation, unchanged near the origin and near the unit sphere
  obtain ⟨h, hhc, hhd, hheq, -⟩ := hF₀c.exists_contDiff_approx_and_eqOn (1 : ℕ∞)
    (ε := fun _ => (1 / 2 : ℝ)) continuous_const (fun _ => by norm_num)
    (S := {x : E | ‖x‖ ≤ 5 / 12} ∪ {x : E | 3 / 4 ≤ ‖x‖})
    (U := {x : E | ‖x‖ < 1 / 2} ∪ {x : E | 2 / 3 < ‖x‖})
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm))
    (((isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt continuous_const continuous_norm)).mem_nhdsSet.mpr (by
        rintro x (hx | hx)
        · left
          simp only [mem_ofPred_eq] at hx ⊢
          linarith
        · right
          simp only [mem_ofPred_eq] at hx ⊢
          linarith)) hsmooth
  have hhc1 : ContDiff ℝ 1 h := by exact_mod_cast hhc
  have hh0 : ∀ x : E, 1 / 3 ≤ ‖x‖ → h x ≠ 0 := by
    intro x hρ hx0
    have h2 := hhd x
    rw [hx0, dist_zero_left, hF₀norm x hρ] at h2
    norm_num at h2
  have hmid : ∀ x : E, 1 / 3 ≤ ‖x‖ → ‖x‖ ≤ 5 / 12 → ‖h x‖⁻¹ • h x = Ψ x := by
    intro x hx1 hx2
    have e1 : h x = Ψ x := by
      rw [hheq (Or.inl hx2)]
      exact hF₀in x (by linarith)
    rw [e1, hΨnorm x hx1, inv_one, one_smul]
  -- the smooth map: the comparison map near the origin, the normalised approximation beyond
  set F : E → E := fun x => if ‖x‖ < 3 / 8 then Ψ x else ‖h x‖⁻¹ • h x with hF
  have hFin : ∀ x : E, ‖x‖ < 5 / 12 → F x = Ψ x := by
    intro x hρ
    simp only [hF]
    split_ifs with hx
    · rfl
    · exact hmid x (by linarith [not_lt.mp hx]) hρ.le
  have hFout : ∀ x : E, 1 / 3 < ‖x‖ → F x = ‖h x‖⁻¹ • h x := by
    intro x hρ
    simp only [hF]
    split_ifs with hx
    · exact (hmid x hρ.le (by linarith)).symm
    · rfl
  have hFc : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge ‖x‖ (5 / 12) with hx | hx
    · have h2 : F =ᶠ[𝓝 x] Ψ := by
        filter_upwards [hlt _ x hx] with y hy
        exact hFin y hy
      exact hΨc.contDiffAt.congr_of_eventuallyEq h2
    · have hx' : 1 / 3 < ‖x‖ := by linarith
      have h2 : F =ᶠ[𝓝 x] fun y => ‖h y‖⁻¹ • h y := by
        filter_upwards [hgt _ x hx'] with y hy
        exact hFout y hy
      have h3 : ContDiffAt ℝ 1 (fun y => ‖h y‖⁻¹ • h y) x :=
        ((hhc1.contDiffAt.norm ℝ (hh0 x hx'.le)).inv
          (norm_ne_zero_iff.mpr (hh0 x hx'.le))).smul hhc1.contDiffAt
      exact h3.congr_of_eventuallyEq h2
  have hFball : ∀ x : E, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1 := by
    intro x hx
    simp only [hF]
    split_ifs
    · exact hΨball x hx
    · exact norm_inv_smul_le _
  have hFsph : ∀ x : E, ‖x‖ = 1 → F x = R x := by
    intro x hρ
    rw [hFout x (by rw [hρ]; norm_num), hheq (Or.inr (by simp only [mem_ofPred_eq]; rw [hρ]; norm_num)),
      hF₀out x (by rw [hρ]; norm_num), hρ, inv_one, one_smul, R.norm_map, hρ, inv_one, one_smul]
  -- the two maps have the same Jacobian determinant everywhere
  have hdet : ∀ x : E, (fderiv ℝ F x).det = (fderiv ℝ Ψ x).det := by
    intro x
    rcases lt_or_ge ‖x‖ (5 / 12) with hx | hx
    · have h2 : F =ᶠ[𝓝 x] Ψ := by
        filter_upwards [hlt _ x hx] with y hy
        exact hFin y hy
      rw [h2.fderiv_eq]
    · have hx' : 1 / 3 < ‖x‖ := by linarith
      rw [Brouwer.det_fderiv_eq_zero_of_norm_eq_one (hFc.differentiable one_ne_zero x),
        Brouwer.det_fderiv_eq_zero_of_norm_eq_one (hΨc.differentiable one_ne_zero x)]
      · filter_upwards [hgt _ x hx'] with y hy
        exact hΨnorm y hy.le
      · filter_upwards [hgt _ x hx'] with y hy
        rw [hFout y hy]
        exact norm_inv_smul_eq_one (hh0 y hy.le)
  have e1 := integral_det_fderiv_eq_volume (volume : Measure E) hΨc hΨball hΨsph
  have e2 := integral_det_fderiv_eq_det_mul (volume : Measure E) R hFc hFball hFsph
  simp_rw [hdet] at e2
  rw [e1] at e2
  have hpos : 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne
  have e3 : 1 * ((volume : Measure E) (ball (0 : E) 1)).toReal =
      LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) * ((volume : Measure E) (ball (0 : E) 1)).toReal := by
    rw [one_mul]
    exact e2
  exact (mul_right_cancel₀ hpos.ne' e3).symm

/-- Let `R` be a linear isometry of a finite-dimensional real inner product space. If there is a
continuous map `F` on the product of the unit interval with the unit sphere, with values in the
space and without zeros, which is the inclusion of the sphere at time `0` and the restriction of
`R` at time `1`, then `det R = 1`. -/
theorem det_eq_one_of_homotopy (R : E ≃ₗᵢ[ℝ] E) (F : unitInterval × sphere (0 : E) 1 → E)
    (hF : Continuous F) (hne : ∀ p, F p ≠ 0) (h0 : ∀ u, F (0, u) = u)
    (h1 : ∀ u, F (1, u) = R u) : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  classical
  let s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1
  let H : ℝ × E → E := fun p => if h : p ∈ s then F (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else 0
  have hHs : ∀ p (h : p ∈ s), H p = F (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) := fun p h => dif_pos h
  refine det_eq_one_of_homotopy_continuousOn R H ?_ ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have h2 : s.domRestrict H = fun p : s => F (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) := by
      funext p
      exact hHs p.1 p.2
    change Continuous (s.domRestrict H)
    rw [h2]
    refine hF.comp (Continuous.prodMk ?_ ?_)
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  · intro p hp
    rw [hHs p hp]
    exact hne _
  · intro u hu
    have hmem : ((0 : ℝ), u) ∈ s := ⟨⟨le_rfl, zero_le_one⟩, hu⟩
    rw [hHs _ hmem]
    exact h0 ⟨u, hu⟩
  · intro u hu
    have hmem : ((1 : ℝ), u) ∈ s := ⟨⟨zero_le_one, le_rfl⟩, hu⟩
    rw [hHs _ hmem]
    exact h1 ⟨u, hu⟩

/-- If a continuous self-map `φ` of the unit sphere of a finite-dimensional real inner product
space is the restriction of a linear isometry `R` and is homotopic to the identity of the sphere,
then `det R = 1`. -/
theorem det_eq_one_of_homotopic (R : E ≃ₗᵢ[ℝ] E) (φ : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hφ : ∀ u, (φ u : E) = R u) (h : (ContinuousMap.id (sphere (0 : E) 1)).Homotopic φ) :
    LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  obtain ⟨G⟩ := h
  refine det_eq_one_of_homotopy R (fun p => (G p : E))
    (continuous_subtype_val.comp G.continuous) (fun p => ?_) (fun u => ?_) (fun u => ?_)
  · exact ne_zero_of_mem_unit_sphere (G p)
  · simp
  · simp [hφ]

/-- A continuous self-map of the unit sphere that is the restriction of a linear isometry of
determinant different from `1` is not homotopic to the identity of the sphere. -/
theorem not_homotopic_id_of_det_ne_one (R : E ≃ₗᵢ[ℝ] E)
    (hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) ≠ 1)
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hφ : ∀ u, (φ u : E) = R u) :
    ¬ (ContinuousMap.id (sphere (0 : E) 1)).Homotopic φ :=
  fun h => hR (det_eq_one_of_homotopic R φ hφ h)

/-- The reflection in the hyperplane orthogonal to a nonzero vector has determinant `-1`. -/
theorem det_reflection_orthogonal_singleton {v : E} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
    pow_one]

/-- **A reflection of a sphere is not homotopic to the identity.** A continuous self-map of the
unit sphere of a finite-dimensional real inner product space that is the restriction of the
reflection in the hyperplane orthogonal to a nonzero vector `v` is not homotopic to the identity
of the sphere. -/
theorem not_homotopic_id_of_eq_reflection {v : E} (hv : v ≠ 0)
    (φ : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hφ : ∀ u, (φ u : E) = (ℝ ∙ v)ᗮ.reflection u) :
    ¬ (ContinuousMap.id (sphere (0 : E) 1)).Homotopic φ := by
  refine not_homotopic_id_of_det_ne_one _ ?_ φ hφ
  rw [det_reflection_orthogonal_singleton hv]
  norm_num

/-- The reflection of Euclidean `n`-space in the coordinate hyperplane `x i = 0`, as a linear
isometry: it changes the sign of the coordinate `i` and keeps the other coordinates. -/
noncomputable def coordReflection {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection

/-- The coordinates of the image of a point under the reflection in the hyperplane `x i = 0`. -/
theorem coordReflection_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordReflection i x j = if j = i then -x j else x j := by
  unfold coordReflection
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  by_cases h : j = i
  · subst h
    simp [EuclideanSpace.inner_single_left]
    ring
  · simp [EuclideanSpace.inner_single_left, h]

/-- A coordinate reflection of Euclidean space has determinant `-1`. -/
theorem det_coordReflection {n : ℕ} (i : Fin n) :
    LinearMap.det ((coordReflection i).toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 :=
  det_reflection_orthogonal_singleton (by simp)

/-- A continuous self-map of the unit sphere of Euclidean `n`-space that changes the sign of one
coordinate and keeps the others is not homotopic to the identity of the sphere. -/
theorem not_homotopic_id_of_eq_coordReflection {n : ℕ} (i : Fin n)
    (φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hφ : ∀ u, (φ u : EuclideanSpace ℝ (Fin n)) = coordReflection i u) :
    ¬ (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).Homotopic φ := by
  refine not_homotopic_id_of_det_ne_one _ ?_ φ hφ
  rw [det_coordReflection]
  norm_num

end SphereDegree
