/-
Round circles in a chart of a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams

/-!
# Round circles in a chart of a Riemann surface

A circle that is round in a chart of a Riemann surface is smoothly embedded, and two such circles of
one chart are transverse as soon as the distance of their centres is neither the difference nor the
sum of the radii.

## Main definitions and results

* `Published5.chartCircle φ a r`: the circle that has centre `a` and radius `r` in the chart `φ`.
* `Published5.isSmoothEmbedding_chartCircle`, `Published5.im_velocity_chartCircle_ne_zero`: such
  circles are smoothly embedded, and transverse to each other.
* `Published5.isPreconnected_ball_sdiff_closedBall`: a round annulus is connected.
-/

open Set Metric Topology FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {φ ψ : OpenPartialHomeomorph S ℂ}

/-- The circle that has centre `a` and radius `r` in the chart `φ`. -/
def chartCircle (φ : OpenPartialHomeomorph S ℂ) (a : ℂ) (r : ℝ) (u : Circle) : S :=
  φ.symm (a + r * u)

/-- The parameter `a + r u` runs through the circle of radius `r` about `a`. -/
theorem add_mul_mem_sphere (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (u : Circle) : a + r * u ∈ sphere a r := by
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

omit [ChartedSpace ℂ S] in
/-- A circle in a chart is the image of a round circle of the plane. -/
theorem range_chartCircle (φ : OpenPartialHomeomorph S ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    range (chartCircle φ a r) = φ.symm '' sphere a r := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, add_mul_mem_sphere a hr.le u, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ' : ‖ζ - a‖ = r := mem_sphere_iff_norm.1 hζ
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine ⟨⟨(ζ - a) / r, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_div, hζ', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
    · change φ.symm (a + r * ((ζ - a) / r)) = φ.symm ζ
      rw [mul_div_cancel₀ _ hr', add_sub_cancel]

/-- A round annulus in the plane is connected. -/
theorem isPreconnected_ball_sdiff_closedBall (a : ℂ) {r ρ : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (ball a ρ \ closedBall a r) := by
  have h : ball a ρ \ closedBall a r =
      (fun p : ℝ × Circle => a + p.1 * p.2) '' Ioo r ρ ×ˢ univ := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball_iff_norm] at h1
      rw [mem_closedBall_iff_norm, not_le] at h2
      have h0 : ‖ζ - a‖ ≠ 0 := (hr.trans_lt h2).ne'
      refine ⟨⟨‖ζ - a‖, ⟨(ζ - a) / ‖ζ - a‖, mem_sphere_zero_iff_norm.2 ?_⟩⟩,
        ⟨⟨h2, h1⟩, trivial⟩, ?_⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self h0]
      · change a + ‖ζ - a‖ * ((ζ - a) / ‖ζ - a‖) = ζ
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0), add_sub_cancel]
    · rintro ⟨⟨t, u⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have h0 := mem_sphere_iff_norm.1 (add_mul_mem_sphere a (hr.trans h1.le) u)
      exact ⟨mem_ball_iff_norm.2 (h0.trans_lt h2),
        fun h3 => absurd (mem_closedBall_iff_norm.1 h3) (not_le.2 (h1.trans_eq h0.symm))⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A change between two charts of a Riemann surface has a non-zero complex derivative. -/
theorem exists_hasDerivAt_transition [IsManifold 𝓘(ℂ) ω S] (hφ : φ ∈ atlas ℂ S)
    (hψ : ψ ∈ atlas ℂ S) {ζ : ℂ} (hζ : ζ ∈ φ.target) (hζ' : φ.symm ζ ∈ ψ.source) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (fun x => ψ (φ.symm x)) v ζ := by
  have key : ∀ {φ ψ : OpenPartialHomeomorph S ℂ}, φ ∈ atlas ℂ S → ψ ∈ atlas ℂ S → ∀ {ζ : ℂ},
      ζ ∈ φ.target → φ.symm ζ ∈ ψ.source →
      DifferentiableAt ℂ (fun x => ψ (φ.symm x)) ζ := by
    intro φ ψ hφ hψ ζ hζ hζ'
    have h : ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm.trans ψ).source := by
      have := (mem_groupoid_of_pregroupoid.1
        ((contDiffGroupoid ω 𝓘(ℂ)).compatible hφ hψ)).1
      simpa [contDiffPregroupoid] using this
    exact ((h ζ ⟨hζ, hζ'⟩).contDiffAt ((φ.symm.trans ψ).open_source.mem_nhds
      ⟨hζ, hζ'⟩)).differentiableAt (by simp)
  have h1 := (key hφ hψ hζ hζ').hasDerivAt
  refine ⟨_, fun h0 => ?_, h1⟩
  have h2 := (key hψ hφ (ψ.map_source hζ') (by
    rw [ψ.left_inv hζ']; exact φ.map_target hζ)).hasDerivAt
  have h3 := HasDerivAt.comp (h₂ := fun x => φ (ψ.symm x)) ζ h2 h1
  have h4 : ((fun x => φ (ψ.symm x)) ∘ fun x => ψ (φ.symm x)) =ᶠ[𝓝 ζ] id := by
    filter_upwards [(φ.symm.trans ψ).open_source.mem_nhds ⟨hζ, hζ'⟩] with x hx
    have hx' : φ.symm x ∈ ψ.source := hx.2
    rw [Function.comp_apply, ψ.left_inv hx', φ.right_inv hx.1, id]
  have h5 := (h4.hasDerivAt_iff.1 h3).unique (hasDerivAt_id ζ)
  rw [h0, mul_zero] at h5
  exact zero_ne_one h5

/-- The velocity of a circle in a chart `φ` is `i r u`, up to a non-zero complex factor that
depends on the point of the surface alone. -/
theorem exists_velocity_chartCircle [IsManifold 𝓘(ℂ) ω S] (hφ : φ ∈ atlas ℂ S) {ζ : ℂ}
    (hζ : ζ ∈ φ.target) : ∃ v : ℂ, v ≠ 0 ∧ ∀ (a : ℂ) (r : ℝ) (u : Circle), a + r * u = ζ →
      HeegaardFloer.velocity (chartCircle φ a r) u = v * (r * u * Complex.I) := by
  obtain ⟨v, hv, h⟩ := exists_hasDerivAt_transition hφ (chart_mem_atlas ℂ (φ.symm ζ)) hζ
    (mem_chart_source ℂ _)
  refine ⟨v, hv, fun a r u hu => ?_⟩
  have he : (fun θ : ℝ => chartAt ℂ (chartCircle φ a r u) (chartCircle φ a r (u * Circle.exp θ))) =
      (fun x => chartAt ℂ (φ.symm ζ) (φ.symm x)) ∘
        fun θ : ℝ => a + r * u * Complex.exp (θ * Complex.I) := by
    funext θ
    rw [Function.comp_apply, chartCircle, chartCircle, hu, Circle.coe_mul, Circle.coe_exp,
      mul_assoc]
  have h1 : HasDerivAt (fun θ : ℝ => a + r * u * Complex.exp (θ * Complex.I))
      (r * u * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 :=
    ((HasDerivAt.cexp ((HasDerivAt.ofReal_comp (hasDerivAt_id 0)).mul_const Complex.I)).const_mul
      _).const_add a
  have h0 : a + r * u * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = ζ := by
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hu]
  have h2 : HasDerivAt (fun x => chartAt ℂ (φ.symm ζ) (φ.symm x)) v
      (a + r * u * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by rwa [h0]
  rw [HeegaardFloer.velocity, he, (h2.comp (0 : ℝ) h1).deriv]
  simp

/-- A circle that is round in a chart of a Riemann surface is smoothly embedded. -/
theorem isSmoothEmbedding_chartCircle [RiemannSurface S] (hφ : φ ∈ atlas ℂ S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) (h : sphere a r ⊆ φ.target) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (chartCircle φ a r) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine HeegaardFloer.SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id)
    (a := chartCircle φ a r) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (fun u v huv => ?_) ?_
    fun u => ?_
  · have := φ.symm.injOn (h (add_mul_mem_sphere a hr.le u)) (h (add_mul_mem_sphere a hr.le v)) huv
    exact Circle.ext (mul_left_cancel₀ hr' (add_left_cancel this))
  · refine (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hφ)).comp_contMDiff ?_
      fun θ => h (add_mul_mem_sphere a hr.le (Circle.exp θ))
    refine ContDiff.contMDiff ?_
    simp only [Circle.coe_exp]
    have h1 : ContDiff ℝ ∞ fun θ : ℝ => (θ : ℂ) := Complex.ofRealCLM.contDiff
    exact contDiff_const.add (contDiff_const.mul (h1.mul contDiff_const).cexp)
  · obtain ⟨v, hv, h1⟩ := exists_velocity_chartCircle hφ (h (add_mul_mem_sphere a hr.le u))
    have := h1 a r u rfl
    rw [HeegaardFloer.velocity] at this
    rw [this]
    simp [hv, hr.ne']

/-- Two circles that are round in one chart are transverse when the distance of their centres is
neither the difference nor the sum of the radii. -/
theorem im_velocity_chartCircle_ne_zero [IsManifold 𝓘(ℂ) ω S] (hφ : φ ∈ atlas ℂ S) {a b : ℂ}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : sphere a r ⊆ φ.target) (hb : sphere b s ⊆ φ.target)
    (h1 : ‖b - a‖ ≠ |r - s|) (h2 : ‖b - a‖ ≠ r + s) {u v : Circle}
    (h : chartCircle φ a r u = chartCircle φ b s v) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (chartCircle φ a r) u) *
      HeegaardFloer.velocity (chartCircle φ b s) v).im ≠ 0 := by
  have he : a + r * u = b + s * v :=
    φ.symm.injOn (ha (add_mul_mem_sphere a hr.le u)) (hb (add_mul_mem_sphere b hs.le v)) h
  obtain ⟨q, hq, h3⟩ := exists_velocity_chartCircle hφ (ha (add_mul_mem_sphere a hr.le u))
  have h4 := SphereDiagrams.velocity_independent hr hs h1 h2 u v (congrArg _ he)
  rw [PlaneCircles.velocity_planeCircle, PlaneCircles.velocity_planeCircle] at h4
  rw [h3 a r u rfl, h3 b s v he.symm, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.im_ofReal_mul]
  exact mul_ne_zero (Complex.normSq_pos.2 hq).ne' h4

end Published5
