/-
Distances along curves of three-space for its flat and its hyperbolic metric.
-/
import Canon.Lemmas.Riemannian.HyperbolicComplete
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Curves of three-space that realise the Riemannian distance

* `Riemannian.riemannianEDist_flatMetric`: the Riemannian distance of the flat metric of an inner
  product space is its distance.
* `Riemannian.sbtw_of_edist_eq`: a curve of an inner product space that preserves distances near a
  parameter `t` passes through three points on a line, the middle one at `t`.
* `Riemannian.exists_eq_add_smul_of_edist_eq`: a curve of an inner product space that preserves
  distances near each parameter of an open interval is a straight line run at unit speed.
* `Riemannian.riemannianEDist_hyperbolicMetric_of_calibration`: in hyperbolic space
  `dr² + e^{2r} (dμ² + dλ²)`, a curve of unit speed along which a function with derivative of
  norm at most one increases at unit rate realises the distance between any two of its points.
* `Riemannian.verticalLine`, `Riemannian.halfCircle`: the vertical lines and the half-circles
  `μ² + e^{-2r} = e^w` in the planes `λ = y`, parametrised by arc length of the hyperbolic metric,
  with the distances between their points.
* `Riemannian.not_sbtw_of_mem_parabola`, `Riemannian.not_sbtw_of_mem_halfCircle`: no three points
  of a parabola `x₁ = k x₀² + c`, or of a half-circle `μ² + e^{-2r} = e^w`, lie on a line of `ℝ³`.
-/

open scoped Manifold ENNReal Topology ContDiff
open Bundle Set MeasureTheory

namespace Riemannian

/-- The Riemannian distance of the flat metric of an inner product space is its distance. -/
theorem riemannianEDist_flatMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y : F) :
    (letI : RiemannianBundle (fun x : F => TangentSpace 𝓘(ℝ, F) x) :=
        ⟨(flatMetric F).toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, F) x y) = edist x y :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ, F)) x y).symm

/-- If a curve `γ` of an inner product space preserves the distances between the parameters within
`η` of `t`, then `γ t` lies strictly between `γ (t - η)` and `γ (t + η)` on a line. -/
theorem sbtw_of_edist_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ : ℝ → F}
    {t η : ℝ} (hη : 0 < η)
    (h : ∀ s s' : ℝ, |s - t| ≤ η → |s' - t| ≤ η → edist (γ s) (γ s') = ENNReal.ofReal |s - s'|) :
    Sbtw ℝ (γ (t - η)) (γ t) (γ (t + η)) := by
  have hd : ∀ s s' : ℝ, |s - t| ≤ η → |s' - t| ≤ η → dist (γ s) (γ s') = |s - s'| := by
    intro s s' hs hs'
    have e := h s s' hs hs'
    rw [edist_dist] at e
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)).1 e
  have h1 : |t - η - t| ≤ η := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
  have h2 : |t - t| ≤ η := by simpa using hη.le
  have h3 : |t + η - t| ≤ η := by rw [add_sub_cancel_left, abs_of_pos hη]
  have hab : dist (γ (t - η)) (γ t) = η := by
    rw [hd _ _ h1 h2, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
  have hbc : dist (γ t) (γ (t + η)) = η := by
    rw [hd _ _ h2 h3, sub_add_cancel_left, abs_neg, abs_of_pos hη]
  have hac : dist (γ (t - η)) (γ (t + η)) = η + η := by
    rw [hd _ _ h1 h3, show t - η - (t + η) = -(η + η) by ring, abs_neg,
      abs_of_pos (add_pos hη hη)]
  refine ⟨dist_add_dist_eq_iff.1 (by rw [hab, hbc, hac]), ?_, ?_⟩
  · intro he
    rw [he, dist_self] at hab
    exact hη.ne hab
  · intro he
    rw [he, dist_self] at hbc
    exact hη.ne hbc

/-- A curve of an inner product space that preserves distances near each parameter of a nonempty
open interval is a straight line run at unit speed on that interval. -/
theorem exists_eq_add_smul_of_edist_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {γ : ℝ → F} {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) (hJn : J.Nonempty)
    (hγ : ∀ t ∈ J, ∃ ε : ℝ, 0 < ε ∧ ∀ s s' : ℝ, |s - t| < ε → |s' - t| < ε →
      edist (γ s) (γ s') = ENNReal.ofReal |s - s'|) :
    ∃ x v : F, ‖v‖ = 1 ∧ ∀ s ∈ J, γ s = x + s • v := by
  have hloc : ∀ t ∈ J, ∃ v : F, ‖v‖ = 1 ∧ ∀ᶠ s in 𝓝 t, γ s = γ t + (s - t) • v := by
    intro t ht
    obtain ⟨ε, hε, h⟩ := hγ t ht
    have hd : ∀ s s' : ℝ, |s - t| < ε → |s' - t| < ε → dist (γ s) (γ s') = |s - s'| := by
      intro s s' hs hs'
      have e := h s s' hs hs'
      rw [edist_dist] at e
      exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)).1 e
    have hη : 0 < ε / 2 := half_pos hε
    have hηε : ε / 2 < ε := half_lt_self hε
    have ha : |t - ε / 2 - t| < ε := by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    have hc : |t + ε / 2 - t| < ε := by rwa [add_sub_cancel_left, abs_of_pos hη]
    have hac : dist (γ (t - ε / 2)) (γ (t + ε / 2)) = ε := by
      rw [hd _ _ ha hc, show t - ε / 2 - (t + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε]
    have key : ∀ s : ℝ, |s - t| ≤ ε / 2 →
        γ s = AffineMap.lineMap (γ (t - ε / 2)) (γ (t + ε / 2)) ((s - (t - ε / 2)) / ε) := by
      intro s hs
      have hs' : |s - t| < ε := hs.trans_lt hηε
      obtain ⟨h1, h2⟩ := abs_le.1 hs
      apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
      · rw [hac, hd _ _ ha hs', abs_sub_comm, abs_of_nonneg (by linarith)]
        field_simp
      · rw [hac, hd _ _ hs' hc, abs_sub_comm, abs_of_nonneg (by linarith)]
        field_simp
        ring
    refine ⟨ε⁻¹ • (γ (t + ε / 2) - γ (t - ε / 2)), ?_, ?_⟩
    · rw [norm_smul, ← dist_eq_norm, dist_comm, hac, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε),
        inv_mul_cancel₀ hε.ne']
    · filter_upwards [Metric.ball_mem_nhds t hη] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [key s hs.le, key t (by simpa using hη.le)]
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_smul]
      module
  have hderiv : ∀ t ∈ J, ∃ v : F, ‖v‖ = 1 ∧ HasDerivAt γ v t ∧ deriv γ =ᶠ[𝓝 t] fun _ ↦ v := by
    intro t ht
    obtain ⟨v, hv, hev⟩ := hloc t ht
    have haff : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ γ t + (s - t) • v) v s := fun s ↦ by
      simpa using (((hasDerivAt_id s).sub_const t).smul_const v).const_add (γ t)
    refine ⟨v, hv, (haff t).congr_of_eventuallyEq hev, ?_⟩
    filter_upwards [hev.eventually_nhds] with s hs
    exact (Filter.EventuallyEq.deriv_eq hs).trans (haff s).deriv
  obtain ⟨t₀, ht₀⟩ := hJn
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : F, ∀ s ∈ J, deriv γ s = v₀ := by
    refine hJo.exists_is_const_of_deriv_eq_zero hJc.isPreconnected (fun t ht ↦ ?_) fun t ht ↦ ?_
    · obtain ⟨v, -, -, hD⟩ := hderiv t ht
      exact ((hasDerivAt_const t v).congr_of_eventuallyEq hD).differentiableAt.differentiableWithinAt
    · obtain ⟨v, -, -, hD⟩ := hderiv t ht
      exact ((hasDerivAt_const t v).congr_of_eventuallyEq hD).deriv
  have hγd : ∀ s ∈ J, HasDerivAt γ v₀ s := fun s hs ↦ by
    obtain ⟨v, -, hv, -⟩ := hderiv s hs
    rw [← hv₀ s hs, hv.deriv]
    exact hv
  obtain ⟨x, hx⟩ : ∃ x : F, ∀ s ∈ J, γ s - s • v₀ = x := by
    have hh : ∀ s ∈ J, HasDerivAt (fun s : ℝ ↦ γ s - s • v₀) 0 s := fun s hs ↦ by
      have h := (hγd s hs).sub ((hasDerivAt_id s).smul_const v₀)
      rw [one_smul, sub_self] at h
      exact h
    exact hJo.exists_is_const_of_deriv_eq_zero hJc.isPreconnected
      (fun s hs ↦ (hh s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ (hh s hs).deriv
  refine ⟨x, v₀, ?_, fun s hs ↦ ?_⟩
  · obtain ⟨v, hv, hv', -⟩ := hderiv t₀ ht₀
    rw [← hv₀ t₀ ht₀, hv'.deriv]
    exact hv
  · rw [← hx s hs]
    abel

/-- No three points of a parabola `x₁ = k x₀² + c₁`, `k ≠ 0`, of a plane `x₂ = c₂` lie on a
line. -/
theorem not_sbtw_of_mem_parabola {k : ℝ} (hk : k ≠ 0) (c₁ c₂ : ℝ) {a b c : E3}
    (ha : a 1 - k * a 0 ^ 2 = c₁ ∧ a 2 = c₂) (hb : b 1 - k * b 0 ^ 2 = c₁ ∧ b 2 = c₂)
    (hc : c 1 - k * c 0 ^ 2 = c₁ ∧ c 2 = c₂) : ¬ Sbtw ℝ a b c := by
  intro hbtw
  obtain ⟨⟨r, ⟨hr0, hr1⟩, rfl⟩, hne⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hbtw
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hb
  have h0 : a 0 = c 0 := by
    have e : k * (r * (1 - r)) * (a 0 - c 0) ^ 2 = 0 := by
      linear_combination hb.1 - (1 - r) * ha.1 - r * hc.1
    have hr : k * (r * (1 - r)) ≠ 0 := mul_ne_zero hk (mul_pos hr0 (sub_pos.2 hr1)).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 e).resolve_left hr))
  refine hne ?_
  ext i
  fin_cases i
  · exact h0
  · change a 1 = c 1
    have e1 := ha.1
    have e2 := hc.1
    rw [h0] at e1
    linarith
  · change a 2 = c 2
    rw [ha.2, hc.2]

/-- No three points of a half-circle `μ² + e^{-2r} = e^w` of a plane `λ = y` lie on a line of
`ℝ³` with coordinates `(r, μ, λ)`. -/
theorem not_sbtw_of_mem_halfCircle (w y : ℝ) {a b c : E3}
    (ha : a 1 ^ 2 + Real.exp (-2 * a 0) = Real.exp w ∧ a 2 = y)
    (hb : b 1 ^ 2 + Real.exp (-2 * b 0) = Real.exp w ∧ b 2 = y)
    (hc : c 1 ^ 2 + Real.exp (-2 * c 0) = Real.exp w ∧ c 2 = y) : ¬ Sbtw ℝ a b c := by
  intro hbtw
  obtain ⟨⟨r, ⟨hr0, hr1⟩, rfl⟩, hne⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hbtw
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hb
  have hconv := convexOn_exp.2 (mem_univ (-2 * a 0)) (mem_univ (-2 * c 0)) (sub_nonneg.2 hr1.le)
    hr0.le (by ring : 1 - r + r = 1)
  simp only [smul_eq_mul] at hconv
  rw [show -2 * (r * (c 0 - a 0) + a 0) = (1 - r) * (-2 * a 0) + r * (-2 * c 0) by ring] at hb
  have h1 : a 1 = c 1 := by
    have e : r * (1 - r) * (a 1 - c 1) ^ 2 ≤ 0 := by
      linear_combination (1 - r) * ha.1 + r * hc.1 - hb.1 + hconv
    have hr : 0 < r * (1 - r) := mul_pos hr0 (sub_pos.2 hr1)
    have e' : (a 1 - c 1) ^ 2 ≤ 0 := by
      by_contra hcon
      exact absurd e (not_le.2 (mul_pos hr (not_le.1 hcon)))
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e' (sq_nonneg _)))
  have h0 : a 0 = c 0 := by
    have e : Real.exp (-2 * a 0) = Real.exp (-2 * c 0) := by
      have e1 := ha.1
      have e2 := hc.1
      rw [h1] at e1
      linarith
    have := Real.exp_injective e
    linarith
  refine hne ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · change a 2 = c 2
    rw [ha.2, hc.2]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`, let `γ` be a `C¹` curve of unit speed and `φ`
a `C¹` function whose derivative has norm at most one, with `φ (γ t) = t` for all `t`. Then the
Riemannian distance of two points of `γ` is the difference of their parameters. -/
theorem riemannianEDist_hyperbolicMetric_of_calibration {γ γ' : ℝ → E3}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hunit : ∀ t, warpedMetric Real.exp Real.exp (γ t) (γ' t) (γ' t) = 1)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ y v : E3, |fderiv ℝ φ y v| ≤ √(warpedMetric Real.exp Real.exp y v v))
    (hφγ : ∀ t, φ (γ t) = t) (s s' : ℝ) :
    (letI : RiemannianBundle (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨hyperbolicMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E3) (γ s) (γ s')) = ENNReal.ofReal |s - s'| := by
  let _ : RiemannianBundle (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) :=
    ⟨hyperbolicMetric.toRiemannianMetric⟩
  have hle : ∀ a b : ℝ, a ≤ b →
      Manifold.riemannianEDist 𝓘(ℝ, E3) (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
    intro a b hab
    rw [riemannianEDist_eq_sqrt hyperbolicMetric]
    have hc : ContDiff ℝ 1 γ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t ↦ (hγ t).differentiableAt, ?_⟩
      rw [show deriv γ = γ' from funext fun t ↦ (hγ t).deriv]
      exact hγ'
    have hm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) 1 γ (Set.Icc a b) := hc.contMDiff.contMDiffOn
    refine (riemannianEDist_le_lintegral (M := E3) hyperbolicMetric.inner hm hab).trans ?_
    have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.sqrt (hyperbolicMetric.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ t 1))) = 1 := by
      intro t
      have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) γ t 1 = γ' t := by
        rw [mfderiv_eq_fderiv, (hγ t).hasFDerivAt.fderiv]
        exact one_smul ℝ _
      rw [hd]
      have : hyperbolicMetric.inner (γ t) (γ' t) (γ' t) = 1 := hunit t
      rw [this]
      simp
    refine (le_of_eq (MeasureTheory.lintegral_congr fun t => h1 t)).trans ?_
    simp
  refine le_antisymm ?_ ?_
  · rcases le_total s s' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hle s s' h
    · rw [abs_of_nonneg (sub_nonneg.2 h), Manifold.riemannianEDist_comm]
      exact hle s' s h
  · rw [riemannianEDist_eq_sqrt hyperbolicMetric]
    have h := ofReal_abs_sub_le_riemannianEDist (warpedMetric Real.exp Real.exp) hφ hb
      (γ s) (γ s')
    rw [hφγ, hφγ] at h
    exact h

/-! ### Vertical lines -/

/-- The vertical line over the point `(b₁, b₂)` of the plane, as a curve in `ℝ³`. -/
noncomputable def verticalLine (b₁ b₂ : ℝ) (t : ℝ) : E3 := !₂[t, b₁, b₂]

/-- The vertical line has the constant velocity `(1, 0, 0)`. -/
theorem hasDerivAt_verticalLine (b₁ b₂ t : ℝ) :
    HasDerivAt (verticalLine b₁ b₂) (EuclideanSpace.single 0 (1 : ℝ)) t := by
  have h : verticalLine b₁ b₂ = fun t : ℝ ↦
      t • (EuclideanSpace.single 0 (1 : ℝ) : E3) + !₂[0, b₁, b₂] := by
    funext t
    ext i
    fin_cases i <;> simp [verticalLine]
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const
    (EuclideanSpace.single 0 (1 : ℝ) : E3)).add_const !₂[0, b₁, b₂]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` two points of a vertical line are at Riemannian
distance the difference of their heights. -/
theorem riemannianEDist_hyperbolicMetric_verticalLine (b₁ b₂ s s' : ℝ) :
    (letI : RiemannianBundle (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨hyperbolicMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E3) (verticalLine b₁ b₂ s) (verticalLine b₁ b₂ s')) =
      ENNReal.ofReal |s - s'| := by
  refine riemannianEDist_hyperbolicMetric_of_calibration (γ' := fun _ ↦ EuclideanSpace.single 0 1)
    (hasDerivAt_verticalLine b₁ b₂) continuous_const (fun t ↦ ?_)
    (φ := fun z : E3 ↦ z 0) (coord 0).contDiff abs_fderiv_coord_zero_le (fun t ↦ ?_) s s'
  · rw [warpedMetric_apply]
    simp
  · simp [verticalLine]

/-- The vertical line over `(b₁, b₂)` is the set of the points of `ℝ³` with last two coordinates
`b₁` and `b₂`. -/
theorem range_verticalLine (b₁ b₂ : ℝ) :
    range (verticalLine b₁ b₂) = {x : E3 | x 1 = b₁ ∧ x 2 = b₂} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact h1.symm
    · exact h2.symm

/-- In flat space two points of a vertical line are at distance the difference of their
heights. -/
theorem edist_verticalLine (b₁ b₂ s s' : ℝ) :
    edist (verticalLine b₁ b₂ s) (verticalLine b₁ b₂ s') = ENNReal.ofReal |s - s'| := by
  rw [edist_dist, EuclideanSpace.dist_eq]
  congr 1
  simp [verticalLine, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-! ### Half-circles -/

/-- The half-circle `μ² + e^{-2r} = e^w` in the plane `λ = y`, as a curve in `ℝ³` with
coordinates `(r, μ, λ)`. In the upper half-space, with height `e^{-r}`, it is the half-circle of
radius `e^{w/2}` about the origin of that vertical plane. -/
noncomputable def halfCircle (w y : ℝ) (s : ℝ) : E3 :=
  !₂[Real.log (Real.cosh s) - w / 2, Real.exp (w / 2) * (Real.sinh s / Real.cosh s), y]

/-- The velocity of the half-circle. -/
theorem hasDerivAt_halfCircle (w y s : ℝ) :
    HasDerivAt (halfCircle w y)
      !₂[Real.sinh s / Real.cosh s, Real.exp (w / 2) / Real.cosh s ^ 2, 0] s := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s) - w / 2)
      (Real.sinh s / Real.cosh s) s :=
    ((Real.hasDerivAt_cosh s).log hc).sub_const _
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (w / 2) * (Real.sinh s / Real.cosh s))
      (Real.exp (w / 2) / Real.cosh s ^ 2) s := by
    have h := ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc).const_mul
      (Real.exp (w / 2))
    rw [show Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s = 1 by
      rw [← sq, ← sq, Real.cosh_sq]
      ring, mul_one_div] at h
    exact h
  have h : halfCircle w y = fun s : ℝ ↦
      (Real.log (Real.cosh s) - w / 2) • (EuclideanSpace.single 0 (1 : ℝ) : E3) +
        (Real.exp (w / 2) * (Real.sinh s / Real.cosh s)) • (EuclideanSpace.single 1 (1 : ℝ) : E3)
        + !₂[0, 0, y] := by
    funext t
    ext i
    fin_cases i <;> simp [halfCircle]
  have h' : (!₂[Real.sinh s / Real.cosh s, Real.exp (w / 2) / Real.cosh s ^ 2, 0] : E3) =
      (Real.sinh s / Real.cosh s) • (EuclideanSpace.single 0 (1 : ℝ) : E3) +
        (Real.exp (w / 2) / Real.cosh s ^ 2) • (EuclideanSpace.single 1 (1 : ℝ) : E3) := by
    ext i
    fin_cases i <;> simp
  rw [h, h']
  exact ((h1.smul_const _).add (h2.smul_const _)).add_const _

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` two points of a half-circle `μ² + e^{-2r} = e^w`
of a plane `λ = y` are at Riemannian distance the difference of their parameters. -/
theorem riemannianEDist_hyperbolicMetric_halfCircle (w y s s' : ℝ) :
    (letI : RiemannianBundle (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨hyperbolicMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E3) (halfCircle w y s) (halfCircle w y s')) =
      ENNReal.ofReal |s - s'| := by
  refine riemannianEDist_hyperbolicMetric_of_calibration
    (γ' := fun s ↦ !₂[Real.sinh s / Real.cosh s, Real.exp (w / 2) / Real.cosh s ^ 2, 0])
    (hasDerivAt_halfCircle w y) ?_ (fun t ↦ ?_)
    (contDiff_arsinh_mul_exp 1) (abs_fderiv_arsinh_mul_exp_le (Or.inl rfl)) (fun t ↦ ?_) s s'
  · have hc : ∀ s : ℝ, Real.cosh s ≠ 0 := fun s ↦ (Real.cosh_pos s).ne'
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_sinh.div Real.continuous_cosh hc
    · exact continuous_const.div (Real.continuous_cosh.pow 2) fun s ↦ pow_ne_zero 2 (hc s)
    · exact continuous_const
  · have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have he : Real.exp (w / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [warpedMetric_apply]
    simp only [halfCircle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.exp_sub, Real.exp_log (Real.cosh_pos t)]
    field_simp
    rw [Real.cosh_sq]
    ring
  · have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have he : Real.exp (w / 2) ≠ 0 := (Real.exp_pos _).ne'
    have : halfCircle w y t 1 * Real.exp (halfCircle w y t 0) = Real.sinh t := by
      simp only [halfCircle, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.exp_sub, Real.exp_log (Real.cosh_pos t)]
      field_simp
    rw [this, Real.arsinh_sinh]

end Riemannian
