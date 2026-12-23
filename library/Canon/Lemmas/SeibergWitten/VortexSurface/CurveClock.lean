/-
Clocks at the points of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockShift
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ZeroVolume

/-!
# Clocks from holomorphic curves

The zeros of a normal section `σ` are a holomorphic curve. Near a zero at which `σ` changes with the
time there is a function that measures the time of all fields near the vortices along the curve.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_isClock`: this function.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] [CompactSpace Y] in
/-- The norms of a function on a small set. -/
private theorem norms_le {h : ℝ → Y → ℝ} {S : Set (ℝ × Y)} (hh : IsTestField S h) {M V : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p ∈ S, |h p.1 p.2| ≤ M) (hV0 : 0 ≤ V)
    (hV : (volume.prod (frameVolume e)) S ≤ ENNReal.ofReal V) :
    pathMean e h ≤ M * √V ∧ ∫ p : ℝ × Y, |h p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ M * V := by
  have hS : (volume.prod (frameVolume e)) S < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
  have hS1 : (volume.prod (frameVolume e)).real S ≤ V := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hV0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
  have h1 {F : ℝ × Y → ℝ} {N : ℝ} (hN0 : 0 ≤ N) (hF : ∀ p ∈ S, |F p| ≤ N)
      (hF0 : ∀ p, h p.1 p.2 = 0 → F p = 0) : ∫ p, F p ∂(volume.prod (frameVolume e)) ≤ N * V := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun p hp => hF0 p (by
      by_contra h2
      exact hp (hh.2.2 (subset_tsupport _ h2)))]
    exact (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const hS hF).trans
      (mul_le_mul_of_nonneg_left hS1 hN0))
  constructor
  · rw [pathMean, ← Real.sqrt_sq hM0, ← Real.sqrt_mul (sq_nonneg M)]
    refine Real.sqrt_le_sqrt (h1 (sq_nonneg M) (fun p hp => ?_) fun p hp => by simp [hp])
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM p hp) 2
  · exact h1 hM0 (fun p hp => (abs_abs _).trans_le (hM p hp)) fun p hp => by simp [hp]

/-- The clock: the change of the square of the norm of `σ` in the time, near the zeros of `σ`. -/
private def clock (f : ℝ → Y → ℝ) (θ : ℝ → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (ρ : ℝ) (t : ℝ) (y : Y) : ℝ :=
  ρ ^ 4 * (f t y * θ (ρ ^ 2 * ‖σ t y‖ ^ 2) * ⟪deriv (fun s => σ s y) t, σ t y⟫)

/-- The set on which it lives. -/
private def clockSet (f : ℝ → Y → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (ρ : ℝ) : Set (ℝ × Y) :=
  {p | p ∈ tsupport (fun p : ℝ × Y => f p.1 p.2) ∧ ρ ^ 2 * ‖σ p.1 p.2‖ ^ 2 ≤ 1}

section Clock

variable {f : ℝ → Y → ℝ} {θ : ℝ → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hf : IsTestField univ f) (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ x, 1 ≤ x → θ x = 0)

include hσ hf hθ hθ0 in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem isTestField_clock (ρ : ℝ) : IsTestField (clockSet f σ ρ) (clock f θ σ ρ) := by
  have h1 : IsSmoothFunctionFamily fun t y => ⟪deriv (fun s => σ s y) t, σ t y⟫ :=
    isSmoothFunctionFamily_bilin (innerSL ℝ) (IsSmoothFunctionFamily.deriv hσ) hσ
  have h2 : IsSmoothFunctionFamily fun t y => θ (ρ ^ 2 * ‖σ t y‖ ^ 2) :=
    (hθ.comp (contDiff_const.mul contDiff_id)).contMDiff.comp (isSmoothFunctionFamily_norm_sq hσ)
  have h3 : IsClosed (clockSet f σ ρ) := (isClosed_tsupport _).inter
    (isClosed_le (continuous_const.mul (hσ.continuous.norm.pow 2)) continuous_const)
  have h4 : tsupport (fun p : ℝ × Y => clock f θ σ ρ p.1 p.2) ⊆ clockSet f σ ρ := by
    refine closure_minimal (fun p hp => ?_) h3
    have hp' := right_ne_zero_of_mul hp
    refine ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hp')), ?_⟩
    by_contra h5
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hp') (hθ0 _ (not_le.1 h5).le)
  exact ⟨contMDiff_const.mul ((hf.1.mul h2).mul h1),
    hf.2.1.of_isClosed_subset (isClosed_tsupport _) (h4.trans inter_subset_left), h4⟩

private theorem abs_terms_le {ρ F F' T T' i j k C D : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hF : |F| ≤ 1) (hF' : |F'| ≤ D) (hT : |T| ≤ 1) (hT' : |T'| ≤ D) (hi : |i| ≤ C)
    (hi' : ρ * |i| ≤ C) (hj : |j| ≤ C ^ 2) (hk : |k| ≤ C) :
    |ρ ^ 4 * ((F' * T + F * (T' * (ρ ^ 2 * (2 * i)))) * i + F * T * (j + k))| ≤
      (D * C + 2 * D * C ^ 2 + C ^ 2 + C) * ρ ^ 4 := by
  have h1 : |F' * T * i| ≤ D * C := by
    rw [abs_mul, abs_mul]
    calc |F'| * |T| * |i| ≤ D * 1 * C := by gcongr
      _ = D * C := by ring
  have h2 : |2 * (F * T') * (ρ * i) ^ 2| ≤ 2 * D * C ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_pow, abs_mul, abs_of_nonneg hρ]
    calc 2 * (|F| * |T'|) * (ρ * |i|) ^ 2 ≤ 2 * (1 * D) * C ^ 2 := by gcongr
      _ = 2 * D * C ^ 2 := by ring
  have h3 : |F * T * (j + k)| ≤ C ^ 2 + C := by
    rw [abs_mul, abs_mul]
    calc |F| * |T| * |j + k| ≤ 1 * 1 * (C ^ 2 + C) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hj hk)
      _ = C ^ 2 + C := by ring
  rw [abs_mul, abs_of_nonneg (pow_nonneg hρ 4), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ 4)
  rw [show (F' * T + F * (T' * (ρ ^ 2 * (2 * i)))) * i + F * T * (j + k) =
    F' * T * i + 2 * (F * T') * (ρ * i) ^ 2 + F * T * (j + k) by ring]
  linarith [abs_add_three (F' * T * i) (2 * (F * T') * (ρ * i) ^ 2) (F * T * (j + k))]

include hσ hf hθ in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The bounds for the clock. -/
private theorem exists_clock_le {C : ℝ} (hC : ∀ t y, ‖deriv (fun s => σ s y) t‖ ≤ C)
    (hC' : ∀ t y, ‖deriv (fun s => deriv (fun s => σ s y) s) t‖ ≤ C) (hf1 : ∀ t y, |f t y| ≤ 1)
    (hθ1 : ∀ x, |θ x| ≤ 1) {D : ℝ} (hD : ∀ x, |deriv θ x| ≤ D)
    (hD' : ∀ t y, |deriv (fun s => f s y) t| ≤ D) : ∃ M, 0 ≤ M ∧ ∀ ρ, 1 ≤ ρ →
      ∀ p ∈ clockSet f σ ρ, |clock f θ σ ρ p.1 p.2| ≤ M * ρ ^ 3 ∧
        |deriv (fun s => clock f θ σ ρ s p.2) p.1| ≤ M * ρ ^ 4 := by
  refine ⟨|D| * |C| + 2 * |D| * |C| ^ 2 + |C| ^ 2 + |C|, by positivity, fun ρ hρ p hp => ?_⟩
  obtain ⟨t, y⟩ := p
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hx : ρ * ‖σ t y‖ ≤ 1 := (sq_le_one_iff₀ (by positivity)).1 (by rw [mul_pow]; exact hp.2)
  have hx1 : ‖σ t y‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _) hρ).trans hx
  set a := fun s => deriv (fun s => σ s y) s
  set a' := deriv a t
  have ha : ‖a t‖ ≤ |C| := (hC t y).trans (le_abs_self C)
  have ha' : ‖a'‖ ≤ |C| := (hC' t y).trans (le_abs_self C)
  have h1 : |⟪a t, σ t y⟫| ≤ |C| * ‖σ t y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h2 : |⟪a', σ t y⟫| ≤ |C| :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ha' hx1 (norm_nonneg _) (abs_nonneg C)).trans_eq
      (mul_one _))
  have d1 := (IsSmoothFunctionFamily.differentiableAt hσ y t).hasDerivAt
  have d2 := (IsSmoothFunctionFamily.differentiableAt (IsSmoothFunctionFamily.deriv hσ) y
    t).hasDerivAt
  have d3 := (IsSmoothFunctionFamily.differentiableAt hf.1 y t).hasDerivAt
  have d4 := ((hθ.differentiable (by simp)) (ρ ^ 2 * ‖σ t y‖ ^ 2)).hasDerivAt.comp t
    (d1.norm_sq.const_mul (ρ ^ 2))
  have d5 := ((d3.mul d4).mul (d2.inner ℝ d1)).const_mul (ρ ^ 4)
  have h3 : ρ * |⟪a t, σ t y⟫| ≤ |C| := by
    calc ρ * |⟪a t, σ t y⟫| ≤ ρ * (|C| * ‖σ t y‖) := by gcongr
      _ = |C| * (ρ * ‖σ t y‖) := by ring
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have h4 : |⟪a t, σ t y⟫| ≤ |C| := (le_mul_of_one_le_left (abs_nonneg _) hρ).trans h3
  constructor
  · calc |clock f θ σ ρ t y| = ρ ^ 3 * (|f t y| * |θ (ρ ^ 2 * ‖σ t y‖ ^ 2)| *
          (ρ * |⟪a t, σ t y⟫|)) := by
          rw [clock, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hρ0 4)]
          ring
      _ ≤ ρ ^ 3 * (1 * 1 * |C|) := by
          gcongr
          exacts [hf1 t y, hθ1 _]
      _ = |C| * ρ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · refine (congrArg abs d5.deriv).trans_le ?_
    simp only [Function.comp_apply, Pi.mul_apply,
      real_inner_comm (deriv (fun s => σ s y) t) (σ t y)]
    refine abs_terms_le hρ0.le (abs_nonneg D) (hf1 t y)
      ((hD' t y).trans (le_abs_self D)) (hθ1 _) ((hD _).trans (le_abs_self D)) h4 h3 ?_ h2
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ha 2

end Clock

/-- The square of the norm of the vortex, up to a constant factor. -/
private def size (g : ℂ → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ) (y : Y) : ℝ :=
  ‖σ t y‖ ^ 2 * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ^ 2

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The square of the norm of a field near the vortex. -/
private theorem exists_abs_norm_sq_sub_le {κ : ℝ} (hκ : 0 < κ) {g : ℂ → ℝ} {C δ : ℝ}
    (hC : HasRadialBounds g C δ) (D : ℝ) : ∃ M, 0 ≤ M ∧ ∀ ρ, 1 ≤ ρ →
      ∀ (σ B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (φ : ℍ[ℝ]), ⟪B t y, σ t y⟫ = 0 → ‖B t y‖ ≤ D →
        ‖φ - vortexSpinor κ g ρ σ B t y‖ ≤ 1 →
        |‖φ‖ ^ 2 - 2 * κ * ρ ^ 4 * size g σ ρ t y| ≤ M * ρ := by
  have hC0 := hC.nonneg
  refine ⟨2 * (√(2 * κ) + √(κ / 2) * C ^ 2 * |D|) + 1 + (√(κ / 2) * C ^ 2 * |D|) ^ 2,
    by positivity, fun ρ hρ σ B t y φ h0 hD h => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h1 := hC.one_sub_nonneg _ hr
  have h2 := hC.one_sub_mul_exp_neg_le_const hr
  have h3 := hC.one_sub_mul_exp_neg_nonneg hr
  set x := g (ρ * ‖σ t y‖ : ℝ)
  set c := ρ ^ 2 * √(2 * κ) * Real.exp x
  set d := √(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) * Real.exp (-x)
  have h4 : vortexSpinor κ g ρ σ B t y = c • σ t y + d • B t y := rfl
  set M := √(κ / 2) * C ^ 2 * |D| with hM
  have h5 : ‖vortexSpinor κ g ρ σ B t y‖ ^ 2 =
      2 * κ * ρ ^ 4 * (‖σ t y‖ ^ 2 * Real.exp x ^ 2) + ‖d • B t y‖ ^ 2 := by
    have e1 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [h4, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm, h0,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, e1]
    ring
  have h6 : ‖d • B t y‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, show d = √(κ / 2) * ((1 - (ρ * ‖σ t y‖ * Real.exp x) ^ 2) *
      Real.exp (-x)) from mul_assoc _ _ _, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      (hD.trans (le_abs_self D)) (norm_nonneg _) (by positivity)
  have h7 : ‖c • σ t y‖ ≤ √(2 * κ) * ρ := by
    have h8 : ρ * ‖σ t y‖ * Real.exp x ≤ 1 :=
      (sq_le_one_iff₀ (by positivity)).1 (sub_nonneg.1 h1)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc c * ‖σ t y‖ = √(2 * κ) * ρ * (ρ * ‖σ t y‖ * Real.exp x) := by ring
      _ ≤ √(2 * κ) * ρ * 1 := by gcongr
      _ = √(2 * κ) * ρ := mul_one _
  have h8 : ‖vortexSpinor κ g ρ σ B t y‖ ≤ √(2 * κ) * ρ + M := by
    rw [h4]
    exact (norm_add_le _ _).trans (add_le_add h7 h6)
  have h9 := (abs_norm_sub_norm_le φ (vortexSpinor κ g ρ σ B t y)).trans h
  have h10 : |‖φ‖ ^ 2 - ‖vortexSpinor κ g ρ σ B t y‖ ^ 2| ≤ 2 * (√(2 * κ) * ρ + M) + 1 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) h9).trans ?_
    linarith [(abs_le.1 h9).2]
  have h11 : ‖d • B t y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h12 : 2 * M + 1 + M ^ 2 ≤ (2 * M + 1 + M ^ 2) * ρ :=
    le_mul_of_one_le_right (by positivity) hρ
  rw [h5] at h10
  rw [size, abs_le] at *
  have h13 := sq_nonneg ‖d • B t y‖
  constructor <;> nlinarith

section Vortex

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) {κ : ℝ} {g : ℂ → ℝ}
  (hg : IsProfile κ g)

include hn hn1 hv hv1 hσ hg

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The change of the vortex in the time. -/
private theorem hasDerivAt_size {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => size g σ ρ s y)
      (2 * ⟪deriv (fun s => σ s y) t, σ t y⟫ * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) ^ 2 *
        (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖))) t := by
  have d1 := (IsSmoothFunctionFamily.differentiableAt hσ.contMDiff y t).hasDerivAt.norm_sq
  have d2 := (IsSmoothFunctionFamily.differentiableAt (u := fun s z => g (ρ * ‖σ s z‖ : ℝ))
    (contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul) y t).hasDerivAt
  have h1 := pathDeriv_profile hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul t y (unit 0)
  rw [pathDeriv_unit_zero, pathDeriv_unit_zero, d1.deriv] at h1
  rw [h1] at d2
  refine (d1.mul (d2.exp.pow 2)).congr_deriv ?_
  rw [real_inner_comm]
  simp only [Pi.pow_apply]
  ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The square of the norm of the vortex is smooth. -/
private theorem isSmoothFunctionFamily_size (ρ : ℝ) : IsSmoothFunctionFamily (size g σ ρ) :=
  (isSmoothFunctionFamily_norm_sq hσ.contMDiff).mul ((Real.contDiff_exp.pow 2).contMDiff.comp
    (contMDiff_profile (ρ := ρ) hg hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul))

/-- The change of the vortex in the time, measured by the clock. -/
private theorem exists_le_integral_clock {C δ : ℝ} (hC : HasRadialBounds g C δ) {f : ℝ → Y → ℝ}
    (hf : IsTestField univ f) (hf0 : ∀ t y, 0 ≤ f t y) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, |x| ≤ 1 / (4 * C) → θ x = 1)
    (hθ2 : ∀ x, 1 / (2 * C) ≤ x → θ x = 0) {p₀ : ℝ × Y} (hp : p₀ ∈ Ω) (h0 : σ p₀.1 p₀.2 = 0)
    (h1 : deriv (fun s => σ s p₀.2) p₀.1 ≠ 0) (hfp : ∀ᶠ q : ℝ × Y in 𝓝 p₀, f q.1 q.2 = 1) :
    ∃ c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → 0 < ρ → c ≤ ∫ p : ℝ × Y, clock f θ σ ρ p.1 p.2 *
      deriv (fun s => size g σ ρ s p.2) p.1 ∂(volume.prod (frameVolume e)) := by
  have hC0 : 0 < C := one_pos.trans_le hC.one_le
  set A := deriv (fun s => σ s p₀.2) p₀.1
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 h1
  have hA : imQ (v p₀.1 p₀.2) * A = A * imQ (direction he u p₀.2) := by
    have h2 := hσ.imQ_mul_derivMap hn hv h0 (unit 0)
    rwa [derivMap_apply, pathDeriv_unit_zero] at h2
  have hW : ∀ᶠ q : ℝ × Y in 𝓝 p₀,
      f q.1 q.2 = 1 ∧ ‖deriv (fun s => σ s q.2) q.1 - A‖ < ‖A‖ / 16 := by
    refine hfp.and ?_
    have h2 : Continuous fun q : ℝ × Y => ‖deriv (fun s => σ s q.2) q.1 - A‖ :=
      ((IsSmoothFunctionFamily.deriv hσ.contMDiff).continuous.sub continuous_const).norm
    refine (h2.tendsto p₀).eventually_lt_const ?_
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨c, r₀, hc, hr₀, hsec⟩ := hσ.exists_le_measure_sector hn hn1 hv hv1 hp h0 hA h1 hW
  set s := 1 / (2 * C) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨(‖A‖ / 16 * s) ^ 2 / (4 * C ^ 2) * (c * s ^ 2), s / r₀, by positivity,
    fun ρ hρ hρ0 => ?_⟩
  have hr : s / ρ ≤ r₀ := (div_le_comm₀ hr₀ hρ0).1 hρ
  have hb := isTestField_clock hσ.contMDiff hf hθ (fun x hx => hθ2 x (le_trans
    ((div_le_one (by positivity)).2 (by linarith [hC.one_le])) hx)) ρ
  have hN := isSmoothFunctionFamily_size hn hn1 hv hv1 hσ hg ρ
  have hint := (hb.bilin (.mul ℝ ℝ) (g := fun t y => deriv (fun s => size g σ ρ s y) t)
    (IsSmoothFunctionFamily.deriv hN)).integrable he
  simp only [ContinuousLinearMap.mul_apply'] at hint
  set F := fun p : ℝ × Y => clock f θ σ ρ p.1 p.2 * deriv (fun s => size g σ ρ s p.2) p.1
  have hF (t : ℝ) (y : Y) : F (t, y) = ρ ^ 4 * (f t y * θ (ρ ^ 2 * ‖σ t y‖ ^ 2) *
      (⟪deriv (fun s => σ s y) t, σ t y⟫ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2 *
        (2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)))) := by
    rw [show F (t, y) = clock f θ σ ρ t y * _ from rfl,
      (hasDerivAt_size hn hn1 hv hv1 hσ hg hρ0 t y).deriv, clock]
    ring
  have hslope (t : ℝ) (y : Y) (h : ρ ^ 2 * ‖σ t y‖ ^ 2 ≤ s) :
      1 ≤ 2 * (1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) := by
    have h2 : |slope g (ρ * ‖σ t y‖)| ≤ C := by
      refine (le_mul_of_one_le_left (abs_nonneg _) ?_).trans (hC.mul_slope_le (ρ * ‖σ t y‖)
        (by positivity))
      exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have h3 : ρ ^ 2 * ‖σ t y‖ ^ 2 * |slope g (ρ * ‖σ t y‖)| ≤ s * C := by gcongr
    have h4 : s * C = 1 / 2 := by
      rw [hs]
      field_simp
    have h5 := neg_abs_le (slope g (ρ * ‖σ t y‖))
    have h6 : 0 ≤ ρ ^ 2 * ‖σ t y‖ ^ 2 := by positivity
    rw [mul_pow]
    nlinarith
  have hF0 (p : ℝ × Y) : 0 ≤ F p := by
    refine (mul_nonneg (pow_pos hρ0 4).le ?_).trans_eq (hF p.1 p.2).symm
    rcases le_total s (ρ ^ 2 * ‖σ p.1 p.2‖ ^ 2) with h2 | h2
    · rw [hθ2 _ h2]
      simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hf0 _ _) (hθ0 _)) (sq_nonneg _))
        (zero_le_one.trans (hslope _ _ h2))
  have hle : {q : ℝ × Y | q ∈ {q : ℝ × Y | f q.1 q.2 = 1 ∧
      ‖deriv (fun s => σ s q.2) q.1 - A‖ < ‖A‖ / 16} ∧ ‖σ q.1 q.2‖ ≤ s / ρ ∧
        ‖A‖ / 8 * (s / ρ) ≤ ⟪σ q.1 q.2, A⟫} ⊆
      {q | ρ ^ 2 * ((‖A‖ / 16 * s) ^ 2 / (4 * C ^ 2)) ≤ F q} := by
    rintro ⟨t, y⟩ ⟨⟨h2, h3⟩, h4, h5⟩
    replace h4 : ρ * ‖σ t y‖ ≤ s := (le_div_iff₀' hρ0).1 h4
    have h6 : s ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [hC.one_le])
    have h7 : ρ ^ 2 * ‖σ t y‖ ^ 2 ≤ s ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h4 2
    have h8 : θ (ρ ^ 2 * ‖σ t y‖ ^ 2) = 1 := by
      refine hθ1 _ ((abs_of_nonneg (by positivity)).trans_le (h7.trans ?_))
      rw [show 1 / (4 * C) = s * (1 / 2) by rw [hs]; field_simp; norm_num, sq]
      gcongr
    have h9 : ‖A‖ / 16 * (s / ρ) ≤ ⟪deriv (fun s => σ s y) t, σ t y⟫ := by
      have h10 := (abs_le.1 (abs_real_inner_le_norm (deriv (fun s => σ s y) t - A) (σ t y))).1
      have h11 : ‖deriv (fun s => σ s y) t - A‖ * ‖σ t y‖ ≤ ‖A‖ / 16 * (s / ρ) :=
        mul_le_mul h3.le ((le_div_iff₀' hρ0).2 h4) (norm_nonneg _) (by positivity)
      rw [inner_sub_left, real_inner_comm (σ t y) A] at h10
      linarith
    have h10 : 1 / (2 * C) ≤ Real.exp (g (ρ * ‖σ t y‖ : ℝ)) := by
      have h11 := hC.exp_neg_le (ρ * ‖σ t y‖) (by positivity)
      rw [Real.exp_neg] at h11
      refine (div_le_comm₀ (Real.exp_pos _) (mul_pos two_pos hC0)).1 ?_
      rw [one_div]
      refine h11.trans ?_
      nlinarith
    have h11 := pow_le_pow_left₀ (by positivity) (mul_le_mul h9 h10 (by positivity)
      ((by positivity : 0 ≤ ‖A‖ / 16 * (s / ρ)).trans h9)) 2
    refine le_of_le_of_eq ?_ (hF t y).symm
    rw [show f t y = 1 from h2, h8, one_mul, one_mul]
    calc ρ ^ 2 * ((‖A‖ / 16 * s) ^ 2 / (4 * C ^ 2)) =
        ρ ^ 4 * ((‖A‖ / 16 * (s / ρ) * (1 / (2 * C))) ^ 2 * 1) := by
          field_simp
          norm_num
      _ ≤ _ := by
        gcongr
        exact hslope t y (h7.trans (by nlinarith))
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF0) hint
    (ρ ^ 2 * ((‖A‖ / 16 * s) ^ 2 / (4 * C ^ 2)))
  have h3 := (ENNReal.ofReal_le_iff_le_toReal (hint.measure_ge_lt_top (by positivity)).ne).1
    ((hsec (s / ρ) (by positivity) hr).trans (measure_mono hle))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2)
  refine le_of_eq ?_
  field_simp

/-- **Clocks at the points of a holomorphic curve**: near a zero of `σ` at which `σ` changes with
the time there is a function that measures the time of the fields near the vortices along the
curve. -/
theorem IsNormalSection.exists_isClock (hκ : 0 < κ) {p₀ : ℝ × Y} (hp : Ω ∈ 𝓝 p₀)
    (h0 : σ p₀.1 p₀.2 = 0) (h1 : deriv (fun s => σ s p₀.2) p₀.1 ≠ 0) :
    ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ b : ℝ → Y → ℝ,
      tsupport (fun p : ℝ × Y => b p.1 p.2) ⊆ Ω ∧ ∀ φ : ℝ → Y → ℍ[ℝ],
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω, ‖φ p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) → IsClock e K ρ φ b := by
  obtain ⟨U, hU, C₁, r₁, hC₁, hr₁, htube⟩ :=
    hσ.exists_measure_tube_le hn hn1 hv hv1 (mem_of_mem_nhds hp) h0
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  have hC0 : 0 < C := one_pos.trans_le hC.one_le
  -- the cut-off functions
  obtain ⟨f, -, hfs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    p₀).mem_iff.1 (inter_mem hU hp)
  have hf : IsTestField univ fun t y => f (t, y) :=
    ⟨f.contMDiff, f.hasCompactSupport, subset_univ _⟩
  let θ : ContDiffBump (0 : ℝ) := ⟨1 / (4 * C), 1 / (2 * C), by positivity, by
    gcongr
    norm_num⟩
  have hθ0 (x : ℝ) (hx : 1 / (2 * C) ≤ x) : θ x = 0 := θ.zero_of_le_dist (by
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (le_trans (by positivity) hx)])
  have hθ0' (x : ℝ) (hx : 1 ≤ x) : θ x = 0 := hθ0 x (le_trans ((div_le_one (by positivity)).2
    (by linarith [hC.one_le])) hx)
  obtain ⟨D₁, hD₁⟩ := θ.hasCompactSupport.deriv.exists_bound_of_continuous
    (θ.contDiff.continuous_deriv (n := ∞) (by simp))
  have hfd : IsTestField univ fun t y => deriv (fun s => f (s, y)) t := by
    simpa only [pathDeriv_unit_zero] using hf.pathDeriv he (unit 0)
  obtain ⟨D₂, hD₂⟩ := hfd.2.1.exists_bound_of_continuous hfd.1.continuous
  obtain ⟨D₃, hD₃⟩ := hσ.exists_norm_le [0]
  obtain ⟨D₄, hD₄⟩ := hσ.exists_norm_le [0, 0]
  obtain ⟨D₅, hD₅⟩ := hσ.exists_norm_le []
  simp only [pathDerivs, pathDeriv_unit_zero] at hD₃ hD₄ hD₅
  obtain ⟨M, hM0, hM⟩ := exists_clock_le hσ.contMDiff hf θ.contDiff (C := max D₃ D₄)
    (D := max D₁ D₂) (fun t y => (hD₃ t y).1.trans (le_max_left _ _))
    (fun t y => (hD₄ t y).1.trans (le_max_right _ _))
    (fun t y => (abs_of_nonneg f.nonneg).trans_le f.le_one)
    (fun x => (abs_of_nonneg θ.nonneg).trans_le θ.le_one)
    (fun x => (hD₁ x).trans (le_max_left _ _)) fun t y => (hD₂ (t, y)).trans (le_max_right _ _)
  obtain ⟨E, hE0, hE⟩ := exists_abs_norm_sq_sub_le (Y := Y) hκ hC D₅
  obtain ⟨c, ρ₁, hc, hint⟩ := exists_le_integral_clock hn hn1 hv hv1 hσ hg hC hf
    (fun _ _ => f.nonneg) θ.contDiff (fun _ => θ.nonneg) (fun x hx => θ.one_of_mem_closedBall (by
      rwa [mem_closedBall_zero_iff])) hθ0 (mem_of_mem_nhds hp) h0 h1 f.eventuallyEq_one
  have hκc : 0 < κ * c := by positivity
  refine ⟨M * √C₁ + M * C₁ + 1 / (κ * c), max 1 (max (1 / r₁) (max ρ₁ (M * C₁ * E / (κ * c)))),
    fun ρ hρ => ⟨clock (fun t y => f (t, y)) θ σ ρ, ?_⟩⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ2, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hb := isTestField_clock hσ.contMDiff hf θ.contDiff hθ0' ρ
  have hSΩ : clockSet (fun t y => f (t, y)) σ ρ ⊆ Ω := fun p hp => (hfs hp.1).2
  refine ⟨hb.2.2.trans hSΩ, fun φ hφ h => ?_⟩
  have hd : IsTestField (clockSet (fun t y => f (t, y)) σ ρ)
      fun t y => deriv (fun s => clock (fun t y => f (t, y)) θ σ ρ s y) t := by
    simpa only [pathDeriv_unit_zero] using hb.pathDeriv he (unit 0)
  have hV : (volume.prod (frameVolume e)) (clockSet (fun t y => f (t, y)) σ ρ) ≤
      ENNReal.ofReal (C₁ * (1 / ρ) ^ 2) := by
    refine (measure_mono fun p hp => ?_).trans (htube (1 / ρ) (by positivity)
      ((one_div_le hρ0 hr₁).2 hρ2))
    refine ⟨(hfs hp.1).1, (le_div_iff₀' hρ0).2 ?_⟩
    exact (sq_le_one_iff₀ (by positivity)).1 (by rw [mul_pow]; exact hp.2)
  obtain ⟨n1, n2⟩ := norms_le hb (M := M * ρ ^ 3) (by positivity) (fun p hp => (hM ρ hρ1 p hp).1)
    (by positivity) hV
  obtain ⟨n3, n4⟩ := norms_le hd (M := M * ρ ^ 4) (by positivity) (fun p hp => (hM ρ hρ1 p hp).2)
    (by positivity) hV
  have hsq : √(C₁ * (1 / ρ) ^ 2) = √C₁ * (1 / ρ) := by
    rw [Real.sqrt_mul hC₁, Real.sqrt_sq (by positivity)]
  rw [hsq] at n1 n3
  have hK1 : M * √C₁ ≤ M * √C₁ + M * C₁ + 1 / (κ * c) := by
    linarith [mul_nonneg hM0 hC₁, one_div_pos.2 hκc]
  have hK2 : M * C₁ ≤ M * √C₁ + M * C₁ + 1 / (κ * c) := by
    linarith [mul_nonneg hM0 (Real.sqrt_nonneg C₁), one_div_pos.2 hκc]
  have hK3 : 1 / (κ * c) ≤ M * √C₁ + M * C₁ + 1 / (κ * c) := by
    linarith [mul_nonneg hM0 (Real.sqrt_nonneg C₁), mul_nonneg hM0 hC₁]
  refine ⟨⟨hb.1, hb.2.1, subset_univ _⟩, n1.trans ?_, n3.trans ?_, n2.trans ?_, n4.trans ?_, ?_⟩
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hK1 (by positivity))
    field_simp
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hK1 (by positivity))
    field_simp
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hK2 hρ0.le)
    field_simp
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hK2 (by positivity))
    field_simp
  · have hN := isSmoothFunctionFamily_size hn hn1 hv hv1 hσ hg ρ
    have h2 := hd.abs_integral_mul_sub_le he (ψ := fun p => ‖φ p.1 p.2‖ ^ 2)
      (χ := fun p => 2 * κ * ρ ^ 4 * size g σ ρ p.1 p.2) (hφ.continuous.norm.pow 2)
      (continuous_const.mul hN.continuous) (M := E * ρ) fun p hp => hE ρ hρ1 σ B p.1 p.2 _
        (by rw [Quaternion.inner_def, re_mul_star_eq_zero (hv1 _ _) (hσ.imQ_mul _ _)
          (hσ.imQ_mul_spinor _ _)]) (hD₅ p.1 p.2).2.2 (h p (hSΩ hp))
    have h3 := (hint ρ hρ3 hρ0).trans_eq (hb.integral_deriv_mul he hN).symm
    simp_rw [mul_left_comm _ (2 * κ * ρ ^ 4)] at h2
    rw [integral_const_mul] at h2
    have h4 := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_right n4 (by positivity)))).2
    have h5 : M * ρ ^ 4 * (C₁ * (1 / ρ) ^ 2) * (E * ρ) ≤ κ * c * ρ ^ 4 := by
      rw [div_le_iff₀' hκc] at hρ4
      calc _ = M * C₁ * E * ρ ^ 3 := by field_simp
        _ ≤ κ * c * ρ * ρ ^ 3 := by gcongr
        _ = κ * c * ρ ^ 4 := by ring
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * κ * ρ ^ 4)
    have h7 : κ * c * ρ ^ 4 ≤ -∫ p : ℝ × Y, deriv (fun s => clock (fun t y => f (t, y)) θ σ ρ s p.2)
        p.1 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) := by linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul hK3 h7 (by positivity)
      ((one_div_pos.2 hκc).le.trans hK3))
    field_simp

end Vortex

end SeibergWitten.VortexSurface
