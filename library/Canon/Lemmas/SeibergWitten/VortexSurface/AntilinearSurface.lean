/-
The part of the linearised Seiberg-Witten equations that is not complex linear, at approximate
solutions along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceModes

/-!
# Approximate solutions along curves with a complex linear equation

If the linearised equation of a holomorphic curve is complex linear, then so are the linearised
Seiberg-Witten equations at thin vortices along the curve, up to terms whose products with
variations are small. This file carries the estimate over to all fields close to the vortices, of
strengths that vary away from the curve, and to a part of the curve.

## Main results

* `SeibergWitten.VortexSurface.abs_integral_le_of_abs_sub_le`: integrals of functions that are near
  each other.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_antilinearTerm_le`: the estimate.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the estimates. -/
private theorem le_of_parts {ρ δ I C₁ C₂ C₅ K M D D' ε n n' u v q N N' : ℝ} (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (hε : ε ≤ C₂ * ρ⁻¹) (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (hn' : 0 ≤ n') (huN : u ≤ N)
    (hvN : v ≤ N') (hI : ρ * I ≤ C₁ * n * n') (hn : n ≤ D * N) (hn'N : n' ≤ D' * N')
    (hqN : ρ * q ≤ C₅ * N') : I + (|M| * (δ + ε) * (u * v) + K * (u * q)) ≤
      (C₁ * D * D' + |M| * (1 + C₂) + K * |C₅|) * (δ + ρ⁻¹) * N * N' := by
  have hN : 0 ≤ N := hu.trans huN
  have hN' : 0 ≤ N' := hv.trans hvN
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  have e1 : I ≤ C₁ * D * D' * ρ⁻¹ * N * N' := by
    have h1 : C₁ * n * n' ≤ C₁ * (D * N) * (D' * N') := by gcongr
    have h2 := (le_div_iff₀' hρ).2 (hI.trans h1)
    exact h2.trans_eq (by ring)
  have e2 : |M| * (δ + ε) * (u * v) ≤ |M| * ((1 + C₂) * (δ + ρ⁻¹)) * (N * N') := by
    gcongr
    linarith [mul_nonneg hC₂ hδ]
  have e3 : K * (u * q) ≤ K * (N * (|C₅| * ρ⁻¹ * N')) := by
    gcongr
    have h2 := (le_div_iff₀' hρ).2 (hqN.trans (mul_le_mul_of_nonneg_right (le_abs_self C₅) hN'))
    exact h2.trans_eq (by ring)
  have e4 : 0 ≤ (C₁ * D * D' + K * |C₅|) * δ * N * N' := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {g : ℂ → ℝ} {μ : ℝ → Y → ℝ}

omit [T2Space Y] in
/-- The anticommuting parts of the spinors of approximate solutions near the curve. -/
private theorem exists_norm_betaPart_sub_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) : ∃ C, 0 ≤ C ∧
    ∀ (ρ δ : ℝ) (φ : ℍ[ℝ]) (p : ℝ × Y), 0 < ρ → p ∈ Ω →
      ‖φ - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ δ →
        ‖betaPart (v p.1 p.2) (direction he u p.2) φ -
          betaPart (v p.1 p.2) (direction he u p.2) (vortexSpinor κ g ρ σ B p.1 p.2)‖ ≤
            δ + C / ρ ^ 2 := by
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C₁, δ₁, h1⟩ := hg.exists_radialBounds hκ
  obtain ⟨C₂, h2⟩ :=
    h.isNormalSection.exists_fieldBounds hn hn1 h.contMDiff h.exists_norm_pathDerivs_le
  obtain ⟨M, hM⟩ := hμσ
  have hC₁ := h1.nonneg
  have hC₂ : 0 ≤ C₂ := zero_le_one.trans h2.one_le
  refine ⟨|M| * (√(κ / 2) * C₁ ^ 2 * C₂), by positivity, fun ρ δ φ ⟨t, y⟩ hρ hp hφ => ?_⟩
  have h3 : betaPart (v t y) (direction he u y) φ -
      betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y) =
        betaPart (v t y) (direction he u y) (φ - √(μ t y) • vortexSpinor κ g ρ σ B t y) +
          (√(μ t y) - 1) • betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y) := by
    simp only [betaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h4 : |√(μ t y) - 1| ≤ |μ t y - 1| := by
    have h5 : 0 ≤ μ t y := hm.le.trans (hμm t y)
    have h6 : μ t y - 1 = (√(μ t y) - 1) * (√(μ t y) + 1) := by
      nlinarith [Real.sq_sqrt h5]
    rw [h6, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left
      (Real.sqrt_nonneg _)).trans (le_abs_self _))
  have h5 : (ρ * ‖σ t y‖) ^ 2 * ((1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) ≤ C₁ ^ 2 := by
    generalize ρ * ‖σ t y‖ = r at hr
    have k1 := h1.one_sub_nonneg r hr
    have k2 := h1.exp_neg_le r hr
    have k3 := (h1.mul_one_sub_le r hr).trans (mul_le_of_le_one_right hC₁ (h1.exp_neg_le_one hr))
    have k4 : r ^ 2 * (1 + r) ≤ (1 + r) ^ 4 := by nlinarith [pow_nonneg hr 3, pow_nonneg hr 4]
    calc _ ≤ r ^ 2 * ((1 - (r * Real.exp (g r)) ^ 2) * (C₁ * (1 + r))) := by gcongr
      _ = C₁ * (r ^ 2 * (1 + r) * (1 - (r * Real.exp (g r)) ^ 2)) := by ring
      _ ≤ C₁ * ((1 + r) ^ 4 * (1 - (r * Real.exp (g r)) ^ 2)) := by gcongr
      _ ≤ C₁ ^ 2 := by
        rw [sq C₁]
        gcongr
  rw [h3]
  refine norm_add_le_of_le ?_ ?_
  · exact (norm_betaPart_le (h.dotProduct_self t y) (hn1 y) _).trans hφ
  · rw [norm_smul, Real.norm_eq_abs, betaPart_vortexSpinor hn1 h.isNormalSection.imQ_mul
      h.isNormalSection.imQ_mul_spinor, norm_smul, mul_assoc (√(κ / 2)),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (h1.one_sub_mul_exp_neg_nonneg hr))]
    have h6 := (h4.trans (hM (t, y) hp)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _))
    have h7 := h1.one_sub_mul_exp_neg_nonneg hr
    rw [le_div_iff₀ (by positivity)]
    generalize (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-g (ρ * ‖σ t y‖ : ℝ)) = X at *
    calc _ ≤ |M| * ‖σ t y‖ ^ 2 * (√(κ / 2) * X * C₂) * ρ ^ 2 := by
          gcongr
          exact h2.norm_spinor_le t y
      _ = |M| * (√(κ / 2) * ((ρ * ‖σ t y‖) ^ 2 * X) * C₂) := by ring
      _ ≤ _ := by gcongr

omit [T2Space Y] [CompactSpace Y] in
/-- A function is cut off near the curve. The function `χ'` is one where the part `χ` near the curve
does not vanish. -/
private theorem exists_cutoff_pair (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {w θ : ℝ → Y → ℝ} (hσ : HasBoundedDerivs e σ) (hw : HasBoundedDerivs e w)
    (hθ : HasBoundedDerivs e θ) (hθw : ∀ t y, θ t y ≠ 0 → 3 ≤ w t y) {a : ℝ} (ha : 0 < a) :
    ∃ χ χ' q : ℝ → Y → ℝ, (HasBoundedDerivs e χ ∧ HasBoundedDerivs e χ' ∧ HasBoundedDerivs e q) ∧
      (tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2} ∧
        tsupport (fun p : ℝ × Y => χ' p.1 p.2) ⊆ {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2}) ∧
      ∀ t y, θ t y = χ t y + q t y ∧ (χ t y ≠ 0 → χ' t y = 1) ∧
        (q t y ≠ 0 → a / 6 ≤ ‖σ t y‖ ∧ 3 ≤ w t y) := by
  have hτ (b : ℝ) (hb : 0 < b) : HasBoundedDerivs e (tubeCutoff σ b) :=
    hσ.comp he (contDiff_smoothTransition_norm hb)
  have hmul {f g : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y * g t y :=
    (hf.prodMk he hg).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
  have ha2 := half_pos ha
  have h1 : HasBoundedDerivs e fun t y => Real.smoothTransition (w t y - 2) :=
    hw.comp he (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have h2 : HasBoundedDerivs e fun t y => 1 - tubeCutoff σ (a / 2) t y :=
    (hτ _ ha2).comp he (contDiff_const.sub contDiff_id)
  have hsupp {b : ℝ} {f : ℝ → Y → ℝ} (hb : 0 < b) (hba : b ≤ a)
      (hf : ∀ t y, f t y ≠ 0 → 2 ≤ w t y) :
      tsupport (fun p : ℝ × Y => tubeCutoff σ b p.1 p.2 * f p.1 p.2) ⊆
        {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2} := by
    refine (closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * a / 3 ∧ 2 ≤ w p.1 p.2})
      (fun p hp => ?_) ((isClosed_le hσ.contMDiff.continuous.norm continuous_const).inter
        (isClosed_le continuous_const hw.contMDiff.continuous))).trans fun p hp =>
          ⟨hp.1.trans_lt (by linarith), hp.2⟩
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hp
    exact ⟨not_lt.1 fun h5 => h2 (tubeCutoff_eq_zero hb (by linarith)), hf _ _ h3⟩
  refine ⟨fun t y => tubeCutoff σ (a / 2) t y * θ t y,
    fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2),
    fun t y => (1 - tubeCutoff σ (a / 2) t y) * θ t y,
    ⟨hmul (hτ _ ha2) hθ, hmul (hτ a ha) h1, hmul h2 hθ⟩,
    ⟨hsupp (f := θ) ha2 (half_le_self ha.le) fun t y h0 => by linarith [hθw t y h0],
      hsupp (f := fun t y => Real.smoothTransition (w t y - 2)) ha le_rfl fun t y h0 =>
        not_lt.1 fun h5 => h0 (Real.smoothTransition.zero_of_nonpos (by linarith))⟩,
    fun t y => ⟨by ring, fun h0 => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h0
    have h4 : ‖σ t y‖ < 2 * (a / 2) / 3 := not_le.1 fun h => h2 (tubeCutoff_eq_zero ha2 h)
    have h5 := hθw t y h3
    beta_reduce
    rw [tubeCutoff_eq_one ha (by linarith), Real.smoothTransition.one_of_one_le (by linarith),
      one_mul]
  · obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h0
    refine ⟨not_lt.1 fun h5 => h2 ?_, hθw t y h3⟩
    rw [tubeCutoff_eq_one ha2 (by linarith), sub_self]

variable [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- Integrals of functions that are near each other. -/
theorem abs_integral_le_of_abs_sub_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f f' : ℝ × Y → ℝ}
    {U V U' V' : ℝ → Y → SpinorPair} (hU : IsCompactPath U) (hV : IsCompactPath V)
    (hU' : IsCompactPath U') (hV' : IsCompactPath V')
    (hf : Integrable f (volume.prod (frameVolume e)))
    (hf' : Integrable f' (volume.prod (frameVolume e))) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (h : ∀ p : ℝ × Y, |f p - f' p| ≤
      ε * (‖U p.1 p.2‖ * ‖V p.1 p.2‖) + K * (‖U' p.1 p.2‖ * ‖V' p.1 p.2‖)) :
    |∫ p, f p ∂(volume.prod (frameVolume e))| ≤ |∫ p, f' p ∂(volume.prod (frameVolume e))| +
      (ε * (pathMean e U * pathMean e V) + K * (pathMean e U' * pathMean e V')) := by
  have h1 := (hU.integrable_norm_mul_norm he hV).const_mul ε
  have h2 := (hU'.integrable_norm_mul_norm he hV').const_mul K
  have h3 := abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun p => abs_nonneg (f p - f' p)) (h1.add h2) (.of_forall h))
  rw [integral_sub hf hf', integral_add' h1 h2, integral_const_mul, integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left (hU.integral_norm_mul_norm_le he hV) hε
  have h5 := mul_le_mul_of_nonneg_left (hU'.integral_norm_mul_norm_le he hV') hK
  have h6 := abs_sub_abs_le_abs_sub (∫ p, f p ∂(volume.prod (frameVolume e)))
    (∫ p, f' p ∂(volume.prod (frameVolume e)))
  linarith

/-- The linearised equations at the explicit fields, on variations cut off near the curve. -/
private theorem exists_cutoff_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) {w : ℝ → Y → ℝ}
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) :
    ∃ a > 0, a ≤ d ∧ ∀ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ →
      tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2} →
      ∃ C, 0 ≤ C ∧ ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 →
        1 ≤ a * ρ →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ Ω,
          ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
            ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ 1) →
        IsTestField univ V →
          IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) (fun t y => χ t y • V t y) ∧
          pathMean e (fun t y => χ t y • V t y) +
            pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
              fun t y => χ t y • V t y) ≤
            C * (pathMean e V + pathMean e (pathHessian he u s A φ V)) := by
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd0 := h.isRetraction.pos
  obtain ⟨A₀, hA₀'⟩ := h.exists_abs_sub_foot_le hσ hw
  have hσ₁ : IsNormalSection he u v {p | 1 ≤ w p.1 p.2} σ P B :=
    h.isNormalSection.mono fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)
  obtain ⟨C₄, hC₄, h4⟩ := hσ₁.exists_pathMean_sub_le h.contMDiff_field h.field_ne_zero hv
    h.dotProduct_self hg hκ hμ hm hμm (h.exists_abs_pathDeriv_le hσ hμ hw hwΩ hμσ)
  obtain ⟨a, ha, had, haA, haC⟩ : ∃ a > 0, a ≤ d ∧ |A₀| * a ≤ 1 ∧ C₄ * a ≤ 1 := by
    refine ⟨min d (1 / (|A₀| + C₄)), by positivity, min_le_left _ _, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg A₀)).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_add_of_nonneg_right hC₄.le
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₄.le).trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_add_of_nonneg_left (abs_nonneg A₀)
  refine ⟨a, ha, had, fun χ hχ hχs => ?_⟩
  obtain ⟨G, hG⟩ := hχ.exists_norm_pathGradient_le
  obtain ⟨M, hM⟩ := hχ.exists_norm_le []
  refine ⟨|M| + (C₄ * (a + 1) * |M| + (1 + C₄ * a) * (|M| + |G|)), by positivity,
    fun s ρ A φ V hs hρ hA hφ hAφ hV => ?_⟩
  have hρ0 : 0 < ρ := pos_of_mul_pos_right (zero_lt_one.trans_le hρ) ha.le
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection.contMDiff h.isNormalSection.contMDiff_form
    h.isNormalSection.contMDiff_spinor h.isNormalSection.imQ_mul
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ (pathHessian he u s A φ W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ s
  have hL₀ {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ
      (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA₀ hφ₀ s
  have hχV : IsTestField univ fun t y => χ t y • V t y :=
    hV.smul_of_tsupport hχ.contMDiff (subset_univ _)
  refine ⟨hV.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp hpd => ?_), ?_⟩
  · have h6 := le_of_abs_le (hA₀' p.1 p.2 hpd)
    have h7 := mul_le_mul (le_abs_self A₀) hp.1.le (norm_nonneg _) (abs_nonneg A₀)
    show 1 ≤ w (foot p).1 (foot p).2
    linarith [hp.2]
  have e4 := h4 s a ρ 1 A φ _ hs haC hρ ha zero_le_one hA hφ
    (fun p hp _ => hAφ p (hwΩ _ _ (zero_lt_one.trans_le hp)))
    (hV.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp => ⟨one_le_two.trans hp.2, hp.1⟩))
  have hle (t : ℝ) (y : Y) (W : SpinorPair) : ‖χ t y • W‖ ≤ |M| * ‖W‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM t y).trans (le_abs_self M)) (norm_nonneg W)
  have hv' : pathMean e (fun t y => χ t y • V t y) ≤ |M| * pathMean e V :=
    pathMean_le_mul he (abs_nonneg M) hV fun t y => hle t y _
  have hz := (hL hV).pathMean_le_add he hV (F := pathHessian he u s A φ fun t y => χ t y • V t y)
    (abs_nonneg M) (abs_nonneg G) fun t y => by
      rw [pathHessian_smul (hχ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
        (hV.1.mdifferentiableAt (x := (t, y)) (by simp))]
      refine (norm_add_le _ _).trans (add_le_add (hle t y _) ?_)
      rw [norm_pathSymbol hs]
      exact mul_le_mul_of_nonneg_right ((hG t y).trans (le_abs_self G)) (norm_nonneg _)
  have hD := (hL hχV).pathMean_le_add he ((hL₀ hχV).sub (hL hχV))
    (F := pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      fun t y => χ t y • V t y) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _
  simp only [one_mul] at hD
  have hv0 := pathMean_nonneg (e := e) V
  have hl0 := pathMean_nonneg (e := e) (pathHessian he u s A φ V)
  generalize pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
    fun t y => χ t y • V t y) = z₀ at *
  generalize pathMean e (pathHessian he u s A φ fun t y => χ t y • V t y) = z at *
  generalize pathMean e (fun t y => χ t y • V t y) = y₀ at *
  generalize pathMean e V = v₀ at *
  generalize pathMean e (pathHessian he u s A φ V) = l at *
  have k1 : z ≤ (|M| + |G|) * (v₀ + l) := by
    linarith [mul_nonneg (abs_nonneg G) hl0, mul_nonneg (abs_nonneg M) hv0]
  have k3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ 1 + C₄ * a)
  have k4 := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ C₄ * (a + 1))
  have k5 : 0 ≤ (|M| + C₄ * (a + 1) * |M|) * l := by positivity
  linarith

/-- **The terms that are not complex linear, at approximate solutions**: their products with
variations are small where the linearised equation of the curve is complex linear. -/
theorem IsCurveSetting.exists_abs_integral_antilinearTerm_le
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    {w θ : ℝ → Y → ℝ} (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hB : ∀ t y, 1 ≤ w t y → σ t y = 0 → B t y = 0) (hθ : HasBoundedDerivs e θ)
    (hθw : ∀ t y, θ t y ≠ 0 → 3 ≤ w t y) :
    ∃ C ρ₀ : ℝ, ∀ (ρ δ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → 0 ≤ δ →
      δ ≤ 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ 1 ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ δ) →
      IsTestField univ U → IsTestField univ V →
        |∫ p : ℝ × Y, θ p.1 p.2 * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, V p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤
          C * (δ + ρ⁻¹) * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) *
            (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  have hd0 := h.isRetraction.pos
  have hs := h.isNormalSection.hasBoundedDerivs.1
  obtain ⟨a, ha, had, hcut⟩ := exists_cutoff_le h hσ hg hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨χ, χ', q, ⟨hχ, hχ', hq⟩, ⟨hχs, hχ's⟩, hχq⟩ := exists_cutoff_pair he hs hw hθ hθw ha
  obtain ⟨D, hD, hcU⟩ := hcut χ hχ hχs
  obtain ⟨D', hD', hcV⟩ := hcut χ' hχ' hχ's
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := VortexSurface.exists_abs_integral_antilinearTerm_le h.contMDiff_field
    h.field_ne_zero h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
    (h.isNormalSection_curveRegion hσ hw hwΩ) h.isRetraction h.exists_norm_le
    (fun p q hp hq hpq h5 _ => hpq ▸ h5 hp) hg hκ fun t y hp h0 => by
      have h2 := hp (show ‖σ t y‖ < d by rwa [h0, norm_zero])
      rw [h.isRetraction.eq_self (t, y) h0] at h2
      exact hB t y h2 h0
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_betaPart_sub_le h hg hκ hm hμm hμσ
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_antilinearTerm_le (he := he) h.contMDiff_field h.field_ne_zero
    h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_betaPart_vortexSpinor_le h.contMDiff
    h.exists_norm_pathDerivs_le h.isNormalSection hg hκ hn hn1
  obtain ⟨C₅, ρ₅, h5⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hg hκ hμ hm hμm (by positivity : 0 < a / 6) hq
    fun t y h => ((hχq t y).2.2 h).1
  obtain ⟨M, hM⟩ := hχ.exists_norm_le []
  refine ⟨C₁ * D * D' + |M| * (1 + C₂) + (C₃ + (1 + C₂ + C₄)) * |C₅|,
    max (max 1 (1 / a)) (max ρ₁ ρ₅), fun ρ δ A φ U V hρ hδ0 hδ hA hφ hAφ hU hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρa⟩, r1, r5⟩ := hρ
  rw [div_le_iff₀' ha] at hρa
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hAφ' (p : ℝ × Y) (hp : p ∈ Ω) := (hAφ p hp).imp_right fun h => h.trans hδ
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection.contMDiff h.isNormalSection.contMDiff_form
    h.isNormalSection.contMDiff_spinor h.isNormalSection.imQ_mul
  obtain ⟨hχU, e1⟩ := hcU (-1) ρ A φ U (.inr rfl) hρa hA hφ hAφ' hU
  obtain ⟨hχV, e2⟩ := hcV 1 ρ A φ V (.inl rfl) hρa hA hφ hAφ' hV
  have e3 := h1 ρ _ _ r1 hχU hχV
  have e5 := h5 1 ρ A φ V (.inl rfl) r5 hA hφ (fun t y h => hAφ' _ (hwΩ _ _ (by
    linarith [((hχq t y).2.2 h).2]))) hV
  have hE := isCompactPath_antilinearTerm (he := he) h.contMDiff_field h.field_ne_zero h.contMDiff
    hA hφ hU (-1)
  have hE₀ := isCompactPath_antilinearTerm (he := he) h.contMDiff_field h.field_ne_zero h.contMDiff
    hA₀ hφ₀ (hU.smul_of_tsupport hχ.contMDiff (subset_univ _)) (-1)
  have hqV : IsTestField univ fun t y => q t y • V t y :=
    hV.smul_of_tsupport hq.contMDiff (subset_univ _)
  have hθE : IsCompactPath fun t y => θ t y • antilinearTerm he u v (-1) A φ U t y :=
    hE.of_eq_zero (hθ.contMDiff.continuous.smul hE.1) fun t y h => by rw [h, smul_zero]
  have i1 := hθE.integrable_inner he hV.isCompactPath
  simp only [real_inner_smul_left] at i1
  have hε : C₂ / ρ ^ 2 ≤ C₂ * ρ⁻¹ := by
    rw [div_eq_mul_inv]
    gcongr
    exact le_self_pow₀ hρ1 two_ne_zero
  refine (abs_integral_le_of_abs_sub_le he hU.isCompactPath hV.isCompactPath hU.isCompactPath
    hqV.isCompactPath i1 (hE₀.integrable_inner he hχV.isCompactPath) (ε := |M| * (δ + C₂ / ρ ^ 2))
    (K := C₃ + (1 + C₂ + C₄)) (by positivity) (by positivity) fun ⟨t, y⟩ => ?_).trans ?_
  · have hUd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
        (fun p : ℝ × Y => U p.1 p.2) (t, y) := hU.1.mdifferentiableAt (by simp)
    have hχUd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair)
        (fun p : ℝ × Y => χ p.1 p.2 • U p.1 p.2) (t, y) := hχU.1.mdifferentiableAt (by simp)
    have k1 := antilinearTerm_eq (he := he) h.contMDiff h.dotProduct_self h.contMDiff_field
      h.field_ne_zero (-1) A φ hUd
    have k2 := antilinearTerm_eq (he := he) h.contMDiff h.dotProduct_self h.contMDiff_field
      h.field_ne_zero (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
        (V := fun t y => χ t y • U t y) hχUd
    have k3 := h3 (-1) A φ U t y (by simp) hUd
    obtain ⟨k4, k5, k6⟩ := hχq t y
    obtain ⟨X, hX⟩ : ∃ X : SpinorPair, X = massTerm ((betaPart (v t y) (direction he u y) (φ t y) -
      betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y)) * imQ (direction he u y))
        (U t y) := ⟨_, rfl⟩
    have k7 : ⟪antilinearTerm he u v (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
        (fun t y => χ t y • U t y) t y, χ' t y • V t y⟫ =
          χ t y * ⟪antilinearTerm he u v (-1) A φ U t y - X, V t y⟫ := by
      rw [k2, hX, sub_mul, map_sub, sub_apply, k1, add_sub_assoc, sub_sub_cancel, map_smul,
        map_smul, ← smul_add, real_inner_smul_left, real_inner_smul_right]
      by_cases h0 : χ t y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [k5 h0, one_mul]
    have k8 : θ t y * ⟪antilinearTerm he u v (-1) A φ U t y, V t y⟫ -
        ⟪antilinearTerm he u v (-1) (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
          (fun t y => χ t y • U t y) t y, χ' t y • V t y⟫ =
        χ t y * ⟪X, V t y⟫ + ⟪antilinearTerm he u v (-1) A φ U t y, q t y • V t y⟫ := by
      rw [k7, k4, inner_sub_left, real_inner_smul_right]
      ring
    refine (congrArg abs k8).trans_le ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · by_cases h0 : χ t y = 0
      · rw [h0, zero_mul, abs_zero]
        positivity
      · have k9 : (t, y) ∈ Ω := hwΩ t y (by
          linarith [(hχs (subset_tsupport _ (Function.mem_support.2 h0) :
            (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2)).2])
        have k10 := h2 ρ δ (φ t y) (t, y) hρ0 k9 (hAφ _ k9).2
        have k11 : ‖X‖ ≤ (δ + C₂ / ρ ^ 2) * ‖U t y‖ := by
          rw [hX, norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one]
          exact mul_le_mul_of_nonneg_right k10 (norm_nonneg _)
        have k12 := mul_le_mul ((hM t y).trans (le_abs_self M)) ((abs_real_inner_le_norm X _).trans
          (mul_le_mul_of_nonneg_right k11 (norm_nonneg (V t y)))) (abs_nonneg _) (abs_nonneg M)
        rw [abs_mul]
        exact k12.trans_eq (by ring)
    · by_cases h0 : q t y = 0
      · rw [h0, zero_smul, inner_zero_right, abs_zero, norm_zero, mul_zero, mul_zero]
      · have k9 : (t, y) ∈ Ω := hwΩ t y (by linarith [(k6 h0).2])
        have k10 := h2 ρ δ (φ t y) (t, y) hρ0 k9 (hAφ _ k9).2
        have k11 := norm_sub_norm_le (betaPart (v t y) (direction he u y) (φ t y))
          (betaPart (v t y) (direction he u y) (vortexSpinor κ g ρ σ B t y))
        have k12 := h4 ρ t y hρ0.le
        refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (k3.trans
          (mul_le_mul_of_nonneg_right (add_le_add_right (?_ : _ ≤ 1 + C₂ + C₄) C₃)
            (norm_nonneg _))) (norm_nonneg _))).trans_eq (mul_assoc _ _ _)
        have k13 : C₂ * ρ⁻¹ ≤ C₂ := mul_le_of_le_one_right hC₂ (inv_le_one_of_one_le₀ hρ1)
        linarith
  · have hU0 := pathMean_nonneg (e := e) U
    have hV0 := pathMean_nonneg (e := e) V
    have hLU0 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
    have hLV0 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
    exact le_of_parts hρ0 hδ0 hC₁ hC₂ (by positivity) hD hD' hε hU0 hV0 (pathMean_nonneg _)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)) (le_add_of_nonneg_right hLU0)
      (le_add_of_nonneg_right hLV0) e3 e1 e2 e5

end SeibergWitten.VortexSurface
