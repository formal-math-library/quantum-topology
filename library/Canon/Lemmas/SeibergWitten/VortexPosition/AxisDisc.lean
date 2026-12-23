/-
Discs across a holomorphic curve in coordinates along it.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxStructures
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Semicontinuity
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# Discs across a holomorphic curve

In coordinates along a holomorphic curve the curve is a holomorphic disc. Where the direction of
time is not tangent to the curve, it spans a disc across the curve together with another vector.

## Main results

* `SeibergWitten.VortexPosition.IsAxisChart.isHolomorphicMap`: the curve is a holomorphic disc.
* `SeibergWitten.VortexPosition.IsAxisChart.exists_disc`: discs that contain the direction of time.
* `SeibergWitten.VortexPosition.IsAxisChart.eventually_currentWeight_eq_one`: currents near a simple
  point.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (IsReebFrame leftMul)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {x₁ : ℂ}

/-- The direction of time is the quaternion `1`. -/
theorem boxQuaternion_eq_ofReal {p x : ℂ × ℂ} {s : ℝ} (h : boxDeriv Ψ p x = (s, 0)) :
    boxQuaternion he Ψ p x = s := by
  have h1 : boxComponent he Ψ p none x = s := congrArg Prod.fst h
  have h2 (k : Fin 3) : boxComponent he Ψ p (some k) x = 0 :=
    (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (he.toBasisAt (mem_univ (Ψ p).2)).equivFun w.2 k) h).trans
        (congrFun (map_zero (he.toBasisAt (mem_univ (Ψ p).2)).equivFun) k)
  rw [boxQuaternion, Fintype.sum_option]
  simp [h1, h2, pathUnit, Algebra.smul_def]

/-- The surface is a holomorphic disc in coordinates along it. -/
theorem IsAxisChart.isHolomorphicMap {Z : Set (ℝ × Y)} (hΨ : IsAxisChart he v K Z Ψ J) :
    IsHolomorphicMap (leftMul he v) (ball 0 2) fun ζ => Ψ (ζ, 0) := by
  have h1 (ζ : ℂ) : fderiv ℝ (fun ζ : ℂ => (ζ, (0 : ℂ))) ζ = .inl ℝ ℂ ℂ :=
    (ContinuousLinearMap.inl ℝ ℂ ℂ).fderiv
  refine hΨ.isBox.isHolomorphicMap (F := fun ζ => (ζ, 0)) isOpen_ball
    hΨ.isAlongAxis.isNearlyStandard.apply_apply isOpen_ball
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun ζ hζ => ?_) fun ζ hζ => ?_
  · simpa using hζ
  · rw [h1, hΨ.isAlongAxis.apply_eq ζ (mem_ball_zero_iff.1 hζ)]
    simp

/-- **A disc** spanned by the direction of time and a vector across a surface. -/
theorem IsAxisChart.exists_disc {Z : Set (ℝ × Y)} (hα : IsReebFrame o he α v)
    (hΨ : IsAxisChart he v K Z Ψ J)
    (hx₁ : ∀ (s t : ℝ) (c : ℂ), boxQuaternion he Ψ 0 (c, t * x₁) = s → s = 0 ∧ t = 0) :
    ∃ D : ℂ → ℝ × Y, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = Ψ 0 ∧
      intersectionSign α (fun ζ => Ψ (ζ, 0)) D 0 0 ≠ 0 ∧
      ∀ ζ, ∃ t : ℝ, |t| ≤ ‖ζ‖ ∧ D ζ = raise ζ.re (Ψ (0, t * x₁)) := by
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hR : 0 < ‖x₁‖ + 1 := by positivity
  obtain ⟨R, hR1⟩ : ∃ R : ℝ, R = (‖x₁‖ + 1)⁻¹ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR1 ▸ inv_pos.2 hR
  have hR2 : R * ‖x₁‖ < 1 := by
    rw [hR1, inv_mul_lt_iff₀ hR]
    linarith
  have hR3 : R ≤ 1 := by
    rw [hR1]
    exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg x₁])
  let g (ζ : ℂ) : ℂ × ℂ := (0, (R * Real.sin ζ.im : ℝ) * x₁)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.prodMk ((ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.contDiff_sin.comp imCLM.contDiff))).mul contDiff_const)
  have hgb (ζ : ℂ) : g ζ ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul,
      norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hR0]
    nlinarith [Real.abs_sin_le_one ζ.im, norm_nonneg x₁, abs_nonneg (Real.sin ζ.im),
      mul_nonneg hR0.le (norm_nonneg x₁)]
  have hg0 : g 0 = 0 := by simp [g]
  have hg' : HasFDerivAt g ((0 : ℂ →L[ℝ] ℂ).prod (imCLM.smulRight ((R : ℂ) * x₁))) 0 := by
    have h1 := (((Real.hasDerivAt_sin (0 : ℂ).im).const_mul R).hasFDerivAt.comp (0 : ℂ)
      imCLM.hasFDerivAt)
    have h2 := (ofRealCLM.hasFDerivAt.comp (0 : ℂ) h1).mul_const x₁
    refine ((hasFDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk h2).congr_fderiv
      (ContinuousLinearMap.ext fun w => Prod.ext (by simp) ?_)
    simp
    ring
  let D₀ (ζ : ℂ) : ℝ × Y := Ψ (g ζ)
  have hD₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D₀ :=
    contMDiffOn_univ.1 (hΨ.isBox.contMDiffOn.comp hg.contMDiff.contMDiffOn fun ζ _ => hgb ζ)
  let D (ζ : ℂ) : ℝ × Y := raise ζ.re (D₀ ζ)
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D :=
    ((contMDiff_fst.comp hD₀).add reCLM.contDiff.contMDiff).prodMk (contMDiff_snd.comp hD₀)
  obtain ⟨L, hL⟩ := hΨ.isBox.exists_equiv h0
  let a : ℂ × ℂ := L.symm (1, 0)
  have ha : boxDeriv Ψ 0 a = (1, 0) := by
    rw [← hL]
    exact L.apply_symm_apply _
  let A : ℂ →L[ℝ] ℂ × ℂ := reCLM.smulRight a +
    (0 : ℂ →L[ℝ] ℂ).prod (imCLM.smulRight ((R : ℂ) * x₁))
  have hDA (w : ℂ) : pairDeriv D 0 w = boxDeriv Ψ 0 (A w) := by
    have h1 := hΨ.isBox.pairDeriv_eq (g := g) (z := 0) (D := D₀)
      (isOpen_ball.mem_nhds (hgb 0)) hg' .rfl w
    have h2 : pairDeriv D 0 w = pairDeriv D₀ 0 w + (w.re, 0) := by
      refine Prod.ext ?_ (add_zero _).symm
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun ζ => (D₀ ζ).1) 0 :=
        (hD₀.mdifferentiable (by simp) 0).fst
      have h4 := (h3.differentiableAt.hasFDerivAt.add reCLM.hasFDerivAt).fderiv
      exact (DFunLike.congr_fun (mfderiv_eq_fderiv.trans h4) w).trans
        (congrArg (· + w.re) (DFunLike.congr_fun mfderiv_eq_fderiv.symm w))
    rw [h2, h1, hg0]
    change _ = boxDeriv Ψ 0 (w.re • a + _)
    rw [map_add, map_smul, ha, add_comm]
    simp
  refine ⟨D, hD, ?_, ?_, fun ζ => ⟨R * Real.sin ζ.im, ?_, rfl⟩⟩
  · simp [D, D₀, hg0, raise]
  · have hx0 : x₁ ≠ 0 := fun h => one_ne_zero (hx₁ 0 1 0 (by simp [h, Prod.mk_zero_zero])).2
    have h1 : J 0 (0, 1) = (0, I) := by
      have h2 := hΨ.isAlongAxis.apply_eq 0 (by simp) (0, 1)
      simpa [Prod.mk_zero_zero] using h2
    have h2 (w : ℂ) : pairDeriv (fun ζ => Ψ (ζ, 0)) 0 w = boxDeriv Ψ 0 (w, 0) := by
      have h2 := hΨ.isBox.pairDeriv_eq (g := fun ζ => (ζ, 0)) (z := 0)
        (isOpen_ball.mem_nhds (by simp)) (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt .rfl w
      simpa [Prod.mk_zero_zero] using h2
    rw [hΨ.isBox.intersectionSign_eq (φ := fun ζ => Ψ (ζ, 0)) (w := 0) (isTamedStructure_leftMul hα)
      h0 rfl one_ne_zero (fun w => ⟨by rw [h2, one_mul],
        hΨ.isHolomorphicMap.2 0 (mem_ball_self two_pos) w⟩) hDA (by simp [h1])]
    have h3 : A 1 = a := by simp [A, Prod.mk_zero_zero]
    have h4 : A I = (0, R * x₁) := by simp [A]
    have h5 : ∀ s : SignType, (s : ℤ) = 0 → s = 0 := by decide
    rw [h3, h4]
    intro h6
    replace h5 := sign_eq_zero_iff.1 (h5 _ h6)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, a.2 = t * x₁ := by
      refine ⟨(a.2 / x₁).re, ?_⟩
      rw [← div_eq_iff hx0]
      refine Complex.ext rfl ?_
      rw [div_im, ofReal_im]
      simp only [re_ofReal_mul, im_ofReal_mul] at h5
      have h6 : a.2.im * x₁.re = a.2.re * x₁.im := mul_left_cancel₀ hR0.ne' (by linarith)
      rw [h6, sub_self]
    refine one_ne_zero (hx₁ 1 t a.1 ?_).1
    rw [← ht]
    exact boxQuaternion_eq_ofReal ha
  · rw [abs_mul, abs_of_pos hR0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hR3).trans ?_
    exact Real.abs_sin_le_abs.trans (abs_im_le_norm ζ)

/-- Near a simple point a current is one surface with multiplicity one. -/
theorem IsAxisChart.eventually_currentWeight_eq_one [T2Space Y] {p m : Set Y →₀ ℕ}
    {𝒞 : Set (ℝ × Y) →₀ ℕ} (hα : IsReebFrame o he α v)
    (h : IsTamedCurrent α (leftMul he v) p m 𝒞) (hΨ : IsAxisChart he v K (simplePart 𝒞) Ψ J)
    {U : Set ℂ} (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (Ψ 0), currentWeight 𝒞 q ≠ 0 →
      currentWeight 𝒞 q = 1 ∧ ∃ ζ ∈ U, Ψ (ζ, 0) = q := by
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have h1 : currentWeight 𝒞 (Ψ 0) = 1 := (hΨ.mem_iff 0 h0).2 rfl
  have h2 := h.eventually_currentWeight_le hα.isContactForm (Ψ 0)
  rw [← hΨ.isBox.map_nhds isOpen_ball h0, eventually_map] at h2 ⊢
  filter_upwards [h2, isOpen_ball.mem_nhds h0, continuous_fst.continuousAt.preimage_mem_nhds hU]
    with q h2 hq hqU hq0
  have h3 : currentWeight 𝒞 (Ψ q) = 1 := by omega
  exact ⟨h3, q.1, hqU, by rw [← (hΨ.mem_iff q hq).1 h3]⟩

end SeibergWitten.VortexPosition
