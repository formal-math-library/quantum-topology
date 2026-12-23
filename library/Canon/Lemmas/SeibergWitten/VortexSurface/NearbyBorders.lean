/-
Deformed equations at paths of pairs that are near each other up to gauge transformations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderedOnto

/-!
# Deformed equations at nearby paths

Two paths of pairs are near each other after gauge transformations that depend on the time. We make
the gauge transformation constant. Then the deformed linearised Seiberg-Witten equations at the
second path can still be solved up to small errors, with twice the constant.

## Main results

* `SeibergWitten.VortexSurface.exists_eq_mul_exp`: a path of gauge transformations up to phases.
* `SeibergWitten.VortexSurface.IsBorderedOnto.near`: equations at a path nearby.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The derivative of a path in the unit circle. -/
private theorem eq_smul_of_norm_eq_one {f : ℝ → ℂ} (h1 : ∀ t, ‖f t‖ = 1) {t : ℝ} {c : ℂ}
    (h : HasDerivAt f c t) : c = ⟪f t * -Complex.I, c⟫ • (f t * -Complex.I) := by
  have h2 : ⟪f t, c⟫ = 0 := by
    have h3 := h.norm_sq
    simp only [h1] at h3
    linarith [h3.unique (hasDerivAt_const t _)]
  have h5 : Complex.normSq (f t) = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  rw [Complex.normSq_apply] at h5
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, map_mul, map_neg,
    Complex.conj_I, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at *
  refine Complex.ext ?_ ?_ <;> simp
  · linear_combination (-c.re) * h5 + (f t).re * h2
  · linear_combination (-c.im) * h5 + (f t).im * h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Smooth phases undo the change of a path of functions with values in the unit circle. -/
theorem exists_eq_mul_exp {g : ℝ → Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2)
    (h1 : ∀ t y, ‖g t y‖ = 1) : ∃ γ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => γ p.1 p.2) ∧
      (∀ t y, g 0 y = g t y * Complex.exp (γ t y * Complex.I)) ∧
        ∀ t y, |deriv (fun s => γ s y) t| ≤ ‖deriv (fun s => g s y) t‖ := by
  have hd := IsSmoothFunctionFamily.deriv hg
  let f (t : ℝ) (y : Y) : ℝ := ⟪g t y * -Complex.I, deriv (fun s => g s y) t⟫
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2 :=
    contMDiff_bilin (innerSL ℝ)
      (((ContinuousLinearMap.mul ℝ ℂ).flip (-Complex.I)).contMDiff.comp hg) hd
  let γ (t : ℝ) (y : Y) : ℝ := t * ∫ s in (0 : ℝ)..1, f (t * s) y
  have hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2 :=
    contMDiff_fst.mul (contMDiff_integral_scaled hf)
  have hγt (t : ℝ) (y : Y) : HasDerivAt (fun t => γ t y) (f t y) t := by
    have h1 : Continuous fun s => f s y :=
      hf.continuous.comp (continuous_id.prodMk continuous_const)
    refine (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
      (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
    simpa [γ] using intervalIntegral.smul_integral_comp_mul_left (f := fun s => f s y) (a := 0)
      (b := 1) (c := t)
  have hgt (t : ℝ) (y : Y) : HasDerivAt (fun t => g t y) (f t y • (g t y * -Complex.I)) t := by
    have h2 := (IsSmoothFunctionFamily.differentiableAt hg y t).hasDerivAt
    exact h2.congr_deriv (eq_smul_of_norm_eq_one (fun t => h1 t y) h2)
  refine ⟨γ, hγ, fun t y => ?_, fun t y => ?_⟩
  · have h2 (t : ℝ) : HasDerivAt (fun t => g t y * Complex.exp (γ t y * Complex.I)) 0 t := by
      have h3 := (hgt t y).mul (((hγt t y).ofReal_comp.mul_const Complex.I).cexp)
      refine h3.congr_deriv ?_
      simp only [Complex.real_smul]
      ring
    have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
      (fun t => (h2 t).deriv) 0 t
    have h4 : γ 0 y = 0 := zero_mul _
    simpa only [h4, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using h3
  · rw [(hγt t y).deriv]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, h1, norm_neg, Complex.norm_I, one_mul, one_mul]

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Pairs after gauge transformations which differ by a phase. -/
theorem gaugeField_mul_exp (hu0 : ∀ y, u y ≠ 0) {g g' : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ y, g' y = g y * Complex.exp (f y * Complex.I)) (x : MonopoleFloer.Field Y) (y : Y) :
    (∀ k, (gaugeField he u g' x).1 y k = (gaugeField he u g x).1 y k - 2 * frameDeriv e k f y) ∧
      (gaugeField he u g' x).2 y = spinorSMul (direction he u y)
        (Complex.exp (f y * Complex.I)) ((gaugeField he u g x).2 y) := by
  have h1 : (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  obtain rfl : g' = fun y => g y * Complex.exp (f y * Complex.I) := funext h
  rw [← gaugeField_gaugeField hu0 h1 hg]
  refine ⟨fun k => ?_, rfl⟩
  have h3 : ((Complex.exp (f y * Complex.I))⁻¹ *
      frameDeriv e k (fun y => Complex.exp (f y * Complex.I)) y).im = frameDeriv e k f y := by
    rw [frameDeriv_expI (hf.mdifferentiableAt (by simp)), Complex.real_smul, mul_left_comm,
      mul_left_comm _ Complex.I, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    simp
  exact congrArg (fun c : ℝ => (gaugeField he u g x).1 y k - 2 * c) h3

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Equations at a path nearby** can be solved, too, with twice the constant. -/
theorem IsBorderedOnto.near
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    {r δ K ε : ℝ} {z z' : ℝ → MonopoleFloer.Field Y} {φ₀ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ}
    {b : FunctionBorder Y} {X : Matrix (Fin b.n) (Fin b.m) ℝ}
    (h : IsBorderedOnto he u v r (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) φ₀ θ δ b X K)
    (hz : IsSmoothFamily z) (hz' : IsSmoothFamily z')
    (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₀ p.1 p.2)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, θ t ∈ Icc 0 1)
    (hb : ∀ i, IsTestField univ (b.unknown i)) (hb' : ∀ i, IsTestField univ (b.equation i))
    {g : ℝ → Y → ℂ} (hg : ∀ t, g t ∈ gaugeGroup Y)
    (hgs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2) {γ : ℝ → Y → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => γ p.1 p.2)
    (hgγ : ∀ t y, g 0 y = g t y * Complex.exp (γ t y * Complex.I))
    (hε : ∀ t p, |deriv (fun s => γ s p) t| ≤ ε ∧ ‖(gaugeField he u (g t) (z' t) - z t).1 p‖ ≤ ε ∧
      ‖(gaugeField he u (g t) (z' t) - z t).2 p‖ ≤ ε) (hK : 400 * K * ε ≤ 1) :
    IsBorderedOnto he u v r (fun t y => imQ ((gaugeField he u (g 0) (z' t)).1 y))
      (fun t => (gaugeField he u (g 0) (z' t)).2) φ₀ θ δ b X (2 * K) := by
  have hy := isSmoothFamily_gaugeField he hu hu0 hz' hgs fun t y => (hg t).2 y
  have hz1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ ((z p.1).1 p.2) :=
    imQCLM.contMDiff.comp hz.1
  let A (t : ℝ) (y : Y) : ℍ[ℝ] := imQ ((gaugeField he u (g t) (z' t)).1 y) +
    ContinuousLinearMap.toSpanSingleton ℝ (2 : ℍ[ℝ]) (deriv (fun s => γ s y) t)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2 :=
    (imQCLM.contMDiff.comp hy.1).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (2 : ℍ[ℝ])).contMDiff.comp
        (IsSmoothFunctionFamily.deriv hγ))
  have h1 := h.change (η := 4 * ε) hu hu0 hv hv1 hz1 hz.2 hφ₀ hθ hθ' hb hb' hA
    (φ' := fun t => (gaugeField he u (g t) (z' t)).2) hy.2 (fun t y => by
      obtain ⟨h1, h2, h3⟩ := hε t y
      refine ⟨?_, h3.trans (by linarith [(norm_nonneg _).trans h3])⟩
      have h4 : A t y - imQ ((z t).1 y) = imQ ((gaugeField he u (g t) (z' t) - z t).1 y) +
          ContinuousLinearMap.toSpanSingleton ℝ (2 : ℍ[ℝ]) (deriv (fun s => γ s y) t) := by
        have h5 := imQCLM.map_sub ((gaugeField he u (g t) (z' t)).1 y) ((z t).1 y)
        exact (add_sub_right_comm _ _ _).trans (congrArg (· + _) h5.symm)
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      have h6 : ‖(2 : ℍ[ℝ])‖ = 2 := (Quaternion.norm_coe (2 : ℝ)).trans (by norm_num)
      rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, h6, Real.norm_eq_abs]
      linarith [VortexLine.norm_imQ_le ((gaugeField he u (g t) (z' t) - z t).1 y)]) (by linarith)
  have h2 := h1.turn hu hu0 hv hγ
  have h3 (t : ℝ) (y : Y) := gaugeField_mul_exp (he := he) (u := u) hu0 (hg t)
    (IsSmoothFunctionFamily.contMDiff hγ t) (hgγ t) (z' t) y
  convert h2 using 3 with t y t y
  · rw [pathGradient_eq]
    have h4 : (gaugeField he u (g 0) (z' t)).1 y =
        (gaugeField he u (g t) (z' t)).1 y - (2 : ℝ) • fun k => frameDeriv e k (γ t) y :=
      funext (h3 t y).1
    have h5 := (congrArg imQCLM h4).trans ((map_sub imQCLM _ _).trans
      (congrArg (_ - ·) (map_smul imQCLM (2 : ℝ) _)))
    refine h5.trans ?_
    have h6 (c : ℝ) : c • (2 : ℍ[ℝ]) = 2 * (c : ℍ[ℝ]) := by
      rw [← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
    simp only [A, ContinuousLinearMap.toSpanSingleton_apply, imQCLM_apply, h6, two_smul, two_mul]
    abel
  · exact (h3 t y).2

end SeibergWitten.VortexSurface
