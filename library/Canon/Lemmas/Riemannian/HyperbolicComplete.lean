/-
Completeness of hyperbolic three-space in horospherical coordinates, through functions that are
1-Lipschitz for the Riemannian distance.
-/
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Completeness of the hyperbolic metric in horospherical coordinates

On a real normed space `E` let `g` be a family of bilinear forms, read as a Riemannian metric with
the norms `√(g_y(v, v))` on the tangent spaces. A `C¹` function `φ : E → ℝ` whose derivative is
bounded by these norms does not increase distances: `|φ x - φ y|` is at most the Riemannian
distance of `x` and `y` (`Riemannian.ofReal_abs_sub_le_riemannianEDist`), because the integral of
the derivative of `φ` along a path is at most the length of the path. Hence a sequence that is
Cauchy for the Riemannian distance has Cauchy images under such functions
(`Riemannian.cauchySeq_comp_of_riemannianEDist`).

For the metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic three-space in horospherical coordinates,
the three functions `r`, `arsinh (μ e^r)` and `arsinh (λ e^r)` are of this kind (in the upper
half-space, with height `t = e^{-r}`, they are `-log t`, `arsinh (x / t)` and `arsinh (y / t)`),
and together they form a homeomorphism of `ℝ³`. So every Cauchy sequence converges:
`Riemannian.warpedMetric_exp_complete`.
-/

open scoped Manifold ENNReal Topology
open Set MeasureTheory

namespace Riemannian

/-- On a normed space whose tangent spaces carry extended norms, a `C¹` real function whose
derivative at each point is bounded by the extended norm does not increase the Riemannian
distance. -/
theorem ofReal_abs_sub_le_riemannianEDist_of_enorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [∀ x : E, ENorm (TangentSpace 𝓘(ℝ, E) x)] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ (y : E) (v : TangentSpace 𝓘(ℝ, E) y), ENNReal.ofReal |fderiv ℝ φ y v| ≤ ‖v‖ₑ)
    (x y : E) :
    ENNReal.ofReal |φ x - φ y| ≤ Manifold.riemannianEDist 𝓘(ℝ, E) x y := by
  simp only [Manifold.riemannianEDist, le_iInf_iff]
  intro γ hγ
  let e : ℝ → E := γ ∘ (projIcc 0 1 zero_le_one)
  have D : ContDiffOn ℝ 1 e (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hγ.comp_contMDiffOn contMDiffOn_projIcc)
  rw [Manifold.lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc,
    Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin]
  have hψ : ContDiffOn ℝ 1 (φ ∘ e) (Icc 0 1) := hφ.comp_contDiffOn D
  have h1 := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hψ zero_le_one
  have hx : e 0 = x := by simp [e]
  have hy : e 1 = y := by simp [e]
  calc ENNReal.ofReal |φ x - φ y| = ‖(φ ∘ e) 1 - (φ ∘ e) 0‖ₑ := by
        rw [Function.comp_apply, Function.comp_apply, hx, hy, abs_sub_comm,
          Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin (φ ∘ e) (Icc 0 1) t‖ₑ := h1
    _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hd : HasDerivWithinAt e (derivWithin e (Icc 0 1) t) (Icc 0 1) t :=
          ((D t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
        have hφ' : HasFDerivAt φ (fderiv ℝ φ (e t)) (e t) :=
          (hφ.differentiable one_ne_zero (e t)).hasFDerivAt
        have hc : derivWithin (φ ∘ e) (Icc 0 1) t =
            fderiv ℝ φ (e t) (derivWithin e (Icc 0 1) t) :=
          (hφ'.comp_hasDerivWithinAt t hd).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [hc, Real.enorm_eq_ofReal_abs, ← fderivWithin_derivWithin]
        exact hb (e t) _

/-- Let `g` be a family of bilinear forms on a normed space `E`, and `φ` a `C¹` real function
with `|dφ_y(v)| ≤ √(g_y(v, v))` for all `y` and `v`. Then `|φ x - φ y|` is at most the Riemannian
distance of `x` and `y` for the norms `√(g(v, v))` on the tangent spaces. -/
theorem ofReal_abs_sub_le_riemannianEDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ y v : E, |fderiv ℝ φ y v| ≤ Real.sqrt (g y v v)) (x y : E) :
    ENNReal.ofReal |φ x - φ y| ≤
      (letI : ∀ x : E, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
        fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) x y) :=
  @ofReal_abs_sub_le_riemannianEDist_of_enorm E _ _
    (fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩) φ hφ
    (fun y v => ENNReal.ofReal_le_ofReal (hb y v)) x y

/-- A sequence that is Cauchy for the Riemannian distance of `g` has a Cauchy image under every
`C¹` real function whose derivative is bounded by the norms `√(g(v, v))`. -/
theorem cauchySeq_comp_of_riemannianEDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hb : ∀ y v : E, |fderiv ℝ φ y v| ≤ Real.sqrt (g y v v)) (u : ℕ → E)
    (hu : ∀ r : ℝ≥0∞, 0 < r → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      (letI : ∀ x : E, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
        fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k)) < r) :
    CauchySeq fun n => φ (u n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (ofReal_abs_sub_le_riemannianEDist g hφ hb (u n) (u N)).trans_lt
    (hN n hn N le_rfl)
  rw [Real.dist_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h1

/-- The derivative of the horospherical coordinate `y ↦ arsinh (y i * exp (y 0))` of `ℝ³`. -/
theorem hasFDerivAt_arsinh_mul_exp (i : Fin 3) (y : E3) :
    HasFDerivAt (fun z : E3 => Real.arsinh (z i * Real.exp (z 0)))
      ((√(1 + (y i * Real.exp (y 0)) ^ 2))⁻¹ •
        (y i • (Real.exp (y 0) • coord 0) + Real.exp (y 0) • coord i)) y := by
  have h0 : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have hi : HasFDerivAt (fun z : E3 => z i) (coord i) y := (coord i).hasFDerivAt
  exact (hi.mul h0.exp).arsinh

/-- The horospherical coordinate `y ↦ arsinh (y i * exp (y 0))` of `ℝ³` is continuously
differentiable. -/
theorem contDiff_arsinh_mul_exp (i : Fin 3) :
    ContDiff ℝ 1 fun z : E3 => Real.arsinh (z i * Real.exp (z 0)) := by
  have h0 : ContDiff ℝ 1 fun z : E3 => z 0 := (coord 0).contDiff
  have hi : ContDiff ℝ 1 fun z : E3 => z i := (coord i).contDiff
  exact Real.contDiff_arsinh.comp (hi.mul h0.exp)

/-- The derivative of the horospherical coordinate `y ↦ arsinh (y i * exp (y 0))`, `i = 1, 2`, is
bounded by the norm of the hyperbolic metric `dr² + e^{2r} (dμ² + dλ²)`, by the Cauchy–Schwarz
inequality. -/
theorem abs_fderiv_arsinh_mul_exp_le {i : Fin 3} (hi : i = 1 ∨ i = 2) (y v : E3) :
    |fderiv ℝ (fun z : E3 => Real.arsinh (z i * Real.exp (z 0))) y v| ≤
      √(warpedMetric Real.exp Real.exp y v v) := by
  rw [(hasFDerivAt_arsinh_mul_exp i y).fderiv, warpedMetric_apply]
  simp only [add_apply, smul_apply, coord_apply, smul_eq_mul]
  apply Real.abs_le_sqrt
  have hs : (0 : ℝ) < 1 + (y i * Real.exp (y 0)) ^ 2 := by positivity
  rw [mul_pow, inv_pow, Real.sq_sqrt hs.le, inv_mul_le_iff₀ hs]
  set a := y i * Real.exp (y 0)
  set E := Real.exp (y 0)
  rcases hi with rfl | rfl
  · nlinarith [sq_nonneg (v 0 - a * (E * v 1)), sq_nonneg (E * v 2), sq_nonneg (a * (E * v 2))]
  · nlinarith [sq_nonneg (v 0 - a * (E * v 2)), sq_nonneg (E * v 1), sq_nonneg (a * (E * v 1))]

/-- The derivative of the coordinate `r` is bounded by the norm of the hyperbolic metric
`dr² + e^{2r} (dμ² + dλ²)`. -/
theorem abs_fderiv_coord_zero_le (y v : E3) :
    |fderiv ℝ (fun z : E3 => z 0) y v| ≤ √(warpedMetric Real.exp Real.exp y v v) := by
  have h0 : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  rw [h0.fderiv, warpedMetric_apply, coord_apply]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (Real.exp (y 0) * v 1), sq_nonneg (Real.exp (y 0) * v 2)]

/-- **Hyperbolic three-space is complete.** Every sequence of `ℝ³` that is Cauchy for the
Riemannian distance of the metric `dr² + e^{2r} (dμ² + dλ²)` converges. -/
theorem warpedMetric_exp_complete (u : ℕ → E3)
    (hu : ∀ r : ℝ≥0∞, 0 < r → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      (letI : ∀ x : E3, ENorm (TangentSpace 𝓘(ℝ, E3) x) :=
        fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (warpedMetric Real.exp Real.exp x v v))⟩
      Manifold.riemannianEDist 𝓘(ℝ, E3) (u m) (u k)) < r) :
    ∃ x, Filter.Tendsto u Filter.atTop (nhds x) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_comp_of_riemannianEDist (warpedMetric Real.exp Real.exp)
      (φ := fun z : E3 => z 0) (coord 0).contDiff abs_fderiv_coord_zero_le u hu)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_comp_of_riemannianEDist (warpedMetric Real.exp Real.exp)
      (contDiff_arsinh_mul_exp 1) (abs_fderiv_arsinh_mul_exp_le (Or.inl rfl)) u hu)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_comp_of_riemannianEDist (warpedMetric Real.exp Real.exp)
      (contDiff_arsinh_mul_exp 2) (abs_fderiv_arsinh_mul_exp_le (Or.inr rfl)) u hu)
  refine ⟨!₂[a, Real.sinh b * Real.exp (-a), Real.sinh c * Real.exp (-a)], ?_⟩
  have hF : Continuous fun p : ℝ × ℝ × ℝ =>
      (!₂[p.1, Real.sinh p.2.1 * Real.exp (-p.1), Real.sinh p.2.2 * Real.exp (-p.1)] : E3) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hlim := (hF.tendsto (a, b, c)).comp (ha.prodMk_nhds (hb.prodMk_nhds hc))
  refine hlim.congr fun n => ?_
  ext i
  fin_cases i
  · simp
  · simp [Real.sinh_arsinh, mul_assoc, ← Real.exp_add]
  · simp [Real.sinh_arsinh, mul_assoc, ← Real.exp_add]

end Riemannian
