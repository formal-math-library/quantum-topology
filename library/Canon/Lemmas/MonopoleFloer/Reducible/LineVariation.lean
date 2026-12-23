/-
Variations of the trajectories between two eigenvectors of the Dirac operator.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian
import Canon.Lemmas.MonopoleFloer.Reducible.LinePoint

/-!
# Variations of trajectories in the plane of two eigenvectors

The trajectories between two eigenvectors `φ` and `ψ` of the Dirac operator of one connection run
through the directions of `φ + exp (δ t) z ψ`.  The derivatives with respect to `z` solve the
linearised equation.

## Main definitions

* `MonopoleFloer.unitDeriv`: the derivative of the unit vectors `unitPair z`.
* `MonopoleFloer.lineVariation`: the derivative of the trajectories.

## Main results

* `MonopoleFloer.linearisedFlow_lineVariation`: the linearised equation.
* `MonopoleFloer.isDecaying_lineVariation`: the behaviour at the ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The derivative of `unitPair` at `z` in the direction `v`. -/
def unitDeriv (z v : ℂ) : ℂ × ℂ :=
  (√(1 + ‖z‖ ^ 2))⁻¹ • (0, v) - (⟪z, v⟫ / (1 + ‖z‖ ^ 2)) • unitPair z

/-- This is the derivative. -/
theorem fderiv_unitPair (z v : ℂ) : fderiv ℝ unitPair z v = unitDeriv z v := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := hasDerivAt_unitPair h1
  have h3 := ((contDiff_unitPair.differentiable (by simp)) (z + (0 : ℝ) • v)).hasFDerivAt
    |>.comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2 h3
  exact h3.unique h2

private theorem inner_unitDeriv {X V : ℂ} {μ ν δ : ℝ} (hδ : μ - ν = δ) :
    (conj (μ • (unitPair X).1) * (unitDeriv X V).1 +
      conj (ν • (unitPair X).2) * (unitDeriv X V).2).re = -(δ * ⟪X, V⟫ / (1 + ‖X‖ ^ 2) ^ 2) := by
  have hN : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have h1 (c : ℝ) (z w : ℂ) : (conj (c • z) * w).re = c * ⟪z, w⟫ := by
    rw [mul_comm, ← Complex.inner, real_inner_smul_left]
  rw [Complex.add_re, h1, h1]
  simp only [unitDeriv, unitPair, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_zero_right]
  simp only [real_inner_self_eq_norm_sq, norm_one]
  have h2 : (√(1 + ‖X‖ ^ 2))⁻¹ * (√(1 + ‖X‖ ^ 2))⁻¹ = (1 + ‖X‖ ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le]
  generalize (√(1 + ‖X‖ ^ 2))⁻¹ = a at h2
  subst hδ
  trans (-(μ * (⟪X, V⟫ / (1 + ‖X‖ ^ 2))) +
    ν * (⟪X, V⟫ - ⟪X, V⟫ / (1 + ‖X‖ ^ 2) * ‖X‖ ^ 2)) * (a * a)
  · ring
  · rw [h2]
    field_simp
    ring

private theorem hasDerivAt_unitDeriv {μ ν δ : ℝ} (hδ : μ - ν = δ) (z v : ℂ) (t : ℝ) :
    let X := Real.exp (δ * t) • z
    let η := unitDeriv X (Real.exp (δ * t) • v)
    HasDerivAt (fun t => unitDeriv (Real.exp (δ * t) • z) (Real.exp (δ * t) • v))
      (-((μ • η.1, ν • η.2) - ((μ + ‖X‖ ^ 2 * ν) / (1 + ‖X‖ ^ 2)) • η -
        (2 * (conj (μ • (unitPair X).1) * η.1 + conj (ν • (unitPair X).2) * η.2).re) •
          unitPair X)) t := by
  intro X η
  have hg (w : ℂ) :
      HasDerivAt (fun t : ℝ => Real.exp (δ * t) • w) (δ • Real.exp (δ * t) • w) t := by
    have h := (((hasDerivAt_id t).const_mul δ).exp.smul_const w)
    rwa [mul_one, mul_comm, mul_smul] at h
  have hN : 0 < 1 + ‖X‖ ^ 2 := by positivity
  have h1 := hasDerivAt_unitPair (hg z)
  have h2 : HasDerivAt (fun t : ℝ => 1 + ‖Real.exp (δ * t) • z‖ ^ 2) _ t :=
    ((hg z).norm_sq.const_add 1)
  have h3 := ((h2.sqrt hN.ne').fun_inv (Real.sqrt_pos.2 hN).ne').smul
    ((hasDerivAt_const t (0 : ℂ)).prodMk (hg v))
  have h4 := ((((hg z).inner ℝ (hg v)).fun_div h2 hN.ne').smul h1)
  refine (h3.sub h4).congr_deriv ?_
  rw [inner_unitDeriv hδ]
  change _ = -((μ • (unitDeriv X (Real.exp (δ * t) • v)).1,
    ν • (unitDeriv X (Real.exp (δ * t) • v)).2) - _ • unitDeriv X (Real.exp (δ * t) • v) - _)
  have hX : Real.exp (δ * t) • z = X := rfl
  rw [hX]
  clear_value X
  clear h1 h2 h3 h4 hg η
  generalize Real.exp (δ * t) • v = V
  obtain ⟨r, hr, h0⟩ : ∃ r : ℝ, 0 < r ∧ √(1 + ‖X‖ ^ 2) = r := ⟨_, Real.sqrt_pos.2 hN, rfl⟩
  have h1 : ‖X‖ ^ 2 = r ^ 2 - 1 := by
    rw [← h0, Real.sq_sqrt hN.le]
    ring
  simp only [unitDeriv, unitPair, h0]
  simp only [h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    add_sub_cancel]
  have hr0 := hr.ne'
  obtain rfl : μ = ν + δ := by linarith
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_neg, Prod.fst_add, Prod.smul_fst, smul_zero]
    match_scalars
    field_simp
    ring
  · simp only [Prod.snd_sub, Prod.snd_neg, Prod.snd_add, Prod.smul_snd]
    match_scalars <;> field_simp
    · ring
    · ring

private theorem tendsto_unitDeriv {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    Tendsto (fun r : ℝ => unitDeriv (r • z) (r • v)) atTop
      (𝓝 (0, (v / z).im • (Complex.I * ‖z‖⁻¹ • z))) := by
  have h0 := norm_pos_iff.2 hz
  obtain ⟨w, rfl⟩ : ∃ w, v = w * z := ⟨v / z, (div_mul_cancel₀ v hz).symm⟩
  have h1 := tendsto_unitPair hz
  have h2 : Tendsto (fun r : ℝ => ‖r • z‖ ^ 2 / (1 + ‖r • z‖ ^ 2)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun r : ℝ => 1 + ‖r • z‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp ?_)
      simp only [norm_smul]
      exact tendsto_norm_atTop_atTop.atTop_mul_const h0
    have h4 := (tendsto_inv_atTop_zero.comp h3).const_sub 1
    rw [sub_zero] at h4
    refine h4.congr fun r => ?_
    have h5 : 1 + ‖r • z‖ ^ 2 ≠ 0 := by positivity
    rw [Function.comp_apply]
    field_simp
    ring
  have h3 : Tendsto (fun r : ℝ => ((0 : ℂ), w * (unitPair (r • z)).2)) atTop
      (𝓝 (0, w * ‖z‖⁻¹ • z)) :=
    tendsto_const_nhds.prodMk_nhds (((continuous_snd.tendsto _).comp h1).const_mul w)
  have h4 := h3.sub ((h2.mul_const w.re).smul h1)
  convert h4 using 1
  · funext r
    have h5 : ⟪r • z, r • (w * z)⟫ = ‖r • z‖ ^ 2 * w.re := by
      rw [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Complex.inner, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal,
        Complex.normSq_eq_norm_sq]
      ring
    rw [unitDeriv, h5, mul_div_right_comm]
    congr 1
    refine Prod.ext (smul_zero _) ?_
    simp only [unitPair, Prod.smul_snd, mul_smul_comm]
  · rw [mul_div_cancel_right₀ w hz, one_mul]
    refine congrArg 𝓝 (Prod.ext (by simp) ?_)
    simp only [Prod.snd_sub, Prod.smul_snd]
    generalize ‖z‖⁻¹ • z = x
    simp only [Complex.real_smul]
    linear_combination x * Complex.re_add_im w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (φ ψ : Y → ℍ[ℝ])

/-- The derivative of `linePath` with respect to `z` in the direction `v`. -/
def lineVariation (δ : ℝ) (z v : ℂ) (t : ℝ) : Tangent Y :=
  (0, 0, spinorSum he u φ ψ (unitDeriv (Real.exp (δ * t) • z) (Real.exp (δ * t) • v)))

variable {he u φ ψ} {a : Y → Fin 3 → ℝ} [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [CompactSpace Y] {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) (hc' : IsCriticalPoint he u q ⟨a, 0, ψ⟩)
  (hlt : rate he u q ⟨a, 0, ψ⟩ < rate he u q ⟨a, 0, φ⟩)

include hu hu0 hq hc hc' hlt

/-- **The linearised equation.** -/
theorem linearisedFlow_lineVariation (z v : ℂ) : linearisedFlow he u q
    (linePath he u a φ ψ (rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) z)
    (lineVariation he u φ ψ (rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) z v) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  funext t
  have h1 := hasDerivAt_unitDeriv (μ := rate he u q ⟨a, 0, φ⟩) (ν := rate he u q ⟨a, 0, ψ⟩) rfl
    z v t
  set δ := rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩
  have h2 := hessian_boundary hu hu0 hq ha (b := 0) contMDiff_const
    (contMDiff_spinorSum hn hφ hψ (unitPair (Real.exp (δ * t) • z)))
    (contMDiff_spinorSum hn hφ hψ (unitDeriv (Real.exp (δ * t) • z) (Real.exp (δ * t) • v))) 0
  refine (congrArg (tangentTimeDeriv (lineVariation he u φ ψ δ z v) t + ·) h2).trans ?_
  have h3 (ρ : Y → ℍ[ℝ]) (y : Y) : diracVariation he u q a 0 ρ y = 0 := by
    simp [diracVariation]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h4 : (![((fun _ => 0), 0)] : Fin 1 → Field Y) = fun _ => 0 := funext fun i => by
      fin_cases i
      rfl
    refine (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) ?_).trans (zero_add 0)
    change (fieldDerivative (gradient he u q) ![((fun _ => 0), 0)] (a, 0)).1 y k = 0
    rw [h4]
    simp [fieldDerivative]
  · exact (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) (mul_zero _)).trans (zero_add 0)
  · let L : ℂ × ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
      (LinearMap.proj y ∘ₗ spinorSum he u φ ψ)
    refine (congrArg (· + _) (L.hasFDerivAt.comp_hasDerivAt t h1).deriv).trans ?_
    have h5 := rate_sumPoint hu hu0 hq hc hc' hlt (Real.exp (δ * t) • z)
    rw [sumPoint] at h5
    simp only [h3, h5, reducibleDirac_spinorSum hu hu0 hq hc hc',
      integral_inner_spinorSum hu hu0 hq hc hc' hlt, inner_zero_right, integral_zero, zero_add]
    generalize unitDeriv (Real.exp (δ * t) • z) (Real.exp (δ * t) • v) = η
    simp only [map_neg, map_sub, map_smul]
    exact neg_add_cancel _

/-- These are variations tangent to the blow-up. -/
theorem isTangentAlong_lineVariation (δ : ℝ) (z v : ℂ) :
    IsTangentAlong e (linePath he u a φ ψ δ z) (lineVariation he u φ ψ δ z v) := by
  have hn := contMDiff_direction he u hu hu0
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  have h1 : ContDiff ℝ ∞ fun t : ℝ =>
      unitDeriv (Real.exp (δ * t) • z) (Real.exp (δ * t) • v) := by
    have h2 (w : ℂ) : ContDiff ℝ ∞ fun t : ℝ => Real.exp (δ * t) • w :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
    simp only [← fderiv_unitPair]
    exact ((contDiff_unitPair.fderiv_right (m := ∞) le_rfl).comp (h2 z)).clm_apply (h2 v)
  have h2 := contMDiff_spinorSum_family hn hφ hψ h1
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun _ : ℝ × Y => (0 : Fin 3 → ℝ) := contMDiff_const
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun _ : Y => (0 : Fin 3 → ℝ) := contMDiff_const
  refine ⟨⟨⟨h3, h2⟩, contDiff_const⟩, fun t => ⟨⟨h4, contMDiff_spinorSum hn hφ hψ _⟩, ?_⟩⟩
  have h5 := inner_unitDeriv (X := Real.exp (δ * t) • z) (V := Real.exp (δ * t) • v)
    (sub_self (1 : ℝ))
  simp only [one_smul, zero_mul, zero_div, neg_zero] at h5
  exact (integral_inner_spinorSum hu hu0 hq hc hc' hlt _ _).trans h5

/-- **The behaviour at the ends.** -/
theorem isDecaying_lineVariation {z : ℂ} (hz : z ≠ 0) (v : ℂ) : IsDecaying he u
    (linePath he u a φ ψ (rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) z)
    (lineVariation he u φ ψ (rate he u q ⟨a, 0, φ⟩ - rate he u q ⟨a, 0, ψ⟩) z v) := by
  have hn := contMDiff_direction he u hu hu0
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  have hδ := sub_pos.2 hlt
  have h0 {l : Filter ℝ} {w : ℝ → ℂ × ℂ} {w₀ : ℂ × ℂ} (hw : Tendsto w l (𝓝 w₀)) :
      TendsToTangent e l (fun t => (0, 0, spinorSum he u φ ψ (w t)))
        (0, 0, spinorSum he u φ ψ w₀) :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      tendsSmoothly_spinorSum hn hφ hψ hw⟩
  have h1 : Tendsto (fun x : ℝ => unitDeriv (Real.exp x • z) (Real.exp x • v)) atBot (𝓝 0) := by
    have h2 (w : ℂ) : Tendsto (fun x : ℝ => Real.exp x • w) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.smul_const w
    have h3 := ((contDiff_unitPair.continuous_fderiv_apply (by simp)).tendsto (0, 0)).comp
      ((h2 z).prodMk_nhds (h2 v))
    simpa only [Function.comp_def, fderiv_unitPair, map_zero] using h3
  refine ⟨isTangentAlong_lineVariation hu hu0 hq hc hc' hlt _ z v, ⟨_, _,
    tendsToPoint_linePath_atBot hu hu0 hφ hψ hδ, ⟨fun _ => 0, contMDiff_const, ?_⟩,
    h0 (h1.comp (tendsto_id.const_mul_atBot hδ))⟩, _, _,
    tendsToPoint_linePath_atTop hu hu0 hφ hψ hδ hz, ⟨fun _ => (v / z).im, contMDiff_const, ?_⟩,
    h0 ((tendsto_unitDeriv hz v).comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)))⟩
  · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, FrameHodge.frameDeriv_constant]
    · simp [gaugeDirection]
  · refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · simp [gaugeDirection, FrameHodge.frameDeriv_constant]
    · have h2 : ((0 : ℂ), (v / z).im • (Complex.I * ‖z‖⁻¹ • z)) =
          (v / z).im • ((0 : ℂ), Complex.I * ‖z‖⁻¹ • z) := Prod.ext (smul_zero _).symm rfl
      have h3 := SeibergWitten.spinorSMul_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (‖z‖⁻¹ • z) Complex.I (ψ y)
      have h4 : spinorSMul (direction he u y) 0 (φ y) = 0 := by simp [spinorSMul]
      rw [h2, map_smul]
      change (v / z).im • spinorSum he u φ ψ (0, Complex.I * ‖z‖⁻¹ • z) y = _
      rw [spinorSum_apply, h4, zero_add, mul_comm, ← h3]
      rfl

end MonopoleFloer
