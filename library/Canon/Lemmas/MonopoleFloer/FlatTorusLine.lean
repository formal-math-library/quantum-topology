/-
The derivative of the blown-up vector field at the constant critical points on the flat
three-torus.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorus
import Canon.Lemmas.Manifold.TorusSmoothPrimitive
import Canon.Lemmas.SeibergWitten.TorusPrincipalGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The derivative of the vector field at constant points of the flat three-torus

At the reducible point with constant spinor `p`, where `i p i = s p`, the derivative of the
blown-up vector field of the perturbed functional is computed in coordinates, and a spectral gap
is proved for the perturbed Dirac operator.

* `MonopoleFloer.lineDerivative_fst`, `MonopoleFloer.lineDerivative_radius`,
  `MonopoleFloer.lineDerivative_spinor`: the three components of the derivative.
* `MonopoleFloer.eq_zero_of_dirac_eq`: the spectral gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The line through the constant point of `p` in the direction `v`. -/
def linePoint (p : ℍ[ℝ]) (v : Tangent (FlatTorus 3)) (s : ℝ) : BlownUp (FlatTorus 3) :=
  ⟨(constantPoint p).form + s • v.1, (constantPoint p).radius + s * v.2.1,
    (constantPoint p).spinor + s • v.2.2⟩

/-- The derivative of the perturbed vector field along that line, at each point of the torus. -/
def lineDerivative (μ : ℝ) (p : ℍ[ℝ]) (v : Tangent (FlatTorus 3)) : Tangent (FlatTorus 3) :=
  (fun y k => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
      (torusPerturbation μ) (linePoint p v s)).1 y k) 0,
    deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
      (torusPerturbation μ) (linePoint p v s)).2.1) 0,
    fun y => deriv (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0)
      (torusPerturbation μ) (linePoint p v s)).2.2 y) 0)

/-- The derivative of the perturbed Dirac operator at the constant spinor `p`. -/
def spinorLinearisation (μ : ℝ) (p : ℍ[ℝ]) (v : Tangent (FlatTorus 3)) : FlatTorus 3 → ℍ[ℝ] :=
  fun y => -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i v.2.2 y) +
    (1 / 2 : ℝ) • (imQ (v.1 y) * p * unitI) + μ • (unitI * v.2.2 y * unitI)

/-- The part of second order of the perturbed Dirac operator. -/
def spinorSecondOrder (v : Tangent (FlatTorus 3)) : FlatTorus 3 → ℍ[ℝ] :=
  fun y => (1 / 2 : ℝ) • (imQ (v.1 y) * v.2.2 y * unitI)

/-- Left multiplication of the derivatives of a smooth spinor by the units is continuous. -/
theorem continuous_sum_imQ_mul_frameDeriv {η : FlatTorus 3 → ℍ[ℝ]}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    Continuous fun y => ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i η y :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (contMDiff_frameDeriv_torusFrame hη i).continuous

/-- The imaginary quaternion of a continuous field is continuous. -/
theorem continuous_imQ_comp {b : FlatTorus 3 → Fin 3 → ℝ} (hb : Continuous b) :
    Continuous fun y => imQ (b y) := by
  have e : (fun y => imQ (b y)) = fun y => ∑ i, b y i • imQ (Pi.single i 1) := by
    funext y
    ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hb).smul continuous_const

variable {v : Tangent (FlatTorus 3)} (hv : IsSmoothField (v.1, v.2.2))

include hv

/-- The linearised perturbed Dirac operator of a smooth variation is continuous. -/
theorem continuous_spinorLinearisation (μ : ℝ) (p : ℍ[ℝ]) :
    Continuous (spinorLinearisation μ p v) := by
  have h1 : Continuous fun y => imQ (v.1 y) := continuous_imQ_comp hv.1.continuous
  have h2 : Continuous v.2.2 := hv.2.continuous
  have h3 := continuous_sum_imQ_mul_frameDeriv (η := v.2.2) hv.2
  unfold spinorLinearisation
  fun_prop

/-- The second order part of a smooth variation is continuous. -/
theorem continuous_spinorSecondOrder : Continuous (spinorSecondOrder v) := by
  have h1 : Continuous fun y => imQ (v.1 y) := continuous_imQ_comp hv.1.continuous
  have h2 : Continuous v.2.2 := hv.2.continuous
  unfold spinorSecondOrder
  fun_prop

/-- The perturbed Dirac operator along a line through the constant point. -/
theorem spinorGradient_move (μ σ : ℝ) {p : ℍ[ℝ]} (hσ : unitI * p * unitI = σ • p) (s : ℝ)
    (y : FlatTorus 3) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (linePoint p v s) y =
      (μ * σ) • p + s • spinorLinearisation μ p v y + (s * s) • spinorSecondOrder v y := by
  have hη : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) v.2.2 y :=
    ContMDiff.mdifferentiableAt hv.2 (by simp)
  have hd : ∀ i, frameDeriv torusFrame i (fun z => p + s • v.2.2 z) y =
      s • frameDeriv torusFrame i v.2.2 y := fun i => by
    rw [frameDeriv_fun_add (e := torusFrame) (i := i) (f := fun _ => p)
      (g := fun z => s • v.2.2 z) mdifferentiableAt_const (hη.const_smul s),
      frameDeriv_fun_const, zero_add]
    exact frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℍ[ℝ]) hη
  have hq : imQ ((0 + s • v.1) y) = s • imQ (v.1 y) := by
    rw [zero_add, Pi.smul_apply, imQ_smul]
  simp only [spinorGradient, blownPerturbation_torus, diracOperator_torus, constantPoint,
    linePoint, BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk]
  rw [hq]
  simp only [Pi.add_def, Pi.smul_def, hd]
  simp only [spinorLinearisation, spinorSecondOrder, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, Fin.sum_univ_three, hσ, smul_smul, smul_add, smul_neg]
  module

/-- The number `Λ` along a line through the constant point. -/
theorem rate_move (μ σ : ℝ) {p : ℍ[ℝ]} (hσ : unitI * p * unitI = σ • p) (s : ℝ) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (linePoint p v s) =
      μ * σ * ⟪p, p⟫ +
        s * (μ * σ * ∫ y, ⟪v.2.2 y, p⟫ ∂haar 3 + ∫ y, ⟪p, spinorLinearisation μ p v y⟫ ∂haar 3) +
        s * s * (∫ y, ⟪v.2.2 y, spinorLinearisation μ p v y⟫ ∂haar 3 +
          ∫ y, ⟪p, spinorSecondOrder v y⟫ ∂haar 3) +
        s * s * s * ∫ y, ⟪v.2.2 y, spinorSecondOrder v y⟫ ∂haar 3 := by
  have hη := hv.2.continuous
  have hA := continuous_spinorLinearisation hv μ p
  have hB := continuous_spinorSecondOrder hv
  have hint : ∀ f : FlatTorus 3 → ℝ, Continuous f → Integrable f (haar 3) := fun f hf =>
    (memLp_haar_of_continuous hf 1).integrable le_rfl
  have e : ∀ y, ⟪(linePoint p v s).spinor y,
      spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (linePoint p v s) y⟫ =
      μ * σ * ⟪p, p⟫ + s * (μ * σ * ⟪v.2.2 y, p⟫ + ⟪p, spinorLinearisation μ p v y⟫) +
        s * s * (⟪v.2.2 y, spinorLinearisation μ p v y⟫ + ⟪p, spinorSecondOrder v y⟫) +
        s * s * s * ⟪v.2.2 y, spinorSecondOrder v y⟫ := fun y => by
    rw [spinorGradient_move hv μ σ hσ]
    simp only [linePoint, constantPoint, Pi.add_apply, Pi.smul_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, BlownUp.form_mk,
        BlownUp.radius_mk, BlownUp.spinor_mk]
    ring
  have i1 : Integrable (fun y => μ * σ * ⟪v.2.2 y, p⟫) (haar 3) :=
    (hint _ (hη.inner continuous_const)).const_mul _
  have i2 : Integrable (fun y => ⟪p, spinorLinearisation μ p v y⟫) (haar 3) :=
    hint _ (continuous_const.inner hA)
  have i3 : Integrable (fun y => ⟪v.2.2 y, spinorLinearisation μ p v y⟫) (haar 3) :=
    hint _ (hη.inner hA)
  have i4 : Integrable (fun y => ⟪p, spinorSecondOrder v y⟫) (haar 3) :=
    hint _ (continuous_const.inner hB)
  have i5 : Integrable (fun y => ⟪v.2.2 y, spinorSecondOrder v y⟫) (haar 3) :=
    hint _ (hη.inner hB)
  simp only [rate, e, frameVolume_torusFrame_eq_haar]
  rw [integral_add ((integrable_const _).fun_add ((i1.fun_add i2).const_mul _) |>.fun_add
      ((i3.fun_add i4).const_mul _)) (i5.const_mul _),
    integral_add ((integrable_const _).fun_add ((i1.fun_add i2).const_mul _))
      ((i3.fun_add i4).const_mul _),
    integral_add (integrable_const _) ((i1.fun_add i2).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add i1 i2, integral_add i3 i4,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- The derivative of `Λ` at the constant point along a tangent variation. -/
theorem hasDerivAt_rate_move (μ σ : ℝ) {p : ℍ[ℝ]} (hσ : unitI * p * unitI = σ • p)
    (ho : ∫ y, ⟪p, v.2.2 y⟫ ∂haar 3 = 0) :
    HasDerivAt (fun s => rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (linePoint p v s))
      (∫ y, ⟪p, spinorLinearisation μ p v y⟫ ∂haar 3) 0 := by
  have ho' : ∫ y, ⟪v.2.2 y, p⟫ ∂haar 3 = 0 := by
    simpa only [real_inner_comm p] using ho
  simp only [rate_move hv μ σ hσ, ho', mul_zero, zero_add]
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ y, ⟪p, spinorLinearisation μ p v y⟫ ∂haar 3)).const_add (μ * σ * ⟪p, p⟫)).add
    (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).mul_const
      (∫ y, ⟪v.2.2 y, spinorLinearisation μ p v y⟫ ∂haar 3 +
        ∫ y, ⟪p, spinorSecondOrder v y⟫ ∂haar 3))).add
    ((((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).fun_mul (hasDerivAt_id 0)).mul_const
      (∫ y, ⟪v.2.2 y, spinorSecondOrder v y⟫ ∂haar 3))
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [Pi.add_apply]

/-- The derivative at the constant point in the radial direction is `Λ`. -/
theorem lineDerivative_radius (μ σ : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hσ : unitI * p * unitI = σ • p) (ho : ∫ y, ⟪p, v.2.2 y⟫ ∂haar 3 = 0) :
    (lineDerivative μ p v).2.1 =
      μ * σ * v.2.1 := by
  have h := (hasDerivAt_rate_move hv μ σ hσ ho).fun_mul
    ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1 |>.const_add 0)
  have h0 : rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (linePoint p v 0) = μ * σ := by
    simp [rate_move hv μ σ hσ, hp]
  refine h.deriv.trans ?_
  rw [h0]
  simp

/-- The spinor component of the derivative at the constant point. -/
theorem lineDerivative_spinor (μ σ : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hσ : unitI * p * unitI = σ • p) (ho : ∫ y, ⟪p, v.2.2 y⟫ ∂haar 3 = 0) (y : FlatTorus 3) :
    (lineDerivative μ p v).2.2 y =
      spinorLinearisation μ p v y - (∫ z, ⟪p, spinorLinearisation μ p v z⟫ ∂haar 3) • p -
        (μ * σ) • v.2.2 y := by
  have h := ((((hasDerivAt_id (0 : ℝ)).smul_const (spinorLinearisation μ p v y)).const_add
      ((μ * σ) • p)).add
    (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).smul_const
      (spinorSecondOrder v y))).sub
    ((hasDerivAt_rate_move hv μ σ hσ ho).smul
      (((hasDerivAt_id (0 : ℝ)).smul_const (v.2.2 y)).const_add p))
  have h0 : rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (linePoint p v 0) = μ * σ := by
    simp [rate_move hv μ σ hσ, hp]
  have e : (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (linePoint p v s)).2.2 y) = fun s =>
      ((μ * σ) • p + id s • spinorLinearisation μ p v y + (id s * id s) • spinorSecondOrder v y) -
        rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
          (linePoint p v s) • (p + id s • v.2.2 y) := by
    funext s
    show spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (linePoint p v s) y -
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
          (linePoint p v s) • (p + s • v.2.2 y) = _
    rw [spinorGradient_move hv μ σ hσ]
    rfl
  refine ((congrArg (fun f => deriv f 0) e).trans h.deriv).trans ?_
  simp only [h0, id_eq, zero_smul, add_zero, one_smul, mul_zero, zero_mul]
  abel

/-- The connection component of the derivative at the constant point. -/
theorem lineDerivative_fst (μ : ℝ) (p : ℍ[ℝ]) (y : FlatTorus 3) (k : Fin 3) :
    (lineDerivative μ p v).1 y k =
      frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y -
        frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y +
        (∫ z, v.1 z k ∂haar 3) / 2 := by
  set C : ℝ := frameDeriv torusFrame (k + 1) (fun z => v.1 z (k + 2)) y -
    frameDeriv torusFrame (k + 2) (fun z => v.1 z (k + 1)) y with hC
  set n : Fin 3 → ℝ := Pi.single 0 1
  set g : ℝ → ℝ := fun s =>
    (quadratic n (p + s • v.2.2 y) (Pi.single k 1)).im with hg
  have hgd : DifferentiableAt ℝ g 0 := by
    have e : g = fun s => -(1 / 2) *
        ⟪imQ (Pi.single k 1) * (p + s • v.2.2 y), (p + s • v.2.2 y) * -imQ n⟫ := by
      funext s
      simp [hg, quadratic, spinorInner, clifford, spinorSMul, Quaternion.inner_def]
    rw [e]
    exact ((DifferentiableAt.inner ℝ (by fun_prop) (by fun_prop)).const_mul _)
  have hcomp : ∀ (s : ℝ) (i j : Fin 3), frameDeriv torusFrame i (fun z => (0 + s • v.1) z j) y =
      s * frameDeriv torusFrame i (fun z => v.1 z j) y := fun s i j => by
    rw [zero_add]
    exact frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℝ)
      ((contMDiff_pi_space.1 hv.1 j).mdifferentiableAt (by simp))
  have e : (fun s : ℝ => (blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
      (linePoint p v s)).1 y k) = fun s =>
      id s * C - 2 * ((id s * v.2.1) ^ 2 * g s) +
        Real.sin (id s * (∫ z, v.1 z k ∂haar 3) / 2) := by
    funext s
    simp only [blownGradient, gradient, starCurvature_torus, BlownUp.blowDown, linePoint,
      constantPoint, torusPerturbation, hcomp, frameVolume_torusFrame_eq_haar, id_eq,
        BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk]
    congr 1
    · congr 1
      · rw [hC]
        ring
      · rw [direction_torus]
        congr 1
        simp [hg, quadratic, spinorInner, clifford, spinorSMul, n]
        ring
    · congr 2
      simp [integral_const_mul]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const C).fun_sub
      (((((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).fun_pow 2).fun_mul hgd.hasDerivAt).const_mul
        2)).fun_add
    (((hasDerivAt_id (0 : ℝ)).mul_const (∫ z, v.1 z k ∂haar 3)).div_const 2).sin
  refine ((congrArg (fun f => deriv f 0) e).trans h.deriv).trans ?_
  simp

omit hv

/-- The infinitesimal action of `i f` at the constant point in coordinates. -/
theorem gaugeDirection_constantPoint (p : ℍ[ℝ]) (f : FlatTorus 3 → ℝ) :
    gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (constantPoint p) f =
      (fun y k => -2 * frameDeriv torusFrame k f y, 0, fun y => f y • -(p * unitI)) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  simp [gaugeDirection, constantPoint, spinorSMul, direction_torus, unitI]

/-- Twice the square norm bounds the defect `i x i - s x` for a sign `s`. -/
theorem norm_unitI_conj_sub_le {σ : ℝ} (hσ : σ ^ 2 = 1) (x : ℍ[ℝ]) :
    ‖unitI * x * unitI - σ • x‖ ≤ 2 * ‖x‖ := by
  have hi : ‖unitI‖ = 1 := by
    have h : ‖unitI‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    nlinarith [norm_nonneg unitI, h]
  have hs : |σ| = 1 := by
    rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
  calc ‖unitI * x * unitI - σ • x‖ ≤ ‖unitI * x * unitI‖ + ‖σ • x‖ := norm_sub_le _ _
    _ = 2 * ‖x‖ := by
        rw [norm_mul, norm_mul, hi, norm_smul, Real.norm_eq_abs, hs]
        ring

/-- The square norm of a triple with only a spinor is the square of the norm of the spinor. -/
theorem tripleNormSq_spinor (x : ℍ[ℝ]) :
    tripleNormSq ((x, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = ‖x‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [tripleNormSq]

/-- A spinor with mean zero that satisfies `D ζ + μ (i ζ i - σ ζ) = 0` vanishes for `|μ| < π`. -/
theorem eq_zero_of_dirac_eq {ζ : FlatTorus 3 → ℍ[ℝ]} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ζ)
    {μ σ : ℝ} (hμ : |μ| < Real.pi) (hσ : σ ^ 2 = 1) (h0 : ∫ q, ζ q ∂haar 3 = 0)
    (h : ∀ q, ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i ζ q =
      μ • (unitI * ζ q * unitI - σ • ζ q)) (q : FlatTorus 3) : ζ q = 0 := by
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ := ContinuousLinearMap.inl ℝ ℍ[ℝ] _ with hL
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun q => L (ζ q) :=
    L.contMDiff.comp hζ
  have hd : ∀ m q, frameDeriv torusFrame m (fun q => L (ζ q)) q =
      L (frameDeriv torusFrame m ζ q) := fun m q =>
    frameDeriv_clm_apply torusFrame m L (hζ.mdifferentiableAt (by simp))
  have hint : ∀ f : FlatTorus 3 → ℝ, Continuous f → Integrable f (haar 3) := fun f hf =>
    (memLp_haar_of_continuous hf 1).integrable le_rfl
  have key := integral_tripleNormSq_principal_ge (G := fun q => L (ζ q))
    (dG := fun m => frameDeriv torusFrame m fun q => L (ζ q))
    (memLp_haar_of_continuous hG.continuous 2)
    (fun m => memLp_haar_of_continuous (contMDiff_frameDeriv_torusFrame hG m).continuous 2)
    (fun m => isWeakFrameDeriv_torusFrame
      ((contDiff_comp_proj_of_contMDiff hG).of_le (by simp)) m)
    (by rw [L.integral_comp_comm
      ((memLp_haar_of_continuous hζ.continuous 1).integrable le_rfl), h0, map_zero])
  have e : ∀ q, ∑ m, torusPrincipal (Pi.single m 1)
      (frameDeriv torusFrame m (fun q => L (ζ q)) q) =
      L (μ • (unitI * ζ q * unitI - σ • ζ q)) := fun q => by
    rw [← h q, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hd]
    simp [torusPrincipal, hL, Pi.single_apply]
    rfl
  simp only [e] at key
  simp only [hL, ContinuousLinearMap.inl_apply] at key
  have e1 : ∀ x : ℍ[ℝ], tripleNormSq ((x, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = ‖x‖ ^ 2 :=
    tripleNormSq_spinor
  simp only [e1] at key
  have hc : Continuous fun q => ‖ζ q‖ ^ 2 := hζ.continuous.norm.pow 2
  have hle : ∫ q, ‖μ • (unitI * ζ q * unitI - σ • ζ q)‖ ^ 2 ∂haar 3 ≤
      4 * μ ^ 2 * ∫ q, ‖ζ q‖ ^ 2 ∂haar 3 := by
    have hζc := hζ.continuous
    rw [← integral_const_mul]
    refine integral_mono (hint _ (by fun_prop)) ((hint _ hc).const_mul _) fun q => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc μ ^ 2 * ‖unitI * ζ q * unitI - σ • ζ q‖ ^ 2 ≤ μ ^ 2 * (2 * ‖ζ q‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_unitI_conj_sub_le hσ (ζ q)) 2) (sq_nonneg μ)
      _ = 4 * μ ^ 2 * ‖ζ q‖ ^ 2 := by ring
  have hI : 0 ≤ ∫ q, ‖ζ q‖ ^ 2 ∂haar 3 := integral_nonneg fun q => by positivity
  have hμ2 : μ ^ 2 < Real.pi ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hμ (abs_nonneg μ) two_ne_zero
  have hz : ∫ q, ‖ζ q‖ ^ 2 ∂haar 3 = 0 := by nlinarith
  have := eq_zero_of_integral_eq_zero hc (fun q => by positivity) hz q
  simpa using this

end MonopoleFloer
