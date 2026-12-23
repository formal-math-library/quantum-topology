/-
The exponential frame on the cube: a frame of finite volume on the space of triples of real
numbers whose fields do not commute.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Lemmas.Manifold.CubeFrame

/-!
# The exponential frame on the cube

The frame `Manifold.expCubeFrame` of the fields
`(1 + (x 0)²) ∂/∂(x 0)`, `exp (arctan (x 0)) (1 + (x 1)²) ∂/∂(x 1)`, `(1 + (x 2)²) ∂/∂(x 2)`
on `Fin 3 → ℝ`.  In the coordinates `θ i = arctan (x i)` of the open cube of side `π` it is the
frame `∂/∂θ₀, exp θ₀ ∂/∂θ₁, ∂/∂θ₂`, orthonormal for the product of the metric of the hyperbolic
plane with a line, restricted to the cube.  Its only nonzero bracket is `[e 0, e 1] = e 1`, its
first field has divergence `-1`, and its volume is finite.  It serves as a model of a
three-manifold of finite volume with a frame whose fields do not commute:

* `Manifold.structureFunction_expCubeFrame`, `Manifold.frameDivergence_expCubeFrame`: the
  structure functions and the divergences;
* `Manifold.frameVolume_expCubeFrame`: the volume, with density
  `exp (-arctan (x 0)) ∏ i, 1 / (1 + (x i)²)`, a finite measure;
* `Manifold.isWeakFrameDeriv_expCubeFrame`: continuously differentiable functions have their
  derivatives along the frame as weak derivatives; in particular the weak derivatives of a
  constant vanish (`Manifold.isWeakFrameDeriv_expCubeFrame_const`).
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Module

noncomputable section

namespace Manifold

/-- The frame `(1 + (x 0)²) ∂/∂(x 0), exp (arctan (x 0)) (1 + (x 1)²) ∂/∂(x 1),
(1 + (x 2)²) ∂/∂(x 2)` on `Fin 3 → ℝ`.  In the coordinates `θ i = arctan (x i)` it is the frame
`∂/∂θ₀, exp θ₀ ∂/∂θ₁, ∂/∂θ₂` on the open cube of side `π`. -/
def expCubeFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame fun i x =>
    if i = 1 then Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2) else 1 + x i ^ 2

/-- The coefficient functions of `Manifold.expCubeFrame` are smooth. -/
theorem contDiff_expCubeFrame_coeff (i : Fin 3) :
    ContDiff ℝ ∞ fun x : Fin 3 → ℝ =>
      if i = 1 then Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2) else 1 + x i ^ 2 := by
  split_ifs
  · exact (Real.contDiff_exp.comp (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))).mul
      (contDiff_const.add ((contDiff_apply ℝ ℝ 1).pow 2))
  · exact contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)

/-- The fields of `Manifold.expCubeFrame` form a smooth frame. -/
theorem isLocalFrameOn_expCubeFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ expCubeFrame univ := by
  refine isLocalFrameOn_diagFrame _ ?_ contDiff_expCubeFrame_coeff
  intro i x
  split_ifs
  · positivity
  · positivity

/-- A frame given by the formulas of `Manifold.expCubeFrame` is that frame. -/
theorem eq_expCubeFrame {e : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x}
    (h : ∀ i x, e i x = (![1 + x 0 ^ 2, Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2),
      1 + x 2 ^ 2] i • Pi.single i 1 : Fin 3 → ℝ)) : e = expCubeFrame := by
  funext i x
  rw [h]
  fin_cases i <;> rfl

/-- The derivative of the coefficient `exp (arctan (x 0)) (1 + (x 1)²)` of the second field. -/
theorem fderiv_expCubeFrame_coeff_one (x v : Fin 3 → ℝ) :
    fderiv ℝ (fun y : Fin 3 → ℝ => Real.exp (Real.arctan (y 0)) * (1 + y 1 ^ 2)) x v =
      Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2) * (1 + x 0 ^ 2)⁻¹ * v 0 +
        Real.exp (Real.arctan (x 0)) * (2 * x 1 * v 1) := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply 0 x
  have ha := (Real.hasDerivAt_arctan (x 0)).comp_hasFDerivAt x h0
  have hE : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (Real.arctan (y 0)))
      (Real.exp (Real.arctan (x 0)) • ((1 / (1 + x 0 ^ 2)) •
        (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ))) x := ha.exp
  have hq : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => 1 + y 1 ^ 2) x := by fun_prop
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (Real.arctan (y 0)) * (1 + y 1 ^ 2))
      _ x := hE.mul hq.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    fderiv_one_add_sq]
  ring

/-- The bracket of the first two fields of `Manifold.expCubeFrame` is the second field. -/
theorem mlieBracket_expCubeFrame_zero_one (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 0) (expCubeFrame 1) x =
      expCubeFrame 1 x := by
  rw [expCubeFrame, mlieBracket_diagFrame _ contDiff_expCubeFrame_coeff, diagFrame_apply]
  simp only [Fin.isValue, zero_ne_one, if_false, if_true, fderiv_expCubeFrame_coeff_one,
    fderiv_one_add_sq]
  simp
  field_simp
  rfl

/-- The first and the third field of `Manifold.expCubeFrame` commute. -/
theorem mlieBracket_expCubeFrame_zero_two (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 0) (expCubeFrame 2) x = 0 := by
  rw [expCubeFrame, mlieBracket_diagFrame _ contDiff_expCubeFrame_coeff]
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  simp only [Fin.isValue, zero_ne_one, if_false, h2, fderiv_one_add_sq]
  simp
  rfl

/-- The second and the third field of `Manifold.expCubeFrame` commute. -/
theorem mlieBracket_expCubeFrame_one_two (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 1) (expCubeFrame 2) x = 0 := by
  rw [expCubeFrame, mlieBracket_diagFrame _ contDiff_expCubeFrame_coeff]
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  simp only [Fin.isValue, if_true, h2, if_false, fderiv_expCubeFrame_coeff_one,
    fderiv_one_add_sq]
  simp
  rfl

/-- The structure functions of `Manifold.expCubeFrame`: the only nonzero bracket is
`[e 0, e 1] = e 1`. -/
theorem structureFunction_expCubeFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_expCubeFrame i j k x =
      if k = 1 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0 := by
  have hx : x ∈ (univ : Set (Fin 3 → ℝ)) := mem_univ x
  have h10 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 1) (expCubeFrame 0) x
      = -expCubeFrame 1 x := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expCubeFrame_zero_one]
  have h20 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 2) (expCubeFrame 0) x = 0 := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expCubeFrame_zero_two, neg_zero]
  have h21 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expCubeFrame 2) (expCubeFrame 1) x = 0 := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expCubeFrame_one_two, neg_zero]
  unfold structureFunction
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, VectorField.mlieBracket_self,
      Pi.zero_apply, map_zero, map_neg, h10, h20, h21, mlieBracket_expCubeFrame_zero_one,
      mlieBracket_expCubeFrame_zero_two, mlieBracket_expCubeFrame_one_two,
      IsLocalFrameOn.coeff_self isLocalFrameOn_expCubeFrame hx] <;>
    fin_cases k <;> simp

/-- The divergences of the fields of `Manifold.expCubeFrame` for the volume of the frame: `-1`
for the first field and `0` for the other two. -/
theorem frameDivergence_expCubeFrame (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_expCubeFrame i x = if i = 0 then -1 else 0 := by
  unfold frameDivergence
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [structureFunction_expCubeFrame]

/-- The density of the volume of `Manifold.expCubeFrame` with respect to Lebesgue measure. -/
def expCubeDensity (x : Fin 3 → ℝ) : ℝ := Real.exp (-Real.arctan (x 0)) * cubeDensity x

/-- The density of the exponential frame on the cube is positive. -/
theorem expCubeDensity_pos (x : Fin 3 → ℝ) : 0 < expCubeDensity x :=
  mul_pos (Real.exp_pos _) (cubeDensity_pos x)

/-- The density of the exponential frame on the cube is continuous. -/
theorem continuous_expCubeDensity : Continuous expCubeDensity :=
  (Real.continuous_exp.comp (Real.continuous_arctan.comp (continuous_apply 0)).neg).mul
    continuous_cubeDensity

/-- The density of the exponential frame on the cube is integrable. -/
theorem integrable_expCubeDensity : Integrable expCubeDensity := by
  refine (integrable_cubeDensity.const_mul (Real.exp (Real.pi / 2))).mono'
    continuous_expCubeDensity.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (expCubeDensity_pos x).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (cubeDensity_pos x).le
  linarith [Real.neg_pi_div_two_lt_arctan (x 0)]

/-- The volume of `Manifold.expCubeFrame` has the density
`exp (-arctan (x 0)) ∏ i, 1 / (1 + (x i)²)`. -/
theorem frameVolume_expCubeFrame :
    frameVolume expCubeFrame =
      volume.withDensity fun x => ENNReal.ofReal (expCubeDensity x) := by
  unfold expCubeFrame
  rw [frameVolume_diagFrame]
  congr 1
  funext x
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  simp only [Fin.isValue, zero_ne_one, if_false, if_true, h2]
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [expCubeDensity, cubeDensity, Fin.prod_univ_three, Real.exp_neg]
  field_simp

/-- The exponential frame on the cube has finite volume. -/
instance isFiniteMeasure_frameVolume_expCubeFrame :
    IsFiniteMeasure (frameVolume expCubeFrame) := by
  rw [frameVolume_expCubeFrame]
  exact isFiniteMeasure_withDensity_ofReal integrable_expCubeDensity.2

/-- The volume of the exponential frame on the cube is not the zero measure. -/
theorem frameVolume_expCubeFrame_ne_zero : frameVolume expCubeFrame ≠ 0 := by
  intro h
  have h2 : frameVolume expCubeFrame univ = 0 := by rw [h]; rfl
  rw [frameVolume_expCubeFrame, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_expCubeDensity
      (ae_of_all _ fun x => (expCubeDensity_pos x).le), ENNReal.ofReal_eq_zero] at h2
  have h3 : 0 < ∫ x, expCubeDensity x :=
    (integral_pos_iff_support_of_nonneg (fun x => (expCubeDensity_pos x).le)
      integrable_expCubeDensity).mpr (by
        have hs : Function.support expCubeDensity = univ :=
          eq_univ_of_forall fun x => Function.mem_support.mpr (expCubeDensity_pos x).ne'
        rw [hs]
        simp)
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrability for the volume of `Manifold.expCubeFrame`, in terms of Lebesgue measure. -/
theorem integrable_expCubeFrame_iff {g : (Fin 3 → ℝ) → V} :
    Integrable g (frameVolume expCubeFrame) ↔ Integrable fun x => expCubeDensity x • g x := by
  rw [frameVolume_expCubeFrame, integrable_withDensity_iff_integrable_smul'
    (continuous_expCubeDensity.measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (expCubeDensity_pos _).le]

/-- Integrals for the volume of `Manifold.expCubeFrame`, in terms of Lebesgue measure. -/
theorem integral_expCubeFrame (g : (Fin 3 → ℝ) → V) :
    ∫ x, g x ∂frameVolume expCubeFrame = ∫ x, expCubeDensity x • g x := by
  rw [frameVolume_expCubeFrame, integral_withDensity_eq_integral_toReal_smul
    (continuous_expCubeDensity.measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (expCubeDensity_pos _).le]

/-- The derivative along a field of `Manifold.expCubeFrame`. -/
theorem frameDeriv_expCubeFrame (i : Fin 3) (f : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) :
    frameDeriv expCubeFrame i f x =
      (if i = 1 then Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2) else 1 + x i ^ 2) •
        fderiv ℝ f x (Pi.single i 1) := by
  rw [frameDeriv, mfderiv_eq_fderiv, expCubeFrame, diagFrame_apply]
  exact (fderiv ℝ f x).map_smul _ _

/-- The weight of the `i`-th field of `Manifold.expCubeFrame`: the density of the volume of the
frame times the coefficient of the field. -/
def expCubeWeight (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  expCubeDensity x *
    (if i = 1 then Real.exp (Real.arctan (x 0)) * (1 + x 1 ^ 2) else 1 + x i ^ 2)

/-- The density of the exponential frame on the cube is smooth. -/
theorem contDiff_expCubeDensity : ContDiff ℝ ∞ expCubeDensity :=
  (Real.contDiff_exp.comp (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)).neg).mul
    contDiff_cubeDensity

/-- The weight `Manifold.expCubeWeight` is smooth. -/
theorem contDiff_expCubeWeight (i : Fin 3) : ContDiff ℝ ∞ (expCubeWeight i) :=
  contDiff_expCubeDensity.mul (contDiff_expCubeFrame_coeff i)

/-- The derivative of the weight of the `i`-th field of `Manifold.expCubeFrame` along the `i`-th
coordinate is the density of the volume times the divergence of the field. -/
theorem fderiv_expCubeWeight (i : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (expCubeWeight i) x (Pi.single i 1) =
      expCubeDensity x * frameDivergence isLocalFrameOn_expCubeFrame i x := by
  have hd : DifferentiableAt ℝ (expCubeWeight i) x :=
    ((contDiff_expCubeWeight i).differentiable (by simp)).differentiableAt
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv, frameDivergence_expCubeFrame]
  fin_cases i
  · have hline : ∀ t : ℝ, expCubeWeight 0 (x + t • Pi.single 0 1) =
        Real.exp (-Real.arctan (x 0 + t)) * ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹) := by
      intro t
      unfold expCubeWeight expCubeDensity cubeDensity
      simp [Fin.prod_univ_three]
      field_simp
    have h1 : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := (hasDerivAt_id 0).const_add (x 0)
    have h2 := (Real.hasDerivAt_arctan (x 0 + 0)).comp 0 h1
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-Real.arctan (x 0 + t)) *
        ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹))
        (Real.exp (-Real.arctan (x 0 + 0)) * -(1 / (1 + (x 0 + 0) ^ 2) * 1) *
          ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹)) 0 :=
      (h2.neg.exp).mul_const ((1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹)
    simp only [Fin.zero_eta, hline]
    rw [h3.deriv]
    unfold expCubeDensity cubeDensity
    simp [Fin.prod_univ_three]
    field_simp
  · have hline : ∀ t : ℝ, expCubeWeight 1 (x + t • Pi.single 1 1) = expCubeWeight 1 x := by
      intro t
      unfold expCubeWeight expCubeDensity cubeDensity
      simp [Fin.prod_univ_three]
      field_simp
    simp only [Fin.mk_one, hline]
    simp
  · have hline : ∀ t : ℝ, expCubeWeight 2 (x + t • Pi.single 2 1) = expCubeWeight 2 x := by
      intro t
      unfold expCubeWeight expCubeDensity cubeDensity
      simp [Fin.prod_univ_three]
      field_simp
    simp only [Fin.reduceFinMk, hline]
    simp

/-- **Classical derivatives are weak derivatives, for a frame of finite volume whose fields do
not commute.**  On the exponential frame on the cube a continuously differentiable function has
its derivative along each frame field as weak derivative: integration by parts, with the
divergence `-1` of the first field. -/
theorem isWeakFrameDeriv_expCubeFrame [CompleteSpace V] {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_expCubeFrame i f (frameDeriv expCubeFrame i f) := by
  intro w hw hc
  have hw' : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp hw
  have hwd : Differentiable ℝ w := hw'.differentiable (by simp)
  have hrd : Differentiable ℝ (expCubeWeight i) :=
    (contDiff_expCubeWeight i).differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hA : (fun x => expCubeDensity x • (w x • frameDeriv expCubeFrame i f x)) =
      fun x => (expCubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) := by
    funext x
    rw [frameDeriv_expCubeFrame, smul_smul, smul_smul, expCubeWeight]
    congr 1
    ring
  have hB : (fun x => expCubeDensity x • ((frameDeriv expCubeFrame i w x +
      frameDivergence isLocalFrameOn_expCubeFrame i x * w x) • f x)) =
      fun x => fderiv ℝ (fun y => expCubeWeight i y * w y) x (Pi.single i 1) • f x := by
    funext x
    rw [smul_smul, fderiv_fun_mul (hrd x) (hwd x), add_apply, smul_apply, smul_apply,
      fderiv_expCubeWeight, smul_eq_mul, smul_eq_mul, frameDeriv_expCubeFrame, smul_eq_mul]
    congr 1
    unfold expCubeWeight
    ring
  have cA : Continuous fun x => (expCubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (((contDiff_expCubeWeight i).continuous.mul hw'.continuous)).smul
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sA : HasCompactSupport fun x =>
      (expCubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (hc.mul_left (f := expCubeWeight i)).smul_right
  have iA : Integrable fun x => (expCubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    cA.integrable_of_hasCompactSupport sA
  have cB : Continuous fun x =>
      fderiv ℝ (fun y => expCubeWeight i y * w y) x (Pi.single i 1) • f x :=
    ((((contDiff_expCubeWeight i).mul hw').continuous_fderiv (by simp)).clm_apply
      continuous_const).smul hf.continuous
  have sB : HasCompactSupport fun x =>
      fderiv ℝ (fun y => expCubeWeight i y * w y) x (Pi.single i 1) • f x :=
    ((hc.mul_left (f := expCubeWeight i)).fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_right
  have iB : Integrable fun x =>
      fderiv ℝ (fun y => expCubeWeight i y * w y) x (Pi.single i 1) • f x :=
    cB.integrable_of_hasCompactSupport sB
  have iC : Integrable fun x => (expCubeWeight i x * w x) • f x :=
    (((contDiff_expCubeWeight i).continuous.mul hw'.continuous).smul
      hf.continuous).integrable_of_hasCompactSupport
        (hc.mul_left (f := expCubeWeight i)).smul_right
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_expCubeFrame_iff, hA]
    exact iA
  · rw [integrable_expCubeFrame_iff, hB]
    exact iB
  · rw [integral_expCubeFrame, integral_expCubeFrame, hA, hB]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable iB iA iC
      (fun x _ => (hrd x).mul (hwd x)) fun x _ => hfd x

/-- On the exponential frame on the cube the zero function is a weak derivative of every
constant function. -/
theorem isWeakFrameDeriv_expCubeFrame_const [CompleteSpace V] (c : V) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_expCubeFrame i (fun _ => c) fun _ => 0 := by
  have h := isWeakFrameDeriv_expCubeFrame
    (contDiff_const : ContDiff ℝ 1 fun _ : Fin 3 → ℝ => c) i
  have h0 : frameDeriv expCubeFrame i (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := by
    funext x
    rw [frameDeriv_expCubeFrame]
    simp
  rwa [h0] at h

end Manifold
