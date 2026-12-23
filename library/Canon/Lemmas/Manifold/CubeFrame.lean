/-
The volume of a frame on a vector space, and the flat cube: a frame of finite volume on the space
of triples of real numbers with its Sobolev functions.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.WeakFrameDeriv

/-!
# The volume of a frame on a vector space, and the flat cube

On a vector space, which is a manifold with one chart, the volume `Manifold.frameVolume` of a
family of vector fields has the density `1 / vol (parallelepiped of the family)` with respect to
any additive Haar measure (`Manifold.frameVolume_modelSpace_eq`); for multiples
`s i • ∂/∂(x i)` of the coordinate fields of `Fin 3 → ℝ` the density is `1 / |s 0 * s 1 * s 2|`
(`Manifold.frameVolume_diagFrame`).

The frame `Manifold.cubeFrame` of the fields `(1 + (x i)²) ∂/∂(x i)` on `Fin 3 → ℝ` is the
constant frame of the open cube of side `π` in the coordinates `θ i = arctan (x i)`: its fields
commute and are divergence free, and its volume is finite, equal to `π ^ 3`.  It serves as a
model of a three-manifold of finite volume with a frame:

* continuously differentiable functions have their derivatives along the frame as weak
  derivatives (`Manifold.isWeakFrameDeriv_cubeFrame`, integration by parts);
* constants and the phases `Manifold.cubePhase k = exp (i k θ 0)` belong to every Sobolev class
  (`Manifold.memFrameL2Sobolev_cubeFrame_const`, `Manifold.memFrameL2Sobolev_cubePhase`).
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Module

noncomputable section

namespace Manifold

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- On a vector space the volume of a family of vector fields in any chart is the measure with
density the inverse of the volume of the parallelepiped spanned by the family. -/
theorem chartVolume_modelSpace (e : ι → E → E) (x₀ : E) :
    chartVolume (I := 𝓘(ℝ, E)) e x₀ =
      ((finBasis ℝ E).addHaar).withDensity fun y =>
        ((finBasis ℝ E).addHaar (parallelepiped fun i => e i y))⁻¹ := by
  unfold chartVolume
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_target, Measure.restrict_univ]
  rw [Measure.map_id]
  congr 1
  funext y
  congr 3
  funext i
  rw [tangentCoordChange_modelSpace_eq_id]
  rfl

/-- On a vector space the volume of a family of vector fields is the measure with density the
inverse of the volume of the parallelepiped spanned by the family. -/
theorem frameVolume_modelSpace (e : ι → E → E) :
    frameVolume (I := 𝓘(ℝ, E)) e =
      ((finBasis ℝ E).addHaar).withDensity fun y =>
        ((finBasis ℝ E).addHaar (parallelepiped fun i => e i y))⁻¹ := by
  unfold frameVolume
  simp only [chartVolume_modelSpace]
  exact ciSup_const

/-- On a vector space the volume of a family of vector fields can be computed with any additive
Haar measure: it does not depend on the normalisation of Lebesgue measure. -/
theorem frameVolume_modelSpace_eq (μ : Measure E) [μ.IsAddHaarMeasure] (e : ι → E → E) :
    frameVolume (I := 𝓘(ℝ, E)) e =
      μ.withDensity fun y => (μ (parallelepiped fun i => e i y))⁻¹ := by
  rw [frameVolume_modelSpace]
  set ν := (finBasis ℝ E).addHaar
  have h := Measure.isAddLeftInvariant_eq_smul ν μ
  have hc := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  set c := Measure.addHaarScalarFactor ν μ
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  rw [h, ENNReal.smul_def, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  congr 1
  funext y
  simp only [Measure.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul]

end ModelSpace

/-- The volume of the box spanned by multiples of the coordinate vectors. -/
theorem volume_parallelepiped_smul_single (a : Fin 3 → ℝ) :
    volume (parallelepiped fun i => (a i • Pi.single i 1 : Fin 3 → ℝ)) =
      ENNReal.ofReal |a 0 * a 1 * a 2| := by
  have h : (fun i => (a i • Pi.single i 1 : Fin 3 → ℝ)) = fun i => Pi.single i (a i) := by
    funext i
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h2 : ∀ i, ((0 : Fin 3 → ℝ) ⊔ a) i - ((0 : Fin 3 → ℝ) ⊓ a) i = |a i| := by
    intro i
    simp only [Pi.sup_apply, Pi.inf_apply, Pi.zero_apply]
    rcases le_total 0 (a i) with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, abs_of_nonneg h, sub_zero]
    · rw [sup_of_le_left h, inf_of_le_right h, abs_of_nonpos h, zero_sub]
  rw [h, parallelepiped_single, uIcc, Real.volume_Icc_pi, Fin.prod_univ_three, h2, h2, h2,
    abs_mul, abs_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

/-- The volume of a frame of multiples `s i • ∂/∂(x i)` of the coordinate fields has the density
`1 / |s 0 * s 1 * s 2|` with respect to Lebesgue measure. -/
theorem frameVolume_diagFrame (s : Fin 3 → (Fin 3 → ℝ) → ℝ) :
    frameVolume (diagFrame s) =
      volume.withDensity fun x => (ENNReal.ofReal |s 0 x * s 1 x * s 2 x|)⁻¹ := by
  have h := frameVolume_modelSpace_eq (volume : Measure (Fin 3 → ℝ))
    (fun i x => (s i x • Pi.single i 1 : Fin 3 → ℝ))
  simp only [volume_parallelepiped_smul_single] at h
  exact h

/-! ### The flat cube -/

/-- The frame `(1 + (x i)²) ∂/∂(x i)` on `Fin 3 → ℝ`.  In the coordinates `θ i = arctan (x i)`
it is the frame of the coordinate fields on the open cube of side `π`, so it is orthonormal for a
flat metric of finite volume `π ^ 3`. -/
def cubeFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame fun i x => 1 + x i ^ 2

/-- The value of a field of `Manifold.cubeFrame` as a vector of `Fin 3 → ℝ`. -/
theorem cubeFrame_apply (i : Fin 3) (x : Fin 3 → ℝ) :
    cubeFrame i x = ((1 + x i ^ 2) • Pi.single i 1 : Fin 3 → ℝ) := rfl

/-- The fields `(1 + (x i)²) ∂/∂(x i)` form a smooth frame. -/
theorem isLocalFrameOn_cubeFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ cubeFrame univ :=
  isLocalFrameOn_diagFrame _ (fun i x => by positivity)
    fun i => contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)

/-- The density of the volume of `Manifold.cubeFrame` with respect to Lebesgue measure. -/
def cubeDensity (x : Fin 3 → ℝ) : ℝ := ∏ i, (1 + x i ^ 2)⁻¹

/-- The density of the flat cube is positive. -/
theorem cubeDensity_pos (x : Fin 3 → ℝ) : 0 < cubeDensity x :=
  Finset.prod_pos fun i _ => by positivity

/-- The density of the flat cube is continuous. -/
theorem continuous_cubeDensity : Continuous cubeDensity := by
  unfold cubeDensity
  refine continuous_finsetProd _ fun i _ => Continuous.inv₀ (by fun_prop) fun x => ?_
  positivity

/-- The density of the flat cube is integrable. -/
theorem integrable_cubeDensity : Integrable cubeDensity :=
  Integrable.fintype_prod (f := fun _ t => (1 + t ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq

/-- The volume of `Manifold.cubeFrame` has the density `∏ i, 1 / (1 + (x i)²)`. -/
theorem frameVolume_cubeFrame :
    frameVolume cubeFrame = volume.withDensity fun x => ENNReal.ofReal (cubeDensity x) := by
  unfold cubeFrame
  rw [frameVolume_diagFrame]
  congr 1
  funext x
  rw [cubeDensity, Fin.prod_univ_three, abs_of_pos (by positivity), ← mul_inv, ← mul_inv,
    ENNReal.ofReal_inv_of_pos (by positivity)]

/-- The flat cube has finite volume. -/
instance isFiniteMeasure_frameVolume_cubeFrame : IsFiniteMeasure (frameVolume cubeFrame) := by
  rw [frameVolume_cubeFrame]
  exact isFiniteMeasure_withDensity_ofReal integrable_cubeDensity.2

/-- The total volume of `Manifold.cubeFrame` is `π ^ 3`, the volume of a cube of side `π`. -/
theorem frameVolume_cubeFrame_univ :
    frameVolume cubeFrame univ = ENNReal.ofReal (Real.pi ^ 3) := by
  rw [frameVolume_cubeFrame, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_cubeDensity
      (ae_of_all _ fun x => (cubeDensity_pos x).le)]
  congr 1
  unfold cubeDensity
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => (1 + t ^ 2)⁻¹),
    integral_univ_inv_one_add_sq]
  simp

/-- The volume of the flat cube is not the zero measure. -/
theorem frameVolume_cubeFrame_ne_zero : frameVolume cubeFrame ≠ 0 := by
  intro h
  have h2 := frameVolume_cubeFrame_univ
  rw [h] at h2
  simp only [Measure.coe_zero, Pi.zero_apply] at h2
  exact (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < Real.pi ^ 3)).ne h2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Integrability for the volume of `Manifold.cubeFrame`, in terms of Lebesgue measure. -/
theorem integrable_cubeFrame_iff {g : (Fin 3 → ℝ) → V} :
    Integrable g (frameVolume cubeFrame) ↔ Integrable fun x => cubeDensity x • g x := by
  rw [frameVolume_cubeFrame, integrable_withDensity_iff_integrable_smul'
    (continuous_cubeDensity.measurable.ennreal_ofReal) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (cubeDensity_pos _).le]

/-- Integrals for the volume of `Manifold.cubeFrame`, in terms of Lebesgue measure. -/
theorem integral_cubeFrame (g : (Fin 3 → ℝ) → V) :
    ∫ x, g x ∂frameVolume cubeFrame = ∫ x, cubeDensity x • g x := by
  rw [frameVolume_cubeFrame, integral_withDensity_eq_integral_toReal_smul
    (continuous_cubeDensity.measurable.ennreal_ofReal) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (cubeDensity_pos _).le]

/-- The derivative of `1 + (x k)²`. -/
theorem fderiv_one_add_sq (k : Fin 3) (x v : Fin 3 → ℝ) :
    fderiv ℝ (fun y : Fin 3 → ℝ => 1 + y k ^ 2) x v = 2 * x k * v k := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y k)
      (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ) x := hasFDerivAt_apply k x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => 1 + y k ^ 2)
      (x k • (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        x k • (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
    have h2 := (h0.mul h0).const_add 1
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [h1.fderiv]
  simp
  ring

/-- The fields of `Manifold.cubeFrame` commute. -/
theorem mlieBracket_cubeFrame (i j : Fin 3) (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (cubeFrame i) (cubeFrame j) x = 0 := by
  rw [cubeFrame, mlieBracket_diagFrame _
    (fun i => contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2))]
  rw [fderiv_one_add_sq, fderiv_one_add_sq]
  rcases eq_or_ne i j with rfl | hij
  · exact sub_self _
  · simp [hij, hij.symm]
    rfl

/-- The structure functions of `Manifold.cubeFrame` vanish. -/
theorem structureFunction_cubeFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_cubeFrame i j k x = 0 := by
  rw [structureFunction, mlieBracket_cubeFrame, map_zero]

/-- The fields of `Manifold.cubeFrame` are divergence free. -/
theorem frameDivergence_cubeFrame (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_cubeFrame i x = 0 := by
  simp [frameDivergence, structureFunction_cubeFrame]

/-- The derivative along a field of `Manifold.cubeFrame`. -/
theorem frameDeriv_cubeFrame (i : Fin 3) (f : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame i f x = (1 + x i ^ 2) • fderiv ℝ f x (Pi.single i 1) := by
  rw [frameDeriv, mfderiv_eq_fderiv, cubeFrame_apply]
  exact (fderiv ℝ f x).map_smul _ _

/-- The weight `cubeDensity x * (1 + (x i)²)`, which does not depend on `x i`. -/
def cubeWeight (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := cubeDensity x * (1 + x i ^ 2)

/-- The density of the flat cube is smooth. -/
theorem contDiff_cubeDensity : ContDiff ℝ ∞ cubeDensity := by
  unfold cubeDensity
  refine contDiff_prod fun i _ => ContDiff.inv ?_ fun x => ?_
  · exact contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)
  · positivity

/-- The weight `Manifold.cubeWeight` is smooth. -/
theorem contDiff_cubeWeight (i : Fin 3) : ContDiff ℝ ∞ (cubeWeight i) :=
  contDiff_cubeDensity.mul (contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2))

/-- The weight `Manifold.cubeWeight i` is constant along the `i`-th coordinate. -/
theorem cubeWeight_add_smul_single (i : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) :
    cubeWeight i (x + t • Pi.single i 1) = cubeWeight i x := by
  unfold cubeWeight cubeDensity
  fin_cases i <;> simp [Fin.prod_univ_three] <;> field_simp

/-- The derivative of `Manifold.cubeWeight i` along the `i`-th coordinate vanishes. -/
theorem fderiv_cubeWeight (i : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (cubeWeight i) x (Pi.single i 1) = 0 := by
  have hd : DifferentiableAt ℝ (cubeWeight i) x :=
    ((contDiff_cubeWeight i).differentiable (by simp)).differentiableAt
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
  simp only [cubeWeight_add_smul_single]
  exact deriv_const _ _

/-- On the flat cube a continuously differentiable function has its derivative along a frame
field as weak derivative: integration by parts. -/
theorem isWeakFrameDeriv_cubeFrame [CompleteSpace V] {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_cubeFrame i f (frameDeriv cubeFrame i f) := by
  intro w hw hc
  have hw' : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp hw
  have hwd : Differentiable ℝ w := hw'.differentiable (by simp)
  have hrd : Differentiable ℝ (cubeWeight i) := (contDiff_cubeWeight i).differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hA : (fun x => cubeDensity x • (w x • frameDeriv cubeFrame i f x)) =
      fun x => (cubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) := by
    funext x
    rw [frameDeriv_cubeFrame, smul_smul, smul_smul, cubeWeight]
    congr 1
    ring
  have hB : (fun x => cubeDensity x • ((frameDeriv cubeFrame i w x +
      frameDivergence isLocalFrameOn_cubeFrame i x * w x) • f x)) =
      fun x => fderiv ℝ (fun y => cubeWeight i y * w y) x (Pi.single i 1) • f x := by
    funext x
    rw [frameDeriv_cubeFrame, frameDivergence_cubeFrame, zero_mul, add_zero, smul_smul,
      fderiv_fun_mul (hrd x) (hwd x), add_apply, smul_apply, smul_apply, fderiv_cubeWeight,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, cubeWeight]
    congr 1
    ring
  have cA : Continuous fun x => (cubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (((contDiff_cubeWeight i).continuous.mul hw'.continuous)).smul
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sA : HasCompactSupport fun x => (cubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (hc.mul_left (f := cubeWeight i)).smul_right
  have iA : Integrable fun x => (cubeWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    cA.integrable_of_hasCompactSupport sA
  have cB : Continuous fun x =>
      fderiv ℝ (fun y => cubeWeight i y * w y) x (Pi.single i 1) • f x :=
    ((((contDiff_cubeWeight i).mul hw').continuous_fderiv (by simp)).clm_apply
      continuous_const).smul hf.continuous
  have sB : HasCompactSupport fun x =>
      fderiv ℝ (fun y => cubeWeight i y * w y) x (Pi.single i 1) • f x :=
    ((hc.mul_left (f := cubeWeight i)).fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_right
  have iB : Integrable fun x =>
      fderiv ℝ (fun y => cubeWeight i y * w y) x (Pi.single i 1) • f x :=
    cB.integrable_of_hasCompactSupport sB
  have iC : Integrable fun x => (cubeWeight i x * w x) • f x :=
    (((contDiff_cubeWeight i).continuous.mul hw'.continuous).smul
      hf.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := cubeWeight i)).smul_right
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_cubeFrame_iff, hA]
    exact iA
  · rw [integrable_cubeFrame_iff, hB]
    exact iB
  · rw [integral_cubeFrame, integral_cubeFrame, hA, hB]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable iB iA iC
      (fun x _ => (hrd x).mul (hwd x)) fun x _ => hfd x


/-- On the flat cube the zero function is a weak derivative of every constant function. -/
theorem isWeakFrameDeriv_cubeFrame_const [CompleteSpace V] (c : V) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_cubeFrame i (fun _ => c) fun _ => 0 := by
  have h := isWeakFrameDeriv_cubeFrame (contDiff_const : ContDiff ℝ 1 fun _ : Fin 3 → ℝ => c) i
  have h0 : frameDeriv cubeFrame i (fun _ : Fin 3 → ℝ => c) = fun _ => 0 := by
    funext x
    rw [frameDeriv_cubeFrame]
    simp
  rwa [h0] at h

/-- Constant functions belong to every Sobolev class of the flat cube. -/
theorem memFrameL2Sobolev_cubeFrame_const [CompleteSpace V] (k : ℕ) (c : V) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame k fun _ => c := by
  induction k generalizing c with
  | zero => exact memLp_const c
  | succ k ih =>
    exact ⟨memLp_const c, fun _ _ => 0, fun i => ⟨isWeakFrameDeriv_cubeFrame_const c i, ih 0⟩⟩

/-- The phase `exp (i k θ)` on the flat cube, for the flat coordinate `θ = arctan (x 0)`. -/
def cubePhase (k : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((k * Real.arctan (x 0) : ℝ) : ℂ) * Complex.I)

/-- The phase has modulus one. -/
theorem norm_cubePhase (k : ℝ) (x : Fin 3 → ℝ) : ‖cubePhase k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The phase does not vanish. -/
theorem cubePhase_ne_zero (k : ℝ) (x : Fin 3 → ℝ) : cubePhase k x ≠ 0 :=
  Complex.exp_ne_zero _

/-- The inverse of the phase `exp (i k θ)` is the phase `exp (-i k θ)`. -/
theorem cubePhase_inv (k : ℝ) (x : Fin 3 → ℝ) : (cubePhase k x)⁻¹ = cubePhase (-k) x := by
  rw [cubePhase, cubePhase, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The phase with `k = 0` is the constant `1`. -/
theorem cubePhase_zero (x : Fin 3 → ℝ) : cubePhase 0 x = 1 := by
  simp [cubePhase]

/-- The phase is smooth. -/
theorem contDiff_cubePhase (k : ℝ) : ContDiff ℝ ∞ (cubePhase k) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)))).mul contDiff_const)

/-- The derivative of the phase along the first field of the flat cube: `e₀ γ = i k γ`. -/
theorem frameDeriv_cubePhase_zero (k : ℝ) (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame 0 (cubePhase k) x = (k * Complex.I) * cubePhase k x := by
  have hd : DifferentiableAt ℝ (cubePhase k) x :=
    ((contDiff_cubePhase k).differentiable (by simp)).differentiableAt
  rw [frameDeriv_cubeFrame, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  have h1 : HasDerivAt (fun t : ℝ => Real.arctan (x 0 + t)) (1 / (1 + x 0 ^ 2)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).arctan
    simpa using h
  have h2 := (((h1.const_mul k).ofReal_comp).mul_const Complex.I).cexp
  have h3 : (fun t : ℝ => cubePhase k (x + t • Pi.single 0 1)) =
      fun t : ℝ => Complex.exp (((k * Real.arctan (x 0 + t) : ℝ) : ℂ) * Complex.I) := by
    funext t
    simp [cubePhase]
  rw [h3, h2.deriv]
  simp only [add_zero, cubePhase, Complex.real_smul]
  push_cast
  have hx : ((1 : ℂ) + (x 0 : ℂ) ^ 2) ≠ 0 := by
    have h : (0 : ℝ) < 1 + x 0 ^ 2 := by positivity
    exact_mod_cast h.ne'
  field_simp

/-- The derivatives of the phase along the other fields of the flat cube vanish. -/
theorem frameDeriv_cubePhase_of_ne_zero (k : ℝ) {i : Fin 3} (hi : i ≠ 0) (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame i (cubePhase k) x = 0 := by
  have hd : DifferentiableAt ℝ (cubePhase k) x :=
    ((contDiff_cubePhase k).differentiable (by simp)).differentiableAt
  rw [frameDeriv_cubeFrame, ← hd.lineDeriv_eq_fderiv, lineDeriv]
  have h3 : (fun t : ℝ => cubePhase k (x + t • Pi.single i 1)) = fun _ => cubePhase k x := by
    funext t
    simp [cubePhase, hi.symm]
  rw [h3, deriv_const, smul_zero]

/-- The logarithmic derivative of the phase along the frame of the flat cube: the imaginary part
of `γ⁻¹ (e i γ)` is `k` for `i = 0` and `0` otherwise. -/
theorem im_inv_mul_frameDeriv_cubePhase (k : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    ((cubePhase k x)⁻¹ * frameDeriv cubeFrame i (cubePhase k) x).im = if i = 0 then k else 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [frameDeriv_cubePhase_zero, if_pos rfl, mul_comm (k * Complex.I : ℂ), ← mul_assoc,
      inv_mul_cancel₀ (cubePhase_ne_zero k x), one_mul]
    simp
  · rw [frameDeriv_cubePhase_of_ne_zero k hi, if_neg hi, mul_zero, Complex.zero_im]

/-- The multiples of the phase belong to every Sobolev class of the flat cube. -/
theorem memFrameL2Sobolev_cubePhase (n : ℕ) (k : ℝ) (c : ℂ) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame n fun x => c * cubePhase k x := by
  have hL : ∀ c : ℂ, MemLp (fun x => c * cubePhase k x) 2 (frameVolume cubeFrame) := fun c =>
    MemLp.of_bound (contDiff_const.mul (contDiff_cubePhase k)).continuous.aestronglyMeasurable ‖c‖
      (ae_of_all _ fun x => by rw [norm_mul, norm_cubePhase, mul_one])
  induction n generalizing c with
  | zero => exact hL c
  | succ n ih =>
    refine ⟨hL c, fun i x => if i = 0 then (c * (k * Complex.I)) * cubePhase k x else 0,
      fun i => ⟨?_, ?_⟩⟩
    · have h := (isWeakFrameDeriv_cubeFrame ((contDiff_cubePhase k).of_le (by simp)) i).clm_comp
        (ContinuousLinearMap.mul ℝ ℂ c)
      have h0 : (fun x => ContinuousLinearMap.mul ℝ ℂ c (frameDeriv cubeFrame i (cubePhase k) x)) =
          fun x => if i = 0 then (c * (k * Complex.I)) * cubePhase k x else 0 := by
        funext x
        by_cases hi : i = 0
        · subst hi
          rw [frameDeriv_cubePhase_zero, if_pos rfl, ContinuousLinearMap.mul_apply']
          ring
        · rw [frameDeriv_cubePhase_of_ne_zero k hi, if_neg hi, map_zero]
      rw [h0] at h
      exact h
    · by_cases hi : i = 0
      · simp only [hi, if_true]
        exact ih _
      · simp only [hi, if_false]
        exact memFrameL2Sobolev_cubeFrame_const n 0

end Manifold
