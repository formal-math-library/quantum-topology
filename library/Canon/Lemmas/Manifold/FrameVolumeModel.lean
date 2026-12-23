/-
The volume measure of a frame of vector fields on a vector space.
-/
import Canon.Manifold.FrameCalculus
import Canon.Manifold.FrameVolume
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The volume of a frame on a vector space

A finite-dimensional real vector space `E` is a manifold over itself with one chart, the
identity.  For a family `e` of vector fields on it, the measure `Manifold.frameVolume e` has the
density `1 / μ (P x)` with respect to any additive Haar measure `μ` of `E`, where `P x` is the
parallelepiped spanned by the vectors `e i x`; the outcome does not depend on `μ`.

For the frames `Manifold.diagFrame s` of multiples `s i • ∂/∂(x i)` of the coordinate fields on
`Fin 3 → ℝ` the density with respect to Lebesgue measure is `1 / |s 0 * s 1 * s 2|`.

## Main results

* `Manifold.frameVolume_vectorSpace`: the density formula on a vector space.
* `Manifold.frameVolume_diagFrame_prod`: the volume of a frame of multiples of the coordinate
  fields.
* `Manifold.frameVolume_stdFrame`: the coordinate frame of `Fin 3 → ℝ` has Lebesgue measure as
  its volume.
* `Manifold.frameDeriv_stdFrame_apply`, `Manifold.frameDivergence_stdFrame_eq_zero`: derivatives
  along the coordinate frame are partial derivatives, and its fields have divergence zero.
* `Manifold.frameVolume_expFrame`, `Manifold.frameDivergence_expFrame_eq`: the frame
  `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` has the volume `exp (-x 0) dx`, and its first field
  has divergence `-1`.
* `Manifold.integral_smul_frameDeriv_expFrame`: integration by parts along the fields of this
  frame, with the divergence term.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- On a vector space, in its single chart, the chart volume of a family of vector fields has
the inverse of the volume of the parallelepiped spanned by the family as its density. -/
theorem chartVolume_vectorSpace (e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) (x₀ : E) :
    chartVolume e x₀ = ((finBasis ℝ E).addHaar).withDensity
      fun y => ((finBasis ℝ E).addHaar (parallelepiped fun i => (e i y : E)))⁻¹ := by
  unfold chartVolume
  have h1 : (extChartAt 𝓘(ℝ, E) x₀).symm = (id : E → E) := by
    rw [extChartAt_model_space_eq_id]; rfl
  have h2 : (extChartAt 𝓘(ℝ, E) x₀).target = univ := by
    rw [extChartAt_model_space_eq_id]; rfl
  simp only [h1, h2, Measure.restrict_univ, id_eq]
  rw [Measure.map_id]
  congr 1
  funext y
  congr 3
  funext i
  exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := x₀) (z := y)
    (by rw [extChartAt_model_space_eq_id]; exact mem_univ y)

/-- The measure with density the inverse of the volume of a field of parallelepipeds does not
depend on the additive Haar measure used for both. -/
theorem withDensity_inv_parallelepiped_eq (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] (e : ι → E → E) :
    ν.withDensity (fun y => (ν (parallelepiped fun i => e i y))⁻¹) =
      μ.withDensity (fun y => (μ (parallelepiped fun i => e i y))⁻¹) := by
  obtain ⟨c, hc0, hctop, hμ⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν := by
    refine ⟨μ (finBasis ℝ E).parallelepiped / ν (finBasis ℝ E).parallelepiped, ?_, ?_, ?_⟩
    · exact ENNReal.div_ne_zero.mpr ⟨(Measure.measure_pos_of_nonempty_interior μ
        (finBasis ℝ E).parallelepiped.interior_nonempty).ne',
        (finBasis ℝ E).parallelepiped.isCompact.measure_lt_top.ne⟩
    · exact ENNReal.div_ne_top (finBasis ℝ E).parallelepiped.isCompact.measure_lt_top.ne
        (Measure.measure_pos_of_nonempty_interior ν
          (finBasis ℝ E).parallelepiped.interior_nonempty).ne'
    · have h1 := Measure.addHaarMeasure_unique μ (finBasis ℝ E).parallelepiped
      have h2 := Measure.addHaarMeasure_unique ν (finBasis ℝ E).parallelepiped
      have hν0 := (Measure.measure_pos_of_nonempty_interior ν
        (finBasis ℝ E).parallelepiped.interior_nonempty).ne'
      have hνtop := (finBasis ℝ E).parallelepiped.isCompact.measure_lt_top (μ := ν) |>.ne
      calc μ = μ (finBasis ℝ E).parallelepiped •
            Measure.addHaarMeasure (finBasis ℝ E).parallelepiped := h1
        _ = (μ (finBasis ℝ E).parallelepiped / ν (finBasis ℝ E).parallelepiped) •
            (ν (finBasis ℝ E).parallelepiped •
              Measure.addHaarMeasure (finBasis ℝ E).parallelepiped) := by
          rw [smul_smul, ENNReal.div_mul_cancel hν0 hνtop]
        _ = (μ (finBasis ℝ E).parallelepiped / ν (finBasis ℝ E).parallelepiped) • ν := by
          rw [← h2]
  rw [hμ]
  have : (fun y => ((c • ν) (parallelepiped fun i => e i y))⁻¹)
      = c⁻¹ • fun y => (ν (parallelepiped fun i => e i y))⁻¹ := by
    funext y
    simp only [Measure.smul_apply, smul_eq_mul, Pi.smul_apply]
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  rw [this, withDensity_smul_measure, withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hc0),
    smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]

/-- **The volume of a frame on a vector space.**  On a finite-dimensional real vector space, as
a manifold over itself, the volume measure of a family `e` of vector fields has, with respect to
any additive Haar measure `μ`, the density `1 / μ (P x)`, where `P x` is the parallelepiped
spanned by the vectors `e i x`. -/
theorem frameVolume_vectorSpace (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) :
    frameVolume e = μ.withDensity fun y => (μ (parallelepiped fun i => (e i y : E)))⁻¹ := by
  unfold frameVolume
  simp only [chartVolume_vectorSpace]
  rw [iSup_const]
  exact withDensity_inv_parallelepiped_eq μ (finBasis ℝ E).addHaar e

/-- The volume of a constant family `v` of vector fields on a vector space is the multiple
`1 / μ (P)` of any additive Haar measure `μ`, for the parallelepiped `P` spanned by `v`. -/
theorem frameVolume_vectorSpace_const (μ : Measure E) [μ.IsAddHaarMeasure] (v : ι → E) :
    frameVolume (I := 𝓘(ℝ, E)) (fun i _ => v i : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) =
      (μ (parallelepiped v))⁻¹ • μ :=
  (frameVolume_vectorSpace μ _).trans (withDensity_const _)

end VectorSpace

section Triples

/-- The Lebesgue measure of the parallelepiped spanned by multiples of the coordinate vectors
of `Fin 3 → ℝ`. -/
theorem volume_parallelepiped_single (a : Fin 3 → ℝ) :
    volume (parallelepiped fun i => (Pi.single i (a i) : Fin 3 → ℝ)) =
      ∏ i, ENNReal.ofReal |a i| := by
  rw [parallelepiped_single, uIcc, Real.volume_Icc_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sup_apply, Pi.inf_apply, Pi.zero_apply, sup_sub_inf_eq_abs_sub, sub_zero]

/-- The volume of the frame `s i • ∂/∂(x i)` on `Fin 3 → ℝ` has the density
`1 / |s 0 * s 1 * s 2|` with respect to Lebesgue measure. -/
theorem frameVolume_diagFrame_prod (s : Fin 3 → (Fin 3 → ℝ) → ℝ) :
    frameVolume (diagFrame s) =
      (volume : Measure (Fin 3 → ℝ)).withDensity fun x => (∏ i, ENNReal.ofReal |s i x|)⁻¹ := by
  rw [frameVolume_vectorSpace volume]
  congr 1
  funext x
  rw [← volume_parallelepiped_single]
  congr 3
  funext i
  rw [diagFrame_apply]
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The volume of the coordinate frame of `Fin 3 → ℝ` is Lebesgue measure. -/
theorem frameVolume_stdFrame : frameVolume stdFrame = (volume : Measure (Fin 3 → ℝ)) := by
  unfold stdFrame
  rw [frameVolume_diagFrame_prod]
  simp

/-- The volume of the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` of `Fin 3 → ℝ` has the
density `exp (-x 0)` with respect to Lebesgue measure. -/
theorem frameVolume_expFrame :
    frameVolume expFrame =
      (volume : Measure (Fin 3 → ℝ)).withDensity fun x => ENNReal.ofReal (Real.exp (-x 0)) := by
  unfold expFrame
  rw [frameVolume_diagFrame_prod]
  congr 1
  funext x
  rw [Fin.prod_univ_three]
  simp only [Fin.isValue, zero_ne_one, if_false, if_true, abs_one, ENNReal.ofReal_one, one_mul]
  have h2 : ((2 : Fin 3) = 1) = False := by decide
  simp only [h2, if_false, abs_one, ENNReal.ofReal_one, mul_one]
  rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along the `i`-th field of the coordinate frame of `Fin 3 → ℝ` is the `i`-th
partial derivative. -/
theorem frameDeriv_stdFrame_apply (i : Fin 3) (f : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) :
    frameDeriv stdFrame i f x = fderiv ℝ f x (Pi.single i 1) := by
  unfold frameDeriv
  rw [mfderiv_eq_fderiv]
  congr 1
  exact one_smul ℝ (Pi.single i 1 : Fin 3 → ℝ)

/-- The fields of the coordinate frame of `Fin 3 → ℝ` have divergence zero. -/
theorem frameDivergence_stdFrame_eq_zero (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_stdFrame i x = 0 := by
  unfold frameDivergence structureFunction
  simp only [mlieBracket_stdFrame, map_zero, Finset.sum_const_zero]

/-- The derivative along the `i`-th field of the frame `s i • ∂/∂(x i)` of `Fin 3 → ℝ` is the
multiple by `s i` of the `i`-th partial derivative. -/
theorem frameDeriv_diagFrame (s : Fin 3 → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (f : (Fin 3 → ℝ) → V)
    (x : Fin 3 → ℝ) :
    frameDeriv (diagFrame s) i f x = s i x • fderiv ℝ f x (Pi.single i 1) := by
  rw [frameDeriv, mfderiv_eq_fderiv, diagFrame_apply]
  exact (fderiv ℝ f x).map_smul _ _

/-! ### The frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` -/

/-- The derivative along the `i`-th field of `Manifold.expFrame` is the `i`-th partial
derivative, multiplied by `exp (x 0)` for `i = 1`. -/
theorem frameDeriv_expFrame_apply (i : Fin 3) (f : (Fin 3 → ℝ) → V) (x : Fin 3 → ℝ) :
    frameDeriv expFrame i f x =
      (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1) :=
  frameDeriv_diagFrame _ i f x

/-- The divergences of the fields of `Manifold.expFrame` for the volume `exp (-x 0) dx` of the
frame: `-1` for `∂/∂(x 0)` and `0` for the other two fields. -/
theorem frameDivergence_expFrame_eq (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_expFrame i x = if i = 0 then -1 else 0 := by
  have hx : x ∈ (univ : Set (Fin 3 → ℝ)) := mem_univ x
  have h10 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 1) (expFrame 0) x
      = -expFrame 1 x := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expFrame_zero_one]
  have h20 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 2) (expFrame 0) x = 0 := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expFrame_zero_two, neg_zero]
  have h21 : VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 2) (expFrame 1) x = 0 := by
    rw [VectorField.mlieBracket_swap_apply, mlieBracket_expFrame_one_two, neg_zero]
  unfold frameDivergence structureFunction
  rw [Fin.sum_univ_three]
  fin_cases i
  · simp only [Fin.zero_eta, VectorField.mlieBracket_self, Pi.zero_apply, map_zero, h10, h20,
      map_neg, IsLocalFrameOn.coeff_self isLocalFrameOn_expFrame hx]
    simp
  · simp only [Fin.mk_one, VectorField.mlieBracket_self, Pi.zero_apply, map_zero, h21,
      mlieBracket_expFrame_zero_one, IsLocalFrameOn.coeff_self isLocalFrameOn_expFrame hx]
    simp
  · simp only [Fin.reduceFinMk, VectorField.mlieBracket_self, Pi.zero_apply, map_zero,
      mlieBracket_expFrame_zero_two, mlieBracket_expFrame_one_two]
    simp

/-- Integrability for the volume of `Manifold.expFrame`, in terms of Lebesgue measure. -/
theorem integrable_expFrame_iff {g : (Fin 3 → ℝ) → V} :
    Integrable g (frameVolume expFrame) ↔ Integrable fun x => Real.exp (-x 0) • g x := by
  have hm : Measurable fun x : Fin 3 → ℝ => ENNReal.ofReal (Real.exp (-x 0)) :=
    (Real.continuous_exp.comp (continuous_apply 0).neg).measurable.ennreal_ofReal
  rw [frameVolume_expFrame, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Integrals for the volume of `Manifold.expFrame`, in terms of Lebesgue measure. -/
theorem integral_expFrame (g : (Fin 3 → ℝ) → V) :
    ∫ x, g x ∂frameVolume expFrame = ∫ x, Real.exp (-x 0) • g x := by
  have hm : Measurable fun x : Fin 3 → ℝ => ENNReal.ofReal (Real.exp (-x 0)) :=
    (Real.continuous_exp.comp (continuous_apply 0).neg).measurable.ennreal_ofReal
  rw [frameVolume_expFrame, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The weight of the `i`-th field of `Manifold.expFrame`: the density `exp (-x 0)` of the
volume of the frame times the coefficient of the field, that is `1` for `i = 1` and
`exp (-x 0)` otherwise. -/
def expWeight (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := if i = 1 then 1 else Real.exp (-x 0)

/-- The weight `Manifold.expWeight` is smooth. -/
theorem contDiff_expWeight (i : Fin 3) : ContDiff ℝ ∞ (expWeight i) := by
  unfold expWeight
  split_ifs
  · exact contDiff_const
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ ℝ 0).neg

/-- The weight is the density of the volume times the coefficient of the field. -/
theorem expWeight_eq (i : Fin 3) (x : Fin 3 → ℝ) :
    expWeight i x = Real.exp (-x 0) * (if i = 1 then Real.exp (x 0) else 1) := by
  unfold expWeight
  split_ifs
  · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · rw [mul_one]

/-- The derivative of the weight of the `i`-th field of `Manifold.expFrame` along the `i`-th
coordinate is the density of the volume times the divergence of the field. -/
theorem fderiv_expWeight (i : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (expWeight i) x (Pi.single i 1) =
      Real.exp (-x 0) * frameDivergence isLocalFrameOn_expFrame i x := by
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (-y 0))
      (Real.exp (-x 0) • -(ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply 0 x).neg.exp
  rw [frameDivergence_expFrame_eq]
  unfold expWeight
  fin_cases i
  · simp [h.fderiv]
  · simp
  · simp [h.fderiv]

/-- **Integration by parts in a frame with divergence.**  On `Fin 3 → ℝ` with the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, for continuously differentiable functions `w`, real
with compact support, and `f`, the integral of `w • e i f` for the volume of the frame is minus
the integral of `(e i w + (div e i) * w) • f`, and both integrands are integrable. -/
theorem integral_smul_frameDeriv_expFrame {w : (Fin 3 → ℝ) → ℝ} {f : (Fin 3 → ℝ) → V}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Integrable (fun x => w x • frameDeriv expFrame i f x) (frameVolume expFrame) ∧
      Integrable (fun x => (frameDeriv expFrame i w x +
        frameDivergence isLocalFrameOn_expFrame i x * w x) • f x) (frameVolume expFrame) ∧
      ∫ x, w x • frameDeriv expFrame i f x ∂frameVolume expFrame =
        -∫ x, (frameDeriv expFrame i w x +
          frameDivergence isLocalFrameOn_expFrame i x * w x) • f x ∂frameVolume expFrame := by
  have hr : ContDiff ℝ 1 (expWeight i) := (contDiff_expWeight i).of_le (by simp)
  have hwd : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hrd : Differentiable ℝ (expWeight i) := hr.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hA : (fun x => Real.exp (-x 0) • (w x • frameDeriv expFrame i f x)) =
      fun x => (expWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) := by
    funext x
    rw [frameDeriv_expFrame_apply, smul_smul, smul_smul, expWeight_eq]
    congr 1
    ring
  have hB : (fun x => Real.exp (-x 0) • ((frameDeriv expFrame i w x +
      frameDivergence isLocalFrameOn_expFrame i x * w x) • f x)) =
      fun x => fderiv ℝ (fun y => expWeight i y * w y) x (Pi.single i 1) • f x := by
    funext x
    rw [smul_smul, fderiv_fun_mul (hrd x) (hwd x), add_apply, smul_apply, smul_apply,
      fderiv_expWeight, smul_eq_mul, smul_eq_mul, frameDeriv_expFrame_apply, expWeight_eq,
      smul_eq_mul]
    congr 1
    ring
  have cA : Continuous fun x => (expWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (hr.continuous.mul hw.continuous).smul
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have sA : HasCompactSupport fun x => (expWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    (hc.mul_left (f := expWeight i)).smul_right
  have iA : Integrable fun x => (expWeight i x * w x) • fderiv ℝ f x (Pi.single i 1) :=
    cA.integrable_of_hasCompactSupport sA
  have cB : Continuous fun x =>
      fderiv ℝ (fun y => expWeight i y * w y) x (Pi.single i 1) • f x :=
    (((hr.mul hw).continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hf.continuous
  have sB : HasCompactSupport fun x =>
      fderiv ℝ (fun y => expWeight i y * w y) x (Pi.single i 1) • f x :=
    ((hc.mul_left (f := expWeight i)).fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).smul_right
  have iB : Integrable fun x =>
      fderiv ℝ (fun y => expWeight i y * w y) x (Pi.single i 1) • f x :=
    cB.integrable_of_hasCompactSupport sB
  have iC : Integrable fun x => (expWeight i x * w x) • f x :=
    ((hr.continuous.mul hw.continuous).smul
      hf.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := expWeight i)).smul_right
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_expFrame_iff, hA]
    exact iA
  · rw [integrable_expFrame_iff, hB]
    exact iB
  · rw [integral_expFrame, integral_expFrame, hA, hB]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable iB iA iC
      (fun x _ => (hrd x).mul (hwd x)) fun x _ => hfd x

end Triples

end Manifold
