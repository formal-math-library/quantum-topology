import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A sheet of the quadrant in the cube

The map `(s, t) ↦ (s / (1 + s), a + b * (t / (1 + t)), 0)` of the quadrant `[0, ∞)²` to `ℝ³`.
For `b ≠ 0` it is a smooth embedding with injective differential at every point, corner and
edges included; its two edges lie in the plane where the last coordinate vanishes, and its corner
goes to `(0, a, 0)`.

## Main definitions

* `Manifold.QuadrantSheet.sheet a b`: the sheet.
* `Manifold.QuadrantSheet.planeSheet a b`: the same formula on the plane.
* `Manifold.QuadrantSheet.planeBack a b`: the formula of the inverse, on `ℝ³`.

## Main statements

* `Manifold.QuadrantSheet.contMDiff_sheet`: the sheet is smooth.
* `Manifold.QuadrantSheet.isEmbedding_sheet`: for `b ≠ 0` it is a homeomorphism onto its image.
* `Manifold.QuadrantSheet.injective_mfderiv_sheet`: for `b ≠ 0` its differential is injective at
  every point.
-/

open Set

open scoped Manifold ContDiff

namespace Manifold.QuadrantSheet

/-- The sheet `(s, t) ↦ (s / (1 + s), a + b * (t / (1 + t)), 0)` of the quadrant `[0, ∞)²`. -/
noncomputable def sheet (a b : ℝ) (p : EuclideanQuadrant 2) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  !₂[p.1 0 / (1 + p.1 0), a + b * (p.1 1 / (1 + p.1 1)), 0]

@[simp]
theorem sheet_apply_zero (a b : ℝ) (p : EuclideanQuadrant 2) :
    sheet a b p 0 = p.1 0 / (1 + p.1 0) := rfl

@[simp]
theorem sheet_apply_one (a b : ℝ) (p : EuclideanQuadrant 2) :
    sheet a b p 1 = a + b * (p.1 1 / (1 + p.1 1)) := rfl

@[simp]
theorem sheet_apply_two (a b : ℝ) (p : EuclideanQuadrant 2) : sheet a b p 2 = 0 := rfl

/-- The formula of the sheet on the plane: `y ↦ (y₀ / (1 + y₀), a + b * (y₁ / (1 + y₁)), 0)`. -/
noncomputable def planeSheet (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  !₂[y 0 / (1 + y 0), a + b * (y 1 / (1 + y 1)), 0]

theorem sheet_eq_planeSheet (a b : ℝ) (p : EuclideanQuadrant 2) :
    sheet a b p = planeSheet a b p.1 := rfl

/-- On the quadrant, seen in the plane, the sheet is given by its formula. -/
theorem sheet_model_symm (a b : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ range (modelWithCornersEuclideanQuadrant 2)) :
    sheet a b ((modelWithCornersEuclideanQuadrant 2).symm y) = planeSheet a b y := by
  rw [sheet_eq_planeSheet]
  exact congrArg (planeSheet a b) ((modelWithCornersEuclideanQuadrant 2).right_inv hy)

/-- The quadrant lies in the open set of the plane on which the formula of the sheet is smooth. -/
theorem range_model_subset :
    range (modelWithCornersEuclideanQuadrant 2) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | -1 < y 0 ∧ -1 < y 1} := by
  rintro _ ⟨p, rfl⟩
  exact ⟨lt_of_lt_of_le (by norm_num) (p.2 0), lt_of_lt_of_le (by norm_num) (p.2 1)⟩

/-- The formula of the sheet is smooth where both coordinates are greater than `-1`. -/
theorem contDiffOn_planeSheet (a b : ℝ) :
    ContDiffOn ℝ ∞ (planeSheet a b) {y : EuclideanSpace ℝ (Fin 2) | -1 < y 0 ∧ -1 < y 1} := by
  have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact h0.contDiffOn.div (contDiff_const.add h0).contDiffOn fun y hy => by
      have := hy.1
      exact ne_of_gt (by linarith)
  · exact contDiffOn_const.add (contDiffOn_const.mul
      (h1.contDiffOn.div (contDiff_const.add h1).contDiffOn fun y hy => by
        have := hy.2
        exact ne_of_gt (by linarith)))
  · exact contDiffOn_const

/-- The sheet is continuous. -/
theorem continuous_sheet (a b : ℝ) : Continuous (sheet a b) := by
  have hc : ContinuousOn (planeSheet a b) {y : EuclideanSpace ℝ (Fin 2) | -1 < y 0 ∧ -1 < y 1} :=
    (contDiffOn_planeSheet a b).continuousOn
  exact hc.comp_continuous continuous_subtype_val fun p => range_model_subset ⟨p, rfl⟩

/-- The sheet is smooth on the quadrant, a manifold with corners. -/
theorem contMDiff_sheet (a b : ℝ) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (sheet a b) := by
  rw [contMDiff_iff]
  refine ⟨continuous_sheet a b, fun x y => ?_⟩
  simp only [chartAt_self_eq, mfld_simps]
  exact ((contDiffOn_planeSheet a b).mono range_model_subset).congr fun z hz =>
    sheet_model_symm a b hz

/-- The formula of the inverse of the sheet, on `ℝ³`:
`q ↦ (q₀ / (1 - q₀), w / (1 - w))` with `w = (q₁ - a) / b`. -/
noncomputable def planeBack (a b : ℝ) (q : EuclideanSpace ℝ (Fin (2 + 1))) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0 / (1 - q 0), (q 1 - a) / b / (1 - (q 1 - a) / b)]

/-- The map `u ↦ u / (1 - u)` undoes `u ↦ u / (1 + u)`. -/
theorem div_one_add_div_one_sub {u : ℝ} (h : 1 + u ≠ 0) :
    u / (1 + u) / (1 - u / (1 + u)) = u := by
  have h1 : 1 - u / (1 + u) = 1 / (1 + u) := by
    field_simp
    ring
  rw [h1, div_div_div_cancel_right₀ h, div_one]

/-- The formula of the inverse undoes the formula of the sheet where both coordinates are
greater than `-1`. -/
theorem planeBack_planeSheet (a : ℝ) {b : ℝ} (hb : b ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (h0 : -1 < y 0) (h1 : -1 < y 1) : planeBack a b (planeSheet a b y) = y := by
  have h0' : 1 + y 0 ≠ 0 := ne_of_gt (by linarith)
  have h1' : 1 + y 1 ≠ 0 := ne_of_gt (by linarith)
  have e1 : (a + b * (y 1 / (1 + y 1)) - a) / b = y 1 / (1 + y 1) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb]
  ext i
  fin_cases i
  · show y 0 / (1 + y 0) / (1 - y 0 / (1 + y 0)) = y 0
    exact div_one_add_div_one_sub h0'
  · show (a + b * (y 1 / (1 + y 1)) - a) / b / (1 - (a + b * (y 1 / (1 + y 1)) - a) / b) = y 1
    rw [e1]
    exact div_one_add_div_one_sub h1'

/-- The open set of `ℝ³` on which the formula of the inverse of the sheet is smooth. -/
theorem isOpen_backDomain (a b : ℝ) :
    IsOpen {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} :=
  (isOpen_lt (EuclideanSpace.proj (0 : Fin (2 + 1))).continuous continuous_const).inter
    (isOpen_lt (((EuclideanSpace.proj (1 : Fin (2 + 1))).continuous.sub continuous_const).div_const
      b) continuous_const)

/-- The sheet takes its values in the set on which the formula of its inverse is smooth. -/
theorem planeSheet_mem_backDomain (a : ℝ) {b : ℝ} (hb : b ≠ 0) {y : EuclideanSpace ℝ (Fin 2)}
    (h0 : -1 < y 0) (h1 : -1 < y 1) :
    planeSheet a b y ∈ {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} := by
  have h0' : 0 < 1 + y 0 := by linarith
  have h1' : 0 < 1 + y 1 := by linarith
  refine ⟨?_, ?_⟩
  · show y 0 / (1 + y 0) < 1
    rw [div_lt_one h0']
    linarith
  · show (a + b * (y 1 / (1 + y 1)) - a) / b < 1
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb, div_lt_one h1']
    linarith

/-- The formula of the inverse of the sheet is smooth on its open domain. -/
theorem contDiffOn_planeBack (a b : ℝ) :
    ContDiffOn ℝ ∞ (planeBack a b)
      {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (2 + 1)) => q 0 :=
    (EuclideanSpace.proj (0 : Fin (2 + 1)) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (2 + 1)) => (q 1 - a) / b :=
    ((EuclideanSpace.proj (1 : Fin (2 + 1)) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ).contDiff.sub
      contDiff_const).div_const b
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact h0.contDiffOn.div (contDiff_const.sub h0).contDiffOn fun q hq => by
      have := hq.1
      exact ne_of_gt (by linarith)
  · exact h1.contDiffOn.div (contDiff_const.sub h1).contDiffOn fun q hq => by
      have := hq.2
      exact ne_of_gt (by linarith)

/-- For `b ≠ 0` the sheet is a homeomorphism onto its image. -/
theorem isEmbedding_sheet (a : ℝ) {b : ℝ} (hb : b ≠ 0) : Topology.IsEmbedding (sheet a b) := by
  have hpos : ∀ p : EuclideanQuadrant 2, -1 < p.1 0 ∧ -1 < p.1 1 := fun p =>
    range_model_subset ⟨p, rfl⟩
  have hmem : ∀ p : EuclideanQuadrant 2, sheet a b p ∈
      {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} := fun p =>
    planeSheet_mem_backDomain a hb (hpos p).1 (hpos p).2
  -- the sheet with values in the open domain of the inverse formula, and a retraction of it
  let f : EuclideanQuadrant 2 →
      {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} :=
    fun p => ⟨sheet a b p, hmem p⟩
  let r : {q : EuclideanSpace ℝ (Fin (2 + 1)) | q 0 < 1 ∧ (q 1 - a) / b < 1} →
      EuclideanQuadrant 2 :=
    fun q => ⟨WithLp.toLp 2 fun i => |planeBack a b q.1 i|, fun i => abs_nonneg _⟩
  have hback : Continuous fun q : {q : EuclideanSpace ℝ (Fin (2 + 1)) |
      q 0 < 1 ∧ (q 1 - a) / b < 1} => planeBack a b q.1 :=
    (contDiffOn_planeBack a b).continuousOn.comp_continuous continuous_subtype_val fun q => q.2
  have hr : Continuous r :=
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ((PiLp.continuous_apply 2 _ i).comp hback).abs)) _
  have hf : Continuous f := (continuous_sheet a b).subtype_mk _
  have hrf : Function.LeftInverse r f := fun p => Subtype.ext (by
    ext i
    show |planeBack a b (planeSheet a b p.1) i| = p.1 i
    rw [planeBack_planeSheet a hb (hpos p).1 (hpos p).2, abs_of_nonneg (p.2 i)])
  exact Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.of_leftInverse hrf hr hf)

/-- The differential of the sheet at a point of the quadrant is the derivative of its formula on
the plane. -/
theorem hasMFDerivAt_sheet (a b : ℝ) (p : EuclideanQuadrant 2) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (sheet a b) p (fderiv ℝ (planeSheet a b) p.1) := by
  have hU : {y : EuclideanSpace ℝ (Fin 2) | -1 < y 0 ∧ -1 < y 1} ∈ nhds p.1 :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)).mem_nhds
        (range_model_subset ⟨p, rfl⟩)
  have hd : DifferentiableAt ℝ (planeSheet a b) p.1 :=
    ((contDiffOn_planeSheet a b).contDiffAt hU).differentiableAt (by simp)
  refine ⟨(continuous_sheet a b).continuousAt, ?_⟩
  have h : HasFDerivWithinAt (planeSheet a b) (fderiv ℝ (planeSheet a b) p.1)
      (range (modelWithCornersEuclideanQuadrant 2))
      (extChartAt (modelWithCornersEuclideanQuadrant 2) p p) :=
    hd.hasFDerivAt.hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact sheet_model_symm a b hz
  · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl

/-- For `b ≠ 0` the differential of the sheet is injective at every point of the quadrant, the
corner and the points of the two edges included. -/
theorem injective_mfderiv_sheet (a : ℝ) {b : ℝ} (hb : b ≠ 0) (p : EuclideanQuadrant 2) :
    Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 2)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (sheet a b) p) := by
  rw [(hasMFDerivAt_sheet a b p).mfderiv]
  have hp : -1 < p.1 0 ∧ -1 < p.1 1 := range_model_subset ⟨p, rfl⟩
  have hU : {y : EuclideanSpace ℝ (Fin 2) | -1 < y 0 ∧ -1 < y 1} ∈ nhds p.1 :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)).mem_nhds hp
  have hf : HasFDerivAt (planeSheet a b) (fderiv ℝ (planeSheet a b) p.1) p.1 :=
    (((contDiffOn_planeSheet a b).contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt (planeBack a b) (fderiv ℝ (planeBack a b) (planeSheet a b p.1))
      (planeSheet a b p.1) :=
    (((contDiffOn_planeBack a b).contDiffAt ((isOpen_backDomain a b).mem_nhds
      (planeSheet_mem_backDomain a hb hp.1 hp.2))).differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt (planeBack a b ∘ planeSheet a b)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p.1 :=
    (hasFDerivAt_id p.1).congr_of_eventuallyEq (by
      filter_upwards [hU] with y hy
      exact planeBack_planeSheet a hb hy.1 hy.2)
  have key := (hg.comp p.1 hf).unique hid
  exact Function.LeftInverse.injective (g := fderiv ℝ (planeBack a b) (planeSheet a b p.1))
    fun v => DFunLike.congr_fun key v

end Manifold.QuadrantSheet
