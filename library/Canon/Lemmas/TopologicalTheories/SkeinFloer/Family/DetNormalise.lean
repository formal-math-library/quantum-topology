/-
The retraction of matrices with determinant in the right half plane onto SL₂.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedSlice
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Normalising the determinant

A matrix `x` whose determinant has positive real part goes to `(det x) ^ (-1/2) • x`, which has
determinant one. This is a holomorphic retraction with connected fibres, so that the
matrices in the half plane can serve as parameters for the points of `SL₂(ℂ)`; composed with
`v ↦ 1 + v` on the traceless matrices it is a chart of `SL₂(ℂ)` at `1`.

## Main definitions

* `FarTopology.SkeinFloer.detNormalise`: the retraction.
* `FarTopology.SkeinFloer.tracelessArray`: the traceless matrix with given coordinates.
* `FarTopology.SkeinFloer.sl2Chart`: the chart at `1`.

## Main results

* `FarTopology.SkeinFloer.hasFDerivAt_sl2Chart`
* `FarTopology.SkeinFloer.joinedIn_detNormalise`: its fibres are path connected.
* `FarTopology.SkeinFloer.detNormalise_segment`: the segment from a matrix to its normalisation
  stays in the fibre.
-/

open Matrix Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

/-- The multiple `(det x) ^ (-1/2) • x` of determinant one. -/
def detNormalise (x : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  (Matrix.of x).det ^ (-(1 / 2) : ℂ) • x

/-- The normalised matrix has determinant one. -/
theorem det_detNormalise {x : Fin 2 → Fin 2 → ℂ} (hx : (Matrix.of x).det ≠ 0) :
    (Matrix.of (detNormalise x)).det = 1 := by
  rw [detNormalise, show Matrix.of ((Matrix.of x).det ^ (-(1 / 2) : ℂ) • x) =
    (Matrix.of x).det ^ (-(1 / 2) : ℂ) • Matrix.of x from rfl, Matrix.det_smul, Fintype.card_fin]
  exact cpow_neg_half_sq hx

/-- Matrices of determinant one are fixed. -/
theorem detNormalise_of_det_eq_one {x : Fin 2 → Fin 2 → ℂ} (hx : (Matrix.of x).det = 1) :
    detNormalise x = x := by
  simp [detNormalise, hx]

/-- The retraction is holomorphic on the half plane. -/
theorem analyticAt_detNormalise {x : Fin 2 → Fin 2 → ℂ} (hx : 0 < (Matrix.of x).det.re) :
    AnalyticAt ℂ detNormalise x := by
  have he : ∀ i j : Fin 2, AnalyticAt ℂ (fun y : Fin 2 → Fin 2 → ℂ => y i j) x := fun i j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).analyticAt x
  have hd : AnalyticAt ℂ (fun y : Fin 2 → Fin 2 → ℂ => (Matrix.of y).det) x := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  exact (hd.cpow analyticAt_const (Or.inl hx)).smul analyticAt_id

/-- The principal inverse square root of a square in the right half plane. -/
theorem sq_cpow_neg_half {a : ℂ} (ha : 0 < a.re) : (a ^ 2) ^ (-(1 / 2) : ℂ) = a⁻¹ := by
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  rw [abs_lt] at harg
  rw [show (-(1 / 2) : ℂ) = -((2 : ℕ) : ℂ)⁻¹ by norm_num, Complex.cpow_neg]
  congr 1
  exact Complex.pow_cpow_nat_inv (n := 2) (by norm_num)
    (by push_cast; linarith [harg.1]) (by push_cast; linarith [harg.2])

/-- A principal square root of a number in the right half plane is in it. -/
theorem re_inv_cpow_neg_half_pos {z : ℂ} (hz : 0 < z.re) :
    0 < ((z ^ (-(1 / 2) : ℂ))⁻¹).re := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  rw [abs_lt] at harg
  rw [Complex.cpow_neg, inv_inv, Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [h]
  constructor <;> linarith [harg.1, harg.2, Real.pi_pos]

/-- **The segment from a matrix to its normalisation stays in the fibre.** -/
theorem detNormalise_segment {x : Fin 2 → Fin 2 → ℂ} (hx : 0 < (Matrix.of x).det.re)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (Matrix.of ((1 - s) • x + s • detNormalise x)).det.re ∧
      detNormalise ((1 - s) • x + s • detNormalise x) = detNormalise x := by
  set y := detNormalise x with hy
  set z := (Matrix.of x).det with hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hx
  have hyd : (Matrix.of y).det = 1 := det_detNormalise hz0
  set c := (z ^ (-(1 / 2) : ℂ))⁻¹ with hc
  have hcx : c • y = x := by
    rw [hy, detNormalise, ← hz, hc, inv_smul_smul₀]
    exact fun h => one_ne_zero ((cpow_neg_half_sq hz0).symm.trans (by rw [h]; simp))
  have hc2 : c ^ 2 = z := by
    rw [hc, inv_pow]
    exact inv_eq_of_mul_eq_one_right (cpow_neg_half_sq hz0)
  have hcre : 0 < c.re := re_inv_cpow_neg_half_pos hx
  have hsq : 0 < c.re * c.re - c.im * c.im := by
    rwa [← hc2, sq, Complex.mul_re] at hx
  set a : ℂ := ((1 - s : ℝ) : ℂ) * c + (s : ℂ) with ha
  have hcomb : (1 - s) • x + s • y = a • y := by
    rw [ha, add_smul, mul_smul, hcx, Complex.coe_smul, Complex.coe_smul]
  have hare : a.re = (1 - s) * c.re + s := by simp [ha]
  have haim : a.im = (1 - s) * c.im := by simp [ha]
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have ha0 : 0 < a.re := by
    rw [hare]
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using hcre
    · linarith [mul_nonneg hs1 hcre.le]
  have hdet : (Matrix.of (a • y)).det = a ^ 2 := by
    rw [show Matrix.of (a • y) = a • Matrix.of y from rfl, Matrix.det_smul, Fintype.card_fin, hyd,
      mul_one]
  have hre : 0 < (a ^ 2).re := by
    rw [sq, Complex.mul_re, hare, haim]
    rcases hs.1.eq_or_lt with rfl | h
    · simpa using hsq
    · nlinarith [mul_nonneg (mul_nonneg hs1 hs.1) hcre.le, mul_nonneg (sq_nonneg (1 - s)) hsq.le,
        mul_pos h h]
  refine ⟨by rwa [hcomb, hdet], ?_⟩
  rw [hcomb, detNormalise, hdet, sq_cpow_neg_half ha0, inv_smul_smul₀]
  exact fun h => by simp [h] at ha0

/-- **The fibres of the retraction are path connected.** -/
theorem joinedIn_detNormalise {x x' y : Fin 2 → Fin 2 → ℂ} (hx : 0 < (Matrix.of x).det.re)
    (hx' : 0 < (Matrix.of x').det.re) (hy : detNormalise x = y) (hy' : detNormalise x' = y) :
    JoinedIn {a | 0 < (Matrix.of a).det.re ∧ detNormalise a = y} x x' := by
  have hseg : ∀ a : Fin 2 → Fin 2 → ℂ, 0 < (Matrix.of a).det.re → detNormalise a = y →
      JoinedIn {a | 0 < (Matrix.of a).det.re ∧ detNormalise a = y} a y := fun a ha h =>
    JoinedIn.of_segment_subset fun b hb => by
      rw [segment_eq_image] at hb
      obtain ⟨s, hs, rfl⟩ := hb
      subst h
      exact detNormalise_segment ha hs
  exact (hseg x hx hy).trans (hseg x' hx' hy').symm

/-- The traceless matrix with given entries `00`, `01`, `10`. -/
def tracelessArray : (Fin 3 → ℂ) →L[ℂ] Fin 2 → Fin 2 → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![![v 0, v 1], ![v 2, -v 0]]
      map_add' := fun v w => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
      map_smul' := fun c v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp }

/-- The matrix with given coordinates is traceless. -/
theorem trace_tracelessArray (v : Fin 3 → ℂ) : (Matrix.of (tracelessArray v)).trace = 0 := by
  simp [tracelessArray, Matrix.trace_fin_two]

/-- The coordinates of the matrix with given coordinates. -/
theorem tracelessCoord_tracelessArray (v : Fin 3 → ℂ) :
    tracelessCoord (Matrix.of (tracelessArray v)) = v := by
  ext i
  fin_cases i <;> simp [tracelessArray, tracelessCoord]

/-- A traceless matrix is the matrix with its coordinates. -/
theorem tracelessArray_tracelessCoord {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    Matrix.of (tracelessArray (tracelessCoord M)) = M := by
  have h : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hM)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tracelessArray, tracelessCoord, h]

/-- The chart `v ↦ (1 + v) / √det (1 + v)` of `SL₂(ℂ)` at `1`. -/
def sl2Chart (v : Fin 3 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  detNormalise (Matrix.of.symm 1 + tracelessArray v)

/-- The determinant which the chart normalises. -/
theorem det_one_add_tracelessArray (v : Fin 3 → ℂ) :
    (Matrix.of (Matrix.of.symm 1 + tracelessArray v)).det = 1 - v 0 ^ 2 - v 1 * v 2 := by
  have h : Matrix.of (Matrix.of.symm 1 + tracelessArray v) =
      !![1 + v 0, v 1; v 2, 1 - v 0] := by
    ext i j
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j + tracelessArray v i j = _
    fin_cases i <;> fin_cases j <;> simp [tracelessArray, sub_eq_add_neg]
  rw [h, Matrix.det_fin_two_of]
  ring

/-- The chart sends `0` to `1`. -/
@[simp]
theorem sl2Chart_zero : sl2Chart 0 = Matrix.of.symm 1 := by
  rw [sl2Chart, map_zero, add_zero, detNormalise_of_det_eq_one]
  simp

/-- The chart has values of determinant one. -/
theorem det_sl2Chart {v : Fin 3 → ℂ} (hv : (1 - v 0 ^ 2 - v 1 * v 2) ≠ 0) :
    (Matrix.of (sl2Chart v)).det = 1 :=
  det_detNormalise (by rwa [det_one_add_tracelessArray])

/-- The chart is holomorphic near `0`. -/
theorem analyticAt_sl2Chart {v : Fin 3 → ℂ} (hv : 0 < (1 - v 0 ^ 2 - v 1 * v 2).re) :
    AnalyticAt ℂ sl2Chart v :=
  (analyticAt_detNormalise (by rwa [det_one_add_tracelessArray])).comp
    (analyticAt_const.add (tracelessArray.analyticAt v))

/-- **The derivative of the chart at `0`** is the inclusion of the traceless matrices. -/
theorem hasFDerivAt_sl2Chart : HasFDerivAt sl2Chart tracelessArray 0 := by
  have hq : HasFDerivAt (fun v : Fin 3 → ℂ => 1 - v 0 ^ 2 - v 1 * v 2)
      (0 : (Fin 3 → ℂ) →L[ℂ] ℂ) 0 := by
    have hi : ∀ i : Fin 3, HasFDerivAt (fun v : Fin 3 → ℂ => v i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i) 0 := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
    have h := (((hi 0).fun_mul (hi 0)).const_sub (1 : ℂ)).fun_sub ((hi 1).fun_mul (hi 2))
    simp only [← sq] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
  have hc : HasFDerivAt (fun v : Fin 3 → ℂ => (1 - v 0 ^ 2 - v 1 * v 2) ^ (-(1 / 2) : ℂ))
      (0 : (Fin 3 → ℂ) →L[ℂ] ℂ) 0 :=
    (hq.cpow (hasFDerivAt_const (-(1 / 2) : ℂ) 0) (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have h := hc.smul (tracelessArray.hasFDerivAt.const_add (Matrix.of.symm 1))
  refine (h.congr_fderiv (ContinuousLinearMap.ext fun w => by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => ?_)
  simp only [sl2Chart, detNormalise, det_one_add_tracelessArray]
  rfl

end FarTopology.SkeinFloer
