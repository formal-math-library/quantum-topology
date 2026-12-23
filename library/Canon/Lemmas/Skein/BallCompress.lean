/-
A smooth compression of Euclidean 3-space into a neighbourhood of the standard ball.
-/
import Canon.Skein.Module
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.Pictures
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compressing `ℝ³` into a neighbourhood of the standard ball

An oriented coordinate ball `φ : ℝ³ → M` is only controlled on the standard ball.  To keep the
image of all of `ℝ³` near the image of the standard ball one composes `φ` with a compression of
`ℝ³`: a smooth orientation-preserving map which is the identity on the standard ball and takes
all its values in a slightly larger cube.

## Main definitions and results

* `Skein.unitSquash`: a smooth increasing function, the identity on the negative half-line, with
  values below `1`.
* `Skein.compressLine ε`: a smooth increasing function of the line, the identity on `[-3, 3]`,
  with values in `(-3 - ε, 3 + ε)`.
* `Skein.ballCompress ε`: the map of `ℝ³` applying `compressLine ε` to each coordinate;
  `Skein.contDiff_ballCompress`, `Skein.ballCompress_of_mem_standardBall`,
  `Skein.abs_ballCompress_lt`, `Skein.preserves_ballCompress`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Skein

/-- The squashing function `v ↦ v / (1 + v e^{-1/v})`, continued by `v ↦ v` for `v ≤ 0`: a smooth
increasing function which is the identity on the negative half-line and stays below `1`. -/
def unitSquash (v : ℝ) : ℝ :=
  v / (1 + v * expNegInvGlue v)

/-- The squashing function is the identity on the negative half-line. -/
theorem unitSquash_of_nonpos {v : ℝ} (hv : v ≤ 0) : unitSquash v = v := by
  simp [unitSquash, expNegInvGlue.zero_of_nonpos hv]

/-- The denominator of the squashing function is positive. -/
theorem one_add_mul_expNegInvGlue_pos (v : ℝ) : 0 < 1 + v * expNegInvGlue v := by
  rcases le_or_gt v 0 with hv | hv
  · simp [expNegInvGlue.zero_of_nonpos hv]
  · have := expNegInvGlue.nonneg v
    positivity

/-- The squashing function is smooth. -/
theorem contDiff_unitSquash : ContDiff ℝ ∞ unitSquash := by
  unfold unitSquash
  exact contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun v => (one_add_mul_expNegInvGlue_pos v).ne'

/-- The squashing function is positive on the positive half-line. -/
theorem unitSquash_pos {v : ℝ} (hv : 0 < v) : 0 < unitSquash v :=
  div_pos hv (one_add_mul_expNegInvGlue_pos v)

/-- The squashing function stays below `1`. -/
theorem unitSquash_lt_one (v : ℝ) : unitSquash v < 1 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [unitSquash_of_nonpos hv]
    linarith
  · unfold unitSquash
    rw [div_lt_one (one_add_mul_expNegInvGlue_pos v)]
    have h1 : expNegInvGlue v = Real.exp (-v⁻¹) := by
      simp [expNegInvGlue, not_le.2 hv]
    have h2 : -v⁻¹ + 1 < Real.exp (-v⁻¹) :=
      Real.add_one_lt_exp (by simpa using (inv_pos.2 hv).ne')
    rw [h1]
    have h3 : v * (-v⁻¹ + 1) = v - 1 := by
      field_simp
      ring
    nlinarith [mul_lt_mul_of_pos_left h2 hv]

/-- The differential equation `v² G'(v) = G(v)` of the function `G(v) = e^{-1/v}` continued by
`0`. -/
theorem sq_mul_deriv_expNegInvGlue (v : ℝ) :
    v ^ 2 * deriv expNegInvGlue v = expNegInvGlue v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have h : expNegInvGlue =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with w hw
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hw)
    rw [h.deriv_eq, deriv_const, mul_zero, expNegInvGlue.zero_of_nonpos hv.le]
  · simp [expNegInvGlue.zero]
  · have h : expNegInvGlue =ᶠ[𝓝 v] fun w => Real.exp (-w⁻¹) := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hw)]
    rw [h.deriv_eq]
    have hd : HasDerivAt (fun w : ℝ => Real.exp (-w⁻¹)) (Real.exp (-v⁻¹) * (-(-(v ^ 2)⁻¹))) v :=
      ((hasDerivAt_inv hv.ne').neg).exp
    rw [hd.deriv]
    have h1 : expNegInvGlue v = Real.exp (-v⁻¹) := by
      simp [expNegInvGlue, not_le.2 hv]
    rw [h1]
    field_simp

/-- The function `e^{-1/v}` continued by `0` stays below `1`. -/
theorem expNegInvGlue_lt_one (v : ℝ) : expNegInvGlue v < 1 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [expNegInvGlue.zero_of_nonpos hv]
    exact one_pos
  · have h1 : expNegInvGlue v = Real.exp (-v⁻¹) := by
      simp [expNegInvGlue, not_le.2 hv]
    rw [h1, Real.exp_lt_one_iff]
    simpa using inv_pos.2 hv

/-- The derivative of the squashing function. -/
theorem hasDerivAt_unitSquash (v : ℝ) :
    HasDerivAt unitSquash ((1 - expNegInvGlue v) / (1 + v * expNegInvGlue v) ^ 2) v := by
  have hG : HasDerivAt expNegInvGlue (deriv expNegInvGlue v) v :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero v).hasDerivAt
  have hD : HasDerivAt (fun w => 1 + w * expNegInvGlue w)
      (1 * expNegInvGlue v + v * deriv expNegInvGlue v) v :=
    ((hasDerivAt_id v).mul hG).const_add 1
  have h := (hasDerivAt_id v).div hD (one_add_mul_expNegInvGlue_pos v).ne'
  have e : 1 * (1 + v * expNegInvGlue v) - id v * (1 * expNegInvGlue v + v * deriv expNegInvGlue v)
      = 1 - expNegInvGlue v := by
    simp only [id]
    linear_combination -(sq_mul_deriv_expNegInvGlue v)
  rw [e] at h
  exact h

/-- The squashing function has positive derivative. -/
theorem deriv_unitSquash_pos (v : ℝ) : 0 < deriv unitSquash v := by
  rw [(hasDerivAt_unitSquash v).deriv]
  exact div_pos (sub_pos.2 (expNegInvGlue_lt_one v)) (pow_pos (one_add_mul_expNegInvGlue_pos v) 2)

/-- The squashing function has derivative `1` on the negative half-line. -/
theorem deriv_unitSquash_of_nonpos {v : ℝ} (hv : v ≤ 0) : deriv unitSquash v = 1 := by
  rw [(hasDerivAt_unitSquash v).deriv, expNegInvGlue.zero_of_nonpos hv]
  simp

/-- The compression of the line into the interval `(-3 - ε, 3 + ε)`: the identity on `[-3, 3]`,
continued on both sides by squashing functions scaled by `ε`. -/
def compressLine (ε t : ℝ) : ℝ :=
  ε * unitSquash ((t - 3) / ε) - ε * unitSquash ((-t - 3) / ε) - t

/-- The compression of the line is smooth. -/
theorem contDiff_compressLine (ε : ℝ) : ContDiff ℝ ∞ (compressLine ε) := by
  unfold compressLine
  have h1 : ContDiff ℝ ∞ fun t : ℝ => unitSquash ((t - 3) / ε) :=
    contDiff_unitSquash.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => unitSquash ((-t - 3) / ε) :=
    contDiff_unitSquash.comp ((contDiff_id.neg.sub contDiff_const).div_const ε)
  exact ((contDiff_const.mul h1).sub (contDiff_const.mul h2)).sub contDiff_id

/-- The compression of the line is the identity on `[-3, 3]`. -/
theorem compressLine_of_abs_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ 3) :
    compressLine ε t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold compressLine
  rw [unitSquash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
    unitSquash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
  field_simp
  ring

/-- The compression of the line takes its values in `(-3 - ε, 3 + ε)`. -/
theorem abs_compressLine_lt {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |compressLine ε t| < 3 + ε := by
  unfold compressLine
  rcases le_or_gt t 3 with ht | ht
  · rw [unitSquash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    have e1 : ε * ((t - 3) / ε) = t - 3 := by field_simp
    rw [e1]
    rcases le_or_gt (-3) t with ht' | ht'
    · rw [unitSquash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
      have e2 : ε * ((-t - 3) / ε) = -t - 3 := by field_simp
      rw [e2, abs_lt]
      constructor <;> linarith
    · have hb : 0 < (-t - 3) / ε := div_pos (by linarith) hε
      have h1 := unitSquash_pos hb
      have h2 := unitSquash_lt_one ((-t - 3) / ε)
      rw [abs_lt]
      constructor <;> nlinarith
  · rw [unitSquash_of_nonpos (v := (-t - 3) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    have e2 : ε * ((-t - 3) / ε) = -t - 3 := by field_simp
    rw [e2]
    have ha : 0 < (t - 3) / ε := div_pos (by linarith) hε
    have h1 := unitSquash_pos ha
    have h2 := unitSquash_lt_one ((t - 3) / ε)
    rw [abs_lt]
    constructor <;> nlinarith

/-- The derivative of the compression of the line. -/
theorem hasDerivAt_compressLine {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (compressLine ε)
      (deriv unitSquash ((t - 3) / ε) + deriv unitSquash ((-t - 3) / ε) - 1) t := by
  have hs : ∀ v, HasDerivAt unitSquash (deriv unitSquash v) v := fun v =>
    (contDiff_unitSquash.differentiable (by simp) v).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => (t - 3) / ε) (1 / ε) t :=
    ((hasDerivAt_id t).sub_const 3).div_const ε
  have hb : HasDerivAt (fun t : ℝ => (-t - 3) / ε) (-1 / ε) t :=
    (((hasDerivAt_id t).neg).sub_const 3).div_const ε
  have h1 := ((hs ((t - 3) / ε)).comp t ha).const_mul ε
  have h2 := ((hs ((-t - 3) / ε)).comp t hb).const_mul ε
  have e : ε * (deriv unitSquash ((t - 3) / ε) * (1 / ε)) -
      ε * (deriv unitSquash ((-t - 3) / ε) * (-1 / ε)) - 1 =
      deriv unitSquash ((t - 3) / ε) + deriv unitSquash ((-t - 3) / ε) - 1 := by
    field_simp
    ring
  exact ((h1.sub h2).sub (hasDerivAt_id t)).congr_deriv e

/-- The compression of the line has positive derivative. -/
theorem deriv_compressLine_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < deriv (compressLine ε) t := by
  rw [(hasDerivAt_compressLine hε t).deriv]
  rcases le_or_gt t 3 with ht | ht
  · rw [deriv_unitSquash_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    have := deriv_unitSquash_pos ((-t - 3) / ε)
    linarith
  · rw [deriv_unitSquash_of_nonpos (v := (-t - 3) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    have := deriv_unitSquash_pos ((t - 3) / ε)
    linarith

/-- The compression of `ℝ³` into a slightly larger open cube than the standard ball, coordinate by
coordinate. -/
def ballCompress (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k => compressLine ε (x k)

/-- The coordinates of the compression of `ℝ³`. -/
@[simp]
theorem ballCompress_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    ballCompress ε x k = compressLine ε (x k) :=
  rfl

/-- The compression of `ℝ³` is smooth. -/
theorem contDiff_ballCompress (ε : ℝ) : ContDiff ℝ ∞ (ballCompress ε) := by
  rw [contDiff_euclidean]
  intro k
  exact (contDiff_compressLine ε).comp (contDiff_euclidean.1 contDiff_id k)

/-- The compression of `ℝ³` is the identity on the standard ball. -/
theorem ballCompress_of_mem_standardBall {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ standardBall) : ballCompress ε x = x := by
  ext k
  rw [ballCompress_apply, compressLine_of_abs_le hε (hx k)]

/-- The compression of `ℝ³` takes its values in the open cube of half-side `3 + ε`. -/
theorem abs_ballCompress_lt {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    |ballCompress ε x k| < 3 + ε :=
  abs_compressLine_lt hε (x k)

/-- The derivative of the compression of `ℝ³` is diagonal. -/
theorem fderiv_ballCompress_apply {ε : ℝ} (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (ballCompress ε) x v k = deriv (compressLine ε) (x k) * v k := by
  have hd : DifferentiableAt ℝ (ballCompress ε) x :=
    (contDiff_ballCompress ε).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hl : HasDerivAt (compressLine ε) (deriv (compressLine ε) (x k)) (x k) :=
    ((contDiff_compressLine ε).differentiable (by simp) (x k)).hasDerivAt
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hl.comp_hasFDerivAt x hp
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa [mul_comm] using h4

/-- The compression of `ℝ³` preserves the standard orientation. -/
theorem preserves_ballCompress {ε : ℝ} (hε : 0 < ε) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (ballCompress ε) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (ballCompress ε) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal fun k => deriv (compressLine ε) (x k) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_ballCompress_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  exact Finset.prod_pos fun k _ => deriv_compressLine_pos hε (x k)

end Skein
