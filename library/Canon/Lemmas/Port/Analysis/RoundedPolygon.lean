import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Polygons with rounded corners

A sequence of points `P : ℤ → W` of a real normed space gives the smooth curve `rounded P`, which
at integer times is near the vertices and which runs along the segment from `P i` to `P (i + 1)`
at the times between `i + 1/4` and `i + 3/4`. It depends linearly on the vertices, so moving them
linearly gives a smooth family of curves.
-/

noncomputable section

open Set Real MeasureTheory Filter
open scoped ContDiff Topology

namespace Port

/-- The weight of the outgoing edge at the corner: it rises from `0` at `-1/4` to `1` at `1/4`. -/
def cornerWeight (t : ℝ) : ℝ := smoothTransition (2 * t + 1 / 2)

/-- The weight of a corner is continuous. -/
lemma continuous_cornerWeight : Continuous cornerWeight :=
  smoothTransition.continuous.comp (by fun_prop)

/-- The weight of a corner lies between zero and one. -/
lemma cornerWeight_mem_Icc (t : ℝ) : cornerWeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The weight of a corner vanishes before the corner. -/
lemma cornerWeight_of_le {t : ℝ} (h : t ≤ -(1 / 4)) : cornerWeight t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The weight of a corner is one after the corner. -/
lemma cornerWeight_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : cornerWeight t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The weights at opposite times add up to one. -/
lemma cornerWeight_add_neg (t : ℝ) : cornerWeight t + cornerWeight (-t) = 1 := by
  have h := expNegInvGlue.nonneg
  simp only [cornerWeight, smoothTransition]
  rw [show (1 : ℝ) - (2 * t + 1 / 2) = 2 * -t + 1 / 2 by ring,
    show (1 : ℝ) - (2 * -t + 1 / 2) = 2 * t + 1 / 2 by ring,
    add_comm (expNegInvGlue (2 * -t + 1 / 2)) (expNegInvGlue (2 * t + 1 / 2)), ← add_div]
  refine div_self ?_
  have := smoothTransition.pos_denom (2 * t + 1 / 2)
  rw [show (1 : ℝ) - (2 * t + 1 / 2) = 2 * -t + 1 / 2 by ring] at this
  exact this.ne'

/-- The rounded ramp: the primitive of the weight that vanishes before the corner, hence is the
identity after it. -/
def edgeRamp (t : ℝ) : ℝ := ∫ u in (-(1 / 4) : ℝ)..t, cornerWeight u

/-- The ramp has the weight as its derivative. -/
lemma hasDerivAt_edgeRamp (t : ℝ) : HasDerivAt edgeRamp (cornerWeight t) t :=
  (continuous_cornerWeight.integral_hasStrictDerivAt _ t).hasDerivAt

/-- The derivative of the ramp is the weight. -/
lemma deriv_edgeRamp : deriv edgeRamp = cornerWeight :=
  funext fun t => (hasDerivAt_edgeRamp t).deriv

/-- The rounded ramp is smooth. -/
lemma contDiff_edgeRamp : ContDiff ℝ ∞ edgeRamp :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_edgeRamp t).differentiableAt, by
    rw [deriv_edgeRamp]
    exact smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)⟩

/-- The ramp vanishes before the corner. -/
lemma edgeRamp_of_le {t : ℝ} (h : t ≤ -(1 / 4)) : edgeRamp t = 0 := by
  rw [edgeRamp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
  · simp
  · rw [uIcc_of_ge h] at hu
    exact cornerWeight_of_le hu.2

/-- The value of the ramp at a quarter. -/
lemma edgeRamp_quarter : edgeRamp (1 / 4) = 1 / 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable cornerWeight volume a b :=
    fun a b => continuous_cornerWeight.intervalIntegrable a b
  have hi' : IntervalIntegrable (fun u => cornerWeight (-u)) volume (-(1 / 4)) (1 / 4) :=
    (continuous_cornerWeight.comp continuous_neg).intervalIntegrable _ _
  have h := intervalIntegral.integral_comp_neg (a := -(1 / 4 : ℝ)) (b := 1 / 4) cornerWeight
  rw [neg_neg] at h
  have hs := intervalIntegral.integral_add (hi (-(1 / 4)) (1 / 4)) hi'
  simp only [cornerWeight_add_neg, intervalIntegral.integral_const, smul_eq_mul, mul_one, h] at hs
  rw [edgeRamp]
  linarith

/-- The ramp is the identity after the corner. -/
lemma edgeRamp_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : edgeRamp t = t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable cornerWeight volume a b :=
    fun a b => continuous_cornerWeight.intervalIntegrable a b
  rw [edgeRamp, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (1 / 4)) (hi _ t),
    intervalIntegral.integral_congr (a := 1 / 4) (b := t) (g := fun _ => (1 : ℝ)) fun u hu => ?_]
  · rw [show (∫ u in (-(1 / 4) : ℝ)..1 / 4, cornerWeight u) = 1 / 4 from edgeRamp_quarter]
    simp
  · rw [uIcc_of_le h] at hu
    exact cornerWeight_of_ge hu.1

/-- The ramp increases. -/
lemma monotone_edgeRamp : Monotone edgeRamp :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_edgeRamp t).differentiableAt) fun t => by
    rw [deriv_edgeRamp]; exact (cornerWeight_mem_Icc t).1

/-- The identity less the ramp increases. -/
lemma monotone_sub_edgeRamp : Monotone fun t => t - edgeRamp t :=
  monotone_of_deriv_nonneg
    (fun t => ((hasDerivAt_id t).sub (hasDerivAt_edgeRamp t)).differentiableAt) fun t => by
    rw [show (fun t => t - edgeRamp t) = id - edgeRamp from rfl,
      ((hasDerivAt_id t).sub (hasDerivAt_edgeRamp t)).deriv]
    linarith [(cornerWeight_mem_Icc t).2]

/-- The ramp is nowhere negative. -/
lemma edgeRamp_nonneg (t : ℝ) : 0 ≤ edgeRamp t := by
  rcases le_total t (-(1 / 4)) with h | h
  · rw [edgeRamp_of_le h]
  · exact (edgeRamp_of_le le_rfl).symm.le.trans (monotone_edgeRamp h)

/-- The ramp lies above the identity. -/
lemma le_edgeRamp (t : ℝ) : t ≤ edgeRamp t := by
  rcases le_total (1 / 4) t with h | h
  · rw [edgeRamp_of_ge h]
  · have := monotone_sub_edgeRamp h
    simp only [edgeRamp_quarter, sub_self] at this
    linarith

/-- Bounds on the ramp and on its excess over the identity near the corner. -/
lemma edgeRamp_mem_Icc {t : ℝ} (h : |t| ≤ 1 / 4) :
    edgeRamp t ∈ Icc 0 (1 / 4 : ℝ) ∧ edgeRamp t - t ∈ Icc 0 (1 / 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := monotone_edgeRamp h2
  have := monotone_sub_edgeRamp h1
  simp only [edgeRamp_quarter, edgeRamp_of_le (le_refl (-(1 / 4 : ℝ)))] at *
  exact ⟨⟨edgeRamp_nonneg t, by linarith⟩, by linarith [le_edgeRamp t], by linarith⟩

section Curve

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The rounded corner at the vertex `i`. -/
def polygonCorner (P : ℤ → W) (i : ℤ) (t : ℝ) : W :=
  P i + (t - i) • (P i - P (i - 1)) +
    edgeRamp (t - i) • (P (i + 1) - P i - (P i - P (i - 1)))

/-- The polygon with vertices `P i` at the integer times `i`, with its corners rounded. -/
def rounded (P : ℤ → W) (t : ℝ) : W := polygonCorner P (round t) t

end Curve

end Port
