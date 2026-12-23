/-
A path of constant unit spinors on the flat three-torus along which the perturbed gradient flows
from one eigenline to the other.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The flow between the two constant eigenspinors of the flat three-torus

The spinor `P + S j` with `P = eᵗ / √(e²ᵗ + e⁻²ᵗ)` and `S = e⁻ᵗ / √(e²ᵗ + e⁻²ᵗ)` has unit norm,
tends to `j` as `t → -∞` and to `1` as `t → +∞`, and moves by minus the vector field
`φ ↦ i φ i - ⟨φ, i φ i⟩ φ` of the linear map `φ ↦ i φ i` on the unit sphere.

* `MonopoleFloer.eigenSum`, `MonopoleFloer.eigenTurn`: the spinors `P + S j` and `-S + P j`.
* `MonopoleFloer.flowPath`: the path of constant points of the blow-up.
* `MonopoleFloer.hasDerivAt_flowUnstable`, `MonopoleFloer.hasDerivAt_flowStable`: its equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace MonopoleFloer

/-- The third imaginary unit `k`. -/
def unitK : ℍ[ℝ] := imQ (Pi.single 2 1)

/-- The spinor `P + S j`. -/
def eigenSum (P S : ℝ) : ℍ[ℝ] := P • (1 : ℍ[ℝ]) + S • unitJ

/-- The spinor `-S + P j`, orthogonal to `P + S j`. -/
def eigenTurn (P S : ℝ) : ℍ[ℝ] := eigenSum (-S) P

/-- The image of `P + S j` under `φ ↦ i φ i` is `-P + S j`. -/
theorem unitI_conj_eigenSum (P S : ℝ) : unitI * eigenSum P S * unitI = eigenSum (-P) S := by
  ext <;> simp [eigenSum, unitI, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The square norm of `P + S j`. -/
theorem norm_sq_eigenSum (P S : ℝ) : ‖eigenSum P S‖ ^ 2 = P ^ 2 + S ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [eigenSum, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- A point of the unit circle gives a unit spinor. -/
theorem norm_eigenSum {P S : ℝ} (h : P ^ 2 + S ^ 2 = 1) : ‖eigenSum P S‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_sq_eigenSum P S).trans h)

/-- At `P + S j` the number `Λ` of the perturbation with `μ = 1` is `S² - P²`. -/
theorem rate_eigenSum (P S : ℝ) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) (constantPoint (eigenSum P S)) =
      S ^ 2 - P ^ 2 := by
  simp only [rate, spinorGradient_constantPoint, one_smul, unitI_conj_eigenSum]
  simp [constantPoint, frameVolume_torusFrame_eq_haar, Quaternion.inner_def, eigenSum, unitJ,
    imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The vector field at the constant point of `P + S j` for `μ = 1`. -/
theorem blownGradient_eigenSum {P S : ℝ} (h : P ^ 2 + S ^ 2 = 1) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint (eigenSum P S)) =
      (0, 0, fun _ => eigenSum (-(2 * P * S ^ 2)) (2 * P ^ 2 * S)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp [blownGradient, gradient, starCurvature_torus, constantPoint, BlownUp.blowDown,
      quadratic, spinorInner, clifford, torusPerturbation, frameDeriv_fun_const]
  · simp [blownGradient, constantPoint]
  · funext y
    show spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint (eigenSum P S)) y -
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint (eigenSum P S)) • eigenSum P S = _
    rw [spinorGradient_constantPoint, rate_eigenSum, one_smul, unitI_conj_eigenSum]
    ext <;> simp [eigenSum, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination P * h
    · linear_combination -(S * h)

/-- The denominator `√(e²ᵗ + e⁻²ᵗ)`. -/
def flowNorm (t : ℝ) : ℝ := √(Real.exp (2 * t) + Real.exp (-(2 * t)))

/-- The coefficient of `1`, which grows from `0` to `1`. -/
def flowUnstable (t : ℝ) : ℝ := Real.exp t / flowNorm t

/-- The coefficient of `j`, which falls from `1` to `0`. -/
def flowStable (t : ℝ) : ℝ := Real.exp (-t) / flowNorm t

/-- The path of constant points from `j` to `1`. -/
def flowPath (t : ℝ) : BlownUp (FlatTorus 3) :=
  constantPoint (eigenSum (flowUnstable t) (flowStable t))

/-- The denominator is positive. -/
theorem flowNorm_pos (t : ℝ) : 0 < flowNorm t :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the denominator. -/
theorem flowNorm_sq (t : ℝ) : flowNorm t ^ 2 = Real.exp t ^ 2 + Real.exp (-t) ^ 2 := by
  rw [flowNorm, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- Reversal of time exchanges the coefficients. -/
theorem flowUnstable_neg (t : ℝ) : flowUnstable (-t) = flowStable t := by
  simp [flowUnstable, flowStable, flowNorm, mul_neg, add_comm]

/-- The coefficients lie on the unit circle. -/
theorem flowUnstable_sq_add (t : ℝ) : flowUnstable t ^ 2 + flowStable t ^ 2 = 1 := by
  have h := (flowNorm_pos t).ne'
  rw [flowUnstable, flowStable, div_pow, div_pow, ← add_div, ← flowNorm_sq, div_self]
  positivity

/-- The coefficient of `1` is positive. -/
theorem flowUnstable_pos (t : ℝ) : 0 < flowUnstable t :=
  div_pos (Real.exp_pos _) (flowNorm_pos t)

/-- The coefficient of `j` is positive. -/
theorem flowStable_pos (t : ℝ) : 0 < flowStable t :=
  div_pos (Real.exp_pos _) (flowNorm_pos t)

/-- The denominator is smooth. -/
theorem contDiff_flowNorm : ContDiff ℝ ∞ flowNorm :=
  ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).sqrt fun t => by
      simp only [Function.comp_apply]
      positivity

/-- The coefficient of `1` is smooth. -/
theorem contDiff_flowUnstable : ContDiff ℝ ∞ flowUnstable :=
  Real.contDiff_exp.div contDiff_flowNorm fun t => (flowNorm_pos t).ne'

/-- The coefficient of `j` is smooth. -/
theorem contDiff_flowStable : ContDiff ℝ ∞ flowStable :=
  (Real.contDiff_exp.comp contDiff_id.neg).div contDiff_flowNorm fun t => (flowNorm_pos t).ne'

/-- The logarithmic derivative of the denominator is `P² - S²`. -/
theorem hasDerivAt_flowNorm (t : ℝ) :
    HasDerivAt flowNorm ((flowUnstable t ^ 2 - flowStable t ^ 2) * flowNorm t) t := by
  have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have h2 := ((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg.exp
  have h3 := (h1.fun_add h2).sqrt (by positivity)
  refine h3.congr_deriv ?_
  simp only [id_eq, mul_one, flowUnstable, flowStable, div_pow]
  rw [show √(Real.exp (2 * t) + Real.exp (-(2 * t))) = flowNorm t from rfl,
    show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
    show Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  field_simp [(flowNorm_pos t).ne']
  ring

/-- The coefficient of `1` moves by `P' = 2 P S²`. -/
theorem hasDerivAt_flowUnstable (t : ℝ) :
    HasDerivAt flowUnstable (2 * flowStable t ^ 2 * flowUnstable t) t := by
  refine ((Real.hasDerivAt_exp t).fun_div (hasDerivAt_flowNorm t)
    (flowNorm_pos t).ne').congr_deriv ?_
  have h := flowUnstable_sq_add t
  have hn := (flowNorm_pos t).ne'
  rw [show (Real.exp t * flowNorm t -
      Real.exp t * ((flowUnstable t ^ 2 - flowStable t ^ 2) * flowNorm t)) / flowNorm t ^ 2 =
      Real.exp t / flowNorm t * (1 - (flowUnstable t ^ 2 - flowStable t ^ 2)) by
    field_simp]
  rw [show Real.exp t / flowNorm t = flowUnstable t from rfl]
  linear_combination -(flowUnstable t * h)

/-- The coefficient of `j` moves by `S' = -2 P² S`. -/
theorem hasDerivAt_flowStable (t : ℝ) :
    HasDerivAt flowStable (-(2 * flowUnstable t ^ 2) * flowStable t) t := by
  have h := (hasDerivAt_flowUnstable (-t)).comp t (hasDerivAt_id t).neg
  have e : flowUnstable ∘ (fun s => -id s) = flowStable := funext fun s => flowUnstable_neg s
  refine (e ▸ h).congr_deriv ?_
  rw [flowUnstable_neg, show flowStable (-t) = flowUnstable t by
    rw [← flowUnstable_neg, neg_neg]]
  ring

/-- The path is a path of configurations. -/
theorem isConfiguration_flowPath (t : ℝ) :
    IsConfiguration (torusFrame (d := 3)) (flowPath t) :=
  isConfiguration_constantPoint (norm_eigenSum (flowUnstable_sq_add t))

/-- The velocity of the path is minus the vector field. -/
theorem hasDerivAt_flowPath (t : ℝ) :
    HasDerivAt (fun s => eigenSum (flowUnstable s) (flowStable s))
      (-eigenSum (-(2 * flowUnstable t * flowStable t ^ 2))
        (2 * flowUnstable t ^ 2 * flowStable t)) t := by
  refine (((hasDerivAt_flowUnstable t).smul_const (1 : ℍ[ℝ])).add
    ((hasDerivAt_flowStable t).smul_const unitJ)).congr_deriv ?_
  simp only [eigenSum]
  module

/-- The coefficient of `j` tends to `1` and that of `1` to `0` at `-∞`. -/
theorem tendsto_flow_atBot :
    Tendsto flowUnstable atBot (𝓝 0) ∧ Tendsto flowStable atBot (𝓝 1) := by
  have hq : ∀ t, flowUnstable t = Real.exp (2 * t) * flowStable t := fun t => by
    rw [flowUnstable, flowStable, ← mul_div_assoc, ← Real.exp_add]
    ring_nf
  have hle : ∀ t, flowUnstable t ≤ Real.exp (2 * t) := fun t => by
    rw [hq]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    nlinarith [flowUnstable_sq_add t, flowUnstable_pos t, flowStable_pos t]
  have h0 : Tendsto flowUnstable atBot (𝓝 0) :=
    squeeze_zero (fun t => (flowUnstable_pos t).le) hle
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos))
  refine ⟨h0, ?_⟩
  have e : flowStable = fun t => √(1 - flowUnstable t ^ 2) := funext fun t => by
    rw [show 1 - flowUnstable t ^ 2 = flowStable t ^ 2 by linarith [flowUnstable_sq_add t],
      Real.sqrt_sq (flowStable_pos t).le]
  rw [e]
  simpa using ((h0.pow 2).const_sub 1).sqrt

/-- The coefficient of `1` tends to `1` and that of `j` to `0` at `+∞`. -/
theorem tendsto_flow_atTop :
    Tendsto flowUnstable atTop (𝓝 1) ∧ Tendsto flowStable atTop (𝓝 0) := by
  have h1 : flowUnstable = flowStable ∘ fun t => -t := funext fun t => by
    simp [← flowUnstable_neg]
  have h2 : flowStable = flowUnstable ∘ fun t => -t := funext fun t => by
    simp [flowUnstable_neg]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact tendsto_flow_atBot.2.comp tendsto_neg_atTop_atBot
  · rw [h2]
    exact tendsto_flow_atBot.1.comp tendsto_neg_atTop_atBot

/-- The denominator is at least one. -/
theorem one_le_flowNorm (t : ℝ) : 1 ≤ flowNorm t := by
  rw [flowNorm, Real.one_le_sqrt]
  rcases le_total 0 t with h | h
  · linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 * t by linarith), Real.exp_pos (-(2 * t))]
  · linarith [Real.one_le_exp (show (0 : ℝ) ≤ -(2 * t) by linarith), Real.exp_pos (2 * t)]

/-- The denominator tends to infinity at `+∞`. -/
theorem tendsto_flowNorm_atTop : Tendsto flowNorm atTop atTop := by
  refine tendsto_atTop_mono (fun t => ?_) Real.tendsto_exp_atTop
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Real.exp_nat_mul]
  push_cast
  linarith [Real.exp_pos (-(2 * t))]

end MonopoleFloer
