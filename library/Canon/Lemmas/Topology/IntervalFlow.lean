import Canon.Lemmas.Topology.HomotopyAutAction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UnitInterval

/-!
# The flow of the real line on the unit interval

The additive group of the real numbers, written multiplicatively, acts continuously on the unit
interval by `s • r = eˢ r / (1 - r + eˢ r)`: the flow that fixes the two ends and moves every
other point towards `1` for `s > 0`. `unitInterval.flowHom` is its action map to the monoid of
self-homotopy-equivalences of the interval.
-/

noncomputable section

open unitInterval

namespace unitInterval

/-- For `0 < a` and `r` in the unit interval, the number `1 - r + a * r` is positive. -/
theorem flow_den_pos {a : ℝ} (ha : 0 < a) (r : I) : 0 < 1 - (r : ℝ) + a * r := by
  rcases lt_or_ge (r : ℝ) 1 with h | h
  · have := mul_nonneg ha.le r.2.1
    linarith
  · have h1 : (r : ℝ) = 1 := le_antisymm r.2.2 h
    rw [h1]
    linarith

/-- The point `a r / (1 - r + a r)` of the unit interval, for `a > 0`. -/
def flowPoint (a : ℝ) (ha : 0 < a) (r : I) : I :=
  ⟨a * r / (1 - r + a * r), div_nonneg (mul_nonneg ha.le r.2.1) (flow_den_pos ha r).le,
    (div_le_one (flow_den_pos ha r)).2 (by have := r.2.2; linarith)⟩

/-- The flow of the real line on the unit interval, as an action of the multiplicative copy of
the additive group of the real numbers. -/
@[reducible]
def flowMulAction : MulAction (Multiplicative ℝ) I where
  smul g r := flowPoint (Real.exp (Multiplicative.toAdd g)) (Real.exp_pos _) r
  one_smul r := Subtype.ext (by
    show Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)) * (r : ℝ) /
      (1 - r + Real.exp (Multiplicative.toAdd (1 : Multiplicative ℝ)) * r) = r
    rw [toAdd_one, Real.exp_zero, one_mul, sub_add_cancel, div_one])
  mul_smul g h r := Subtype.ext (by
    have hd := (flow_den_pos (Real.exp_pos (Multiplicative.toAdd h)) r).ne'
    show Real.exp (Multiplicative.toAdd (g * h)) * (r : ℝ) /
        (1 - r + Real.exp (Multiplicative.toAdd (g * h)) * r) =
      Real.exp (Multiplicative.toAdd g) *
          (Real.exp (Multiplicative.toAdd h) * r /
            (1 - r + Real.exp (Multiplicative.toAdd h) * r)) /
        (1 - Real.exp (Multiplicative.toAdd h) * r /
            (1 - r + Real.exp (Multiplicative.toAdd h) * r) +
          Real.exp (Multiplicative.toAdd g) *
            (Real.exp (Multiplicative.toAdd h) * r /
              (1 - r + Real.exp (Multiplicative.toAdd h) * r)))
    rw [toAdd_mul, Real.exp_add]
    generalize Real.exp (Multiplicative.toAdd g) = a at *
    generalize Real.exp (Multiplicative.toAdd h) = b at *
    have e : 1 - b * (r : ℝ) / (1 - r + b * r) + a * (b * r / (1 - r + b * r)) =
        (1 - r + a * b * r) / (1 - r + b * r) := by
      field_simp
      ring
    rw [e, mul_div_assoc', div_div_div_cancel_right₀ hd, mul_assoc])

/-- The flow is continuous in the time and the point together. -/
theorem continuousSMul_flow : @ContinuousSMul (Multiplicative ℝ) I flowMulAction.toSMul _ _ :=
  @ContinuousSMul.mk _ _ flowMulAction.toSMul _ _ (by
    have he : Continuous fun p : Multiplicative ℝ × I => Real.exp (Multiplicative.toAdd p.1) :=
      Real.continuous_exp.comp (continuous_toAdd.comp continuous_fst)
    have hr : Continuous fun p : Multiplicative ℝ × I => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk ((he.mul hr).div ((continuous_const.sub hr).add (he.mul hr))
      fun p => (flow_den_pos (Real.exp_pos _) p.2).ne') _)

/-- The action map of the flow: a homomorphism from the real line to the monoid of
self-homotopy-equivalences of the unit interval. -/
def flowHom : Multiplicative ℝ →* ContinuousMap.HomotopyAut I :=
  letI := flowMulAction
  haveI := continuousSMul_flow
  ContinuousMap.HomotopyAut.ofAction (Multiplicative ℝ) I

/-- The homomorphism `flowHom` is continuous. -/
theorem continuous_flowHom : Continuous flowHom :=
  letI := flowMulAction
  haveI := continuousSMul_flow
  ContinuousMap.HomotopyAut.continuous_ofAction (Multiplicative ℝ) I

/-- The flow at the time `g` sends a point `r` of the unit interval to the quotient of `exp g * r`
by `1 - r + exp g * r`. -/
theorem flowHom_apply (g : Multiplicative ℝ) (r : I) :
    (((flowHom g).1 r : I) : ℝ) =
      Real.exp (Multiplicative.toAdd g) * r / (1 - r + Real.exp (Multiplicative.toAdd g) * r) :=
  rfl

end unitInterval

end
