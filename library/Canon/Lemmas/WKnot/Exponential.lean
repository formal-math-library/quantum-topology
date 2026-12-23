import Canon.WKnot.Exponential
import Canon.RingTheory.PowerSeries.ExpExpansion
import Canon.Lemmas.WKnot.CompletionGraded
import Canon.Lemmas.WKnot.ExpansionFormula
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The exponential of the graded completion of the space of arrow diagrams

Properties of `WKnot.ArrowSpace.Completion.exp`, the formal exponential `∑ aⁿ / n!` of the
graded completion of the space of arrow diagrams on a long line.

* On the elements without term of degree zero it is the sum of the exponential series in the
  topology of the completion (`WKnot.ArrowSpace.Completion.hasSum_formalExp`), and so Mathlib's
  `NormedSpace.exp` (`WKnot.ArrowSpace.Completion.exp_eq_normedSpaceExp`).
* Under the identification `WKnot.ArrowSpace.Completion.gradedEquiv` it is the exponential
  `GradedCompletion.exp` of the graded completion of a graded algebra
  (`WKnot.ArrowSpace.Completion.gradedEquiv_exp`), from which it takes the addition formula and
  its inverse, the logarithm.
* Formula (22) of Bar-Natan and Dancso with this exponential and the substitution
  `LaurentPolynomial.expSubstB` (`WKnot.LongGaussDiagram.expansion_eq_formalExp`).
-/

namespace WKnot

open Finset

namespace ArrowSpace

namespace Completion

/-- The term of degree `m` of the exponential, as a finite sum in the space of arrow
diagrams. -/
theorem coe_formalExp_apply (a : Completion) (m : ℕ) :
    (exp a m : ArrowSpace) =
      ∑ n ∈ range (m + 1), ((n.factorial : ℚ)⁻¹) • ((a ^ n) m : ArrowSpace) := by
  rw [exp, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Completion.smul_apply, Submodule.coe_smul]

/-- On an element without term of degree zero the exponential series converges to the
exponential, in the topology of the graded completion. -/
theorem hasSum_formalExp {a : Completion} (ha : a 0 = 0) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n) (exp a) :=
  hasSum_exp_aux ha

/-- On an element without term of degree zero the exponential is Mathlib's exponential of
the topological algebra. -/
theorem exp_eq_normedSpaceExp {a : Completion} (ha : a 0 = 0) : exp a = NormedSpace.exp a :=
  (hasSum_formalExp ha).unique (hasSum_exp ha)

/-- The identification with the graded completion of a graded algebra sends the unit to the
unit. -/
theorem gradedEquiv_one : gradedEquiv 1 = 1 := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_gradedEquiv_apply, GradedCompletion.component_one, coe_one_apply]

/-- The identification with the graded completion of a graded algebra respects products. -/
theorem gradedEquiv_mul' (x y : GradedCompletion degreePart) :
    gradedEquiv (x * y) = gradedEquiv x * gradedEquiv y :=
  gradedEquiv_mul x y

/-- The identification with the graded completion of a graded algebra respects powers. -/
theorem gradedEquiv_pow (x : GradedCompletion degreePart) (n : ℕ) :
    gradedEquiv (x ^ n) = gradedEquiv x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gradedEquiv_one]
  | succ n ih => rw [pow_succ, pow_succ, gradedEquiv_mul', ih]

/-- The identification with the graded completion of a graded algebra carries the exponential
`GradedCompletion.exp` to the exponential of the completion of the space of arrow diagrams. -/
theorem gradedEquiv_exp (x : GradedCompletion degreePart) :
    gradedEquiv (GradedCompletion.exp x) = exp (gradedEquiv x) := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_gradedEquiv_apply, GradedCompletion.component_exp, coe_formalExp_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← gradedEquiv_pow, coe_gradedEquiv_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- The term of degree zero of the image of an element of `GradedCompletion degreePart`
vanishes exactly when its component of degree zero does. -/
theorem component_zero_symm {a : Completion} (ha : a 0 = 0) :
    GradedCompletion.component degreePart 0 (gradedEquiv.symm a) = 0 := by
  have h := coe_gradedEquiv_apply (gradedEquiv.symm a) 0
  rw [LinearEquiv.apply_symm_apply, ha, Submodule.coe_zero] at h
  exact h.symm

/-- The exponential as the image of `GradedCompletion.exp`. -/
theorem exp_eq_gradedEquiv (a : Completion) :
    exp a = gradedEquiv (GradedCompletion.exp (gradedEquiv.symm a)) := by
  rw [gradedEquiv_exp, LinearEquiv.apply_symm_apply]

/-- The exponential of `0` is `1`. -/
theorem formalExp_zero : exp (0 : Completion) = 1 := by
  rw [exp_eq_gradedEquiv, map_zero, GradedCompletion.exp_zero, gradedEquiv_one]

/-- The space of arrow diagrams being commutative, so is its graded completion. -/
theorem mul_comm'' (a b : Completion) : a * b = b * a :=
  mul_comm_of_forall mul_comm' a b

/-- The addition formula: the exponential of a sum of two elements without term of degree
zero is the product of their exponentials. -/
theorem formalExp_add {a b : Completion} (ha : a 0 = 0) (hb : b 0 = 0) :
    exp (a + b) = exp a * exp b := by
  have hc : Commute (gradedEquiv.symm a) (gradedEquiv.symm b) := by
    apply gradedEquiv.injective
    rw [gradedEquiv_mul', gradedEquiv_mul', LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, mul_comm'']
  rw [exp_eq_gradedEquiv, map_add,
    GradedCompletion.exp_add (component_zero_symm ha) (component_zero_symm hb) hc,
    gradedEquiv_mul', ← exp_eq_gradedEquiv, ← exp_eq_gradedEquiv]

/-- The exponentials of `a` and of `-a` are inverse to each other, for `a` without term of
degree zero. -/
theorem formalExp_mul_formalExp_neg {a : Completion} (ha : a 0 = 0) : exp a * exp (-a) = 1 := by
  have hn : (-a) 0 = 0 := by rw [Completion.neg_apply, ha, neg_zero]
  rw [← formalExp_add ha hn, add_neg_cancel, formalExp_zero]

/-- The exponential is one to one on the elements without term of degree zero: an element is
recovered from its exponential by the logarithm `GradedCompletion.log`. -/
theorem formalExp_injective {a b : Completion} (ha : a 0 = 0) (hb : b 0 = 0)
    (h : exp a = exp b) : a = b := by
  rw [exp_eq_gradedEquiv, exp_eq_gradedEquiv] at h
  have h' := congrArg GradedCompletion.log (gradedEquiv.injective h)
  rw [GradedCompletion.log_exp (component_zero_symm ha),
    GradedCompletion.log_exp (component_zero_symm hb)] at h'
  exact gradedEquiv.symm.injective h'

end Completion

end ArrowSpace

/-- The substitution `LaurentPolynomial.expSubstB` is the evaluation at the unit `e ^ x` of
the ring of rational power series. -/
theorem expSubstB_eq_eval₂ (p : LaurentPolynomial ℤ) :
    LaurentPolynomial.expSubstB p =
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.isUnit_exp ℚ).unit
        p := by
  have hu : PowerSeries.expUnitB 1 = (PowerSeries.isUnit_exp ℚ).unit := by
    refine Units.ext ?_
    rw [IsUnit.unit_spec]
    show PowerSeries.rescale 1 (PowerSeries.exp ℚ) = PowerSeries.exp ℚ
    rw [PowerSeries.rescale_one, RingHom.id_apply]
  rw [LaurentPolynomial.expSubstB, LaurentPolynomial.expExpansion, hu]

namespace LongGaussDiagram

open ArrowSpace ArrowSpace.Completion

/-- The exponent of formula (22) has no term of degree zero. -/
theorem exponent_apply_zero (K : LongGaussDiagram) {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) :
    (K.selfLinking • arrow - wheelSeries (PowerSeries.logOf f)) 0 = 0 := by
  have h1 : (K.selfLinking • arrow) 0 = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ K.selfLinking arrow, Completion.smul_apply]
    have : arrow 0 = 0 := Subtype.ext (by rw [coe_arrow_apply, if_neg (by decide)]; rfl)
    rw [this, smul_zero]
  have h2 : wheelSeries (PowerSeries.logOf f) 0 = 0 := by
    rw [wheelSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_logOf hf, zero_smul]
  rw [Completion.sub_apply, h1, h2, sub_zero]

/-- **Formula (22)** with the exponential of the graded completion and the substitution
`t = e ^ x`: the expansion of a diagram is the exponential of the self-linking number times
the arrow minus the series of wheels of the logarithm of the Alexander polynomial at `e ^ x`,
for every representative `t ^ n * A(K)`. -/
theorem expansion_eq_formalExp (K : LongGaussDiagram) (n : ℤ) :
    K.expansion = exp (K.selfLinking • arrow -
      wheelSeries (PowerSeries.logOf
        (LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander)))) := by
  have hc : PowerSeries.constantCoeff
      (LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander)) = 1 := by
    rw [expSubstB_eq_eval₂, eval₂_T_mul_alexander]
    exact constantCoeff_zpow_exp_mul n K.constantCoeff_alexanderExp
  rw [exp_eq_normedSpaceExp (K.exponent_apply_zero hc), expSubstB_eq_eval₂]
  exact K.expansion_eq_exp n

end LongGaussDiagram

end WKnot
