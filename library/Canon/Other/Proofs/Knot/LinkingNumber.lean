import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linking number

The linking number of two disjoint closed curves in space is given by the Gauss double integral.
That the integral is an integer is proved in `Canon.Lemmas.Knot.GaussIntegral`.
-/

noncomputable section

namespace Canon

/-- The Gauss integral of two closed curves `γ` and `δ` of period one: the mixed product of
`γ'(s)`, `δ'(t)` and `γ(s) - δ(t)` over the cubed distance, integrated over a period in each
parameter and divided by `4π`. With this order of the factors a circle threaded positively
gives `+1`; for curves that meet or are not continuously differentiable the value carries no
meaning. -/
def gaussLinkingIntegral (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    (Matrix.of ![(deriv γ s).ofLp, (deriv δ t).ofLp, (γ s - δ t).ofLp]).det / ‖γ s - δ t‖ ^ 3

/-- Two parametrised closed curves in space that do not meet. They need not be regular or
injective.

-/
structure AreDisjointLoops (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff_left : ContDiff ℝ 1 γ
  contDiff_right : ContDiff ℝ 1 δ
  periodic_left : Function.Periodic γ 1
  periodic_right : Function.Periodic δ 1
  apply_ne : ∀ s t, γ s ≠ δ t

/-- The linking number of two disjoint oriented closed curves, as the value of their Gauss
integral.

-/
def linkingNumber {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (_h : AreDisjointLoops γ δ) : ℤ :=
  round (gaussLinkingIntegral γ δ)

namespace Link

variable (L : Link)

/-- Two different components of a link are disjoint loops. -/
lemma areDisjointLoops {i j : Fin L.numComponents} (h : i ≠ j) :
    AreDisjointLoops (L.curve i) (L.curve j) where
  contDiff_left := (L.smooth i).of_le (by simp)
  contDiff_right := (L.smooth j).of_le (by simp)
  periodic_left := L.periodic i
  periodic_right := L.periodic j
  apply_ne s t hst := h (L.eq_imp i j s t hst).1

/-- The linking number of two different components of an oriented link.
-/
def linkingNumber {i j : Fin L.numComponents} (h : i ≠ j) : ℤ :=
  Canon.linkingNumber (L.areDisjointLoops h)

/-- The total linking number: the sum of the linking numbers over the unordered pairs of
different components.
-/
def totalLinkingNumber : ℤ :=
  ∑ p : {p : Fin L.numComponents × Fin L.numComponents // p.1 < p.2}, L.linkingNumber p.2.ne

end Link

end Canon
