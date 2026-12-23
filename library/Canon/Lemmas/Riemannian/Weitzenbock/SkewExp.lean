/-
The exponential of a skew endomorphism that commutes with Clifford multiplication.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.SpinLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Skew exponentials

On a complete space the exponential of a skew endomorphism is orthogonal, with inverse the
exponential of the negative, and if the endomorphism commutes with the Clifford generators it
lifts the identity rotation.
-/

open NormedSpace
open scoped ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The exponential of endomorphisms is smooth. -/
theorem contDiff_exp_clm : ContDiff ℝ ∞ (exp : (W →L[ℝ] W) → W →L[ℝ] W) :=
  contDiff_iff_contDiffAt.2 fun X => (exp_analytic X).contDiffAt

/-- The exponential of the negative is the inverse. -/
theorem exp_mul_exp_neg (X : W →L[ℝ] W) : exp X * exp (-X) = 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • -X)) 0 t := fun t =>
    ((hasDerivAt_exp_smul_const X t).mul (hasDerivAt_exp_smul_const' (-X) t)).congr_deriv
      (by noncomm_ring)
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simpa using e

/-- The exponential of a skew endomorphism is orthogonal. -/
theorem inner_exp_map {X : W →L[ℝ] W} (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v)) (u v : W) :
    inner ℝ (exp X u) (exp X v) = inner ℝ u v := by
  have h1 : ∀ (w : W) (t : ℝ),
      HasDerivAt (fun t : ℝ => exp (t • X) w) (X (exp (t • X) w)) t := fun w t =>
    (ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' X t)
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => inner ℝ (exp (t • X) u) (exp (t • X) v)) 0 t :=
    fun t => ((h1 u t).inner ℝ (h1 v t)).congr_deriv (by rw [hX, add_neg_cancel])
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) 1 0
  simpa using e

/-- The exponential of a skew endomorphism commuting with the generators lifts the identity. -/
theorem isLift_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → W →L[ℝ] W} {X : W →L[ℝ] W}
    (hX : ∀ u v, inner ℝ (X u) v = -inner ℝ u (X v)) (hc : ∀ a, Commute X (γ a)) :
    IsLift γ (fun a b => if a = b then 1 else 0) (exp X) (exp (-X)) where
  orth a b := (IsLift.one γ).orth a b
  inv_mul := by simpa using exp_mul_exp_neg (-X)
  mul_inv := exp_mul_exp_neg X
  inner_map := inner_exp_map hX
  conj a := by
    rw [((hc a).symm.exp_right).symm.eq, mul_assoc, exp_mul_exp_neg, mul_one]
    simp [ite_smul]

end Weitzenbock

end Riemannian
