import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Riemannian.Entropy.Local.CoordinateGradient
import Canon.Published3.Riemannian.GradientEstimate

/-!
# The quantity of Hamilton's gradient estimate: two versions that agree

The proofs about Ricci flow use the quantity `a |df|² / f + f log f`, with `|df|²` written in the
components of the inverse metric. It is the official quantity `a |∇f|² / f - f log (A / f)` with the
bound `A = 1`, at every point of an open set on which the metric is one.
-/

open Riemannian Riemannian.Coord

namespace Published3.Links.GradientEstimate

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The inner product of the differentials of two functions, in components, is the inner product of
their gradients. -/
theorem gradInner_eq (hg : IsMetricOn g U) (hy : y ∈ U) (f h : Space n → ℝ) :
    gradInner g f h y = g y (Published3.Riemannian.gradient g f y)
      (Published3.Riemannian.gradient g h y) := by
  have h1 : g y (Published3.Riemannian.gradient g f y) = fderiv ℝ f y := by
    rw [Published3.Riemannian.gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]
  rw [h1, fderiv_apply_eq_sum f y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Published3.Riemannian.gradient_eq_inverse, LeviCivitaData.inverse_apply_eq_sum hg hy,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ginv_symm hg y i j, mul_comm (pd i f y), ← mul_assoc]
  rfl

/-- The two versions of the quantity of Hamilton's gradient estimate agree. -/
theorem gradientQuantity_eq (hg : IsMetricOn g U) (hy : y ∈ U) (a : ℝ) (f : Space n → ℝ) :
    gradientQuantity g a f y = Published3.Riemannian.hamiltonGradientQuantity g a 1 f y := by
  rw [gradientQuantity, Published3.Riemannian.hamiltonGradientQuantity, gradInner_eq hg hy, one_div,
    Real.log_inv, mul_neg, sub_neg_eq_add, div_eq_mul_inv]

end Published3.Links.GradientEstimate
