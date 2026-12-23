import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCommutator
import Canon.Lemmas.Riemannian.Tensor.Quadratic
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Published3.Riemannian.TensorInner

/-!
# Iterated covariant derivatives of the curvature tensor

The proofs about Ricci flow compute the covariant derivatives `∇ᵏ Rm` of the curvature tensor and
their norms from Levi-Civita data over an algebra of functions.  For data realised by a metric in
coordinates they have the values of the official ones.

## Main results

* `Published3.Links.LeviCivitaData.curvDeriv_eq`: the components of `∇ᵏ Rm`.
* `Published3.Links.LeviCivitaData.curvSq_eq`: the squared norm `|∇ᵏ Rm|²`.
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.LeviCivitaData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}
  (h : IsRealised C g U φ)

include h

/-- **The covariant derivatives of the curvature tensor.**  The `k`-th one has the components of the
official `k`-th covariant derivative of the Riemann tensor of the metric. -/
theorem curvDeriv_eq (k : ℕ) (y : U) (I : Fin (4 + k) → Fin n) :
    φ y (C.curvDeriv k I) = Published3.Riemannian.iteratedCovariantDerivative g
      (Published3.Riemannian.riemannTensor g) k I y := by
  induction k generalizing y with
  | zero =>
    change φ y (∑ m, C.R (I 0) (I 1) (I 2) m * C.g m (I 3)) = _
    rw [map_sum]
    simp only [map_mul, eval_R h, h.metric]
    exact (bilin_eq_sum (g y) _ (vec (I 3))).symm
  | succ k ih =>
    have e : (fun s => I ((finSuccEquiv (4 + k)).symm s)) = cons (I 0) (Fin.tail I) :=
      funext fun s => by cases s <;> rfl
    refine (congrArg (fun J => φ y (C.nabla (C.curvDeriv k) J)) e).trans
      ((CovariantCommutator.nabla_eq h ih y (I 0) (Fin.tail I)).trans ?_)
    rw [Fin.cons_self_tail]
    rfl

/-- **The norms of the covariant derivatives of the curvature tensor.** -/
theorem curvSq_eq (k : ℕ) (y : U) :
    φ y (C.curvSq k) = Published3.Riemannian.tensorNormSq g
      (Published3.Riemannian.iteratedCovariantDerivative g
        (Published3.Riemannian.riemannTensor g) k) y := by
  rw [LeviCivita.curvSq, map_inner]
  simp only [curvDeriv_eq h, eval_G h]
  rfl

end Published3.Links.LeviCivitaData
