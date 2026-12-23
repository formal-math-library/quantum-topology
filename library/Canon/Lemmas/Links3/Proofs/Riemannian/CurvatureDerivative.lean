import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Published3.Riemannian.ConnectionCurvature

/-!
# The covariant derivative of the curvature tensor

The proofs about Ricci flow compute the components `∇_a R_{ijkl}` from Levi-Civita data over an
algebra of functions.  For the data of a metric they are those of the official covariant derivative
of the curvature of the Levi-Civita connection, with the last index lowered by the metric.

## Main results

* `Published3.Links.LeviCivitaData.nablaRm_eq`
-/

open Riemannian Riemannian.Coord TensorCalc Function

namespace Published3.Links.LeviCivitaData

/-- The covariant derivative of the curvature tensor with all indices down, from the one with the
last index up. -/
theorem nablaRm_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
    (C : LeviCivita ι A) (a i j k l : ι) :
    C.nablaRm a i j k l = ∑ m, covCurv C.d C.Γ a i j k m * C.g m l := by
  have h0 : ∀ m, update (quad i j k l) (Sum.inl 0) m = quad m j k l := fun m => by
    funext o; rcases o with o | (_ | _) <;> [fin_cases o; skip; skip] <;> simp [quad]
  have h1 : ∀ m, update (quad i j k l) (Sum.inl 1) m = quad i m k l := fun m => by
    funext o; rcases o with o | (_ | _) <;> [fin_cases o; skip; skip] <;> simp [quad]
  have h2 : ∀ m, update (quad i j k l) (Sum.inr false) m = quad i j m l := fun m => by
    funext o; rcases o with o | (_ | _) <;> [fin_cases o; skip; skip] <;> simp [quad]
  have h3 : ∀ m, update (quad i j k l) (Sum.inr true) m = quad i j k m := fun m => by
    funext o; rcases o with o | (_ | _) <;> [fin_cases o; skip; skip] <;> simp [quad]
  have hs : ∀ (F : ι → A) (G : ι → ι → A),
      ∑ m, (∑ q, F q * G q m) * C.g m l = ∑ q, F q * ∑ m, G q m * C.g m l := fun F G => by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hc : C.d a (C.rmLow i j k l) = ∑ m, C.d a (C.R i j k m) * C.g m l +
      (∑ m, (∑ q, C.Γ a q m * C.R i j k q) * C.g m l + ∑ m, C.Γ a l m * C.rmLow i j k m) := by
    have h₁ : ∑ m, (∑ q, C.Γ a q m * C.R i j k q) * C.g m l =
        ∑ m, C.R i j k m * ∑ q, C.Γ a m q * C.g q l := by
      rw [← hs]
      simp only [mul_comm]
    have h₂ : ∑ m, C.Γ a l m * C.rmLow i j k m =
        ∑ m, C.R i j k m * ∑ q, C.Γ a l q * C.g m q := by
      simp only [LeviCivita.rmLow, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [h₁, h₂, LeviCivita.rmLow, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, C.compat, Finset.sum_add_distrib, mul_add,
      mul_comm (C.d a _)]
    ring
  rw [LeviCivita.nablaRm, LeviCivita.nabla, cov_cons, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_bool]
  simp only [h0, h1, h2, h3, C.rm_quad, hc, covCurv, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hs]
  change _ - (∑ m, C.Γ a i m * C.rmLow m j k l + ∑ m, C.Γ a j m * C.rmLow i m k l +
      (∑ m, C.Γ a l m * C.rmLow i j k m + ∑ m, C.Γ a k m * C.rmLow i j m l)) =
    ∑ m, C.d a (C.R i j k m) * C.g m l + ∑ m, (∑ q, C.Γ a q m * C.R i j k q) * C.g m l -
      ∑ m, C.Γ a k m * C.rmLow i j m l - ∑ m, C.Γ a i m * C.rmLow m j k l -
        ∑ m, C.Γ a j m * C.rmLow i m k l
  ring

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}

/-- **The covariant derivative of the curvature tensor.**  The component `∇_a R_{ijkl}` is the
official covariant derivative of the curvature of the Levi-Civita connection on coordinate vectors,
paired with the last one. -/
theorem nablaRm_eq (h : IsRealised C g U φ) (y : U) (a i j k l : Fin n) :
    φ y (C.nablaRm a i j k l) = g y (Published3.Riemannian.connectionCurvatureDeriv (christoffel g) y
      (vec a) (vec i) (vec j) (vec k)) (vec l) := by
  have hR : ∀ (z : U) i j k l, φ z (curv C.d C.Γ i j k l) = riem g i j k l z := eval_R h
  rw [nablaRm_eq_sum, map_sum, bilin_eq_sum (g y)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, h.metric]
  refine congrArg (· * gram g y m l) (Eq.trans ?_ (covCurvature_vec h.isMetricOn y.2 a i j k m).symm)
  simp only [covCurv, covRiem, map_add, map_sub, map_sum, map_mul, hR, eval_Γ h,
    h.deriv _ _ fun z => hR z i j k m]
  ring

end Published3.Links.LeviCivitaData
