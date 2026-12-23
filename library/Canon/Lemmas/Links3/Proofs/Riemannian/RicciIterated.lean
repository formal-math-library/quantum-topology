import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Riemannian.Tensor.RicciDeriv
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.TwoTensor

/-!
# The iterated covariant derivatives of the Ricci tensor

The proofs about Ricci flow compute the components of `∇ᵏ Ric` from Levi-Civita data over an algebra
of functions.  For the data of a metric they are those of the official iterated covariant derivative
of the Ricci tensor.

## Main results

* `Published3.Links.LeviCivitaData.ricIterDeriv_eq`
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.LeviCivitaData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}

/-- **The iterated covariant derivatives of the Ricci tensor.**  The components of `∇ᵏ Ric` are
those of the official iterated covariant derivative of the Ricci tensor. -/
theorem ricIterDeriv_eq (h : IsRealised C g U φ) : ∀ (k : ℕ) (y : U) (I : Fin (2 + k) → Fin n),
    φ y (C.ricIterDeriv k I) = Published3.Riemannian.iteratedCovariantDerivative g
      (Published3.Riemannian.ricciComponents g) k I y
  | 0, y, I => eval_ric h y (I 0) (I 1)
  | k + 1, y, I => by
    simp only [LeviCivita.ricIterDeriv, reindex, LeviCivita.nabla, TensorCalc.cov, map_sub, map_sum,
      map_mul, eval_Γ h, ricIterDeriv_eq h k, finSuccEquiv_symm_none, finSuccEquiv_symm_some,
      h.deriv _ _ fun z => ricIterDeriv_eq h k z _]
    rfl

end Published3.Links.LeviCivitaData
