import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Lemmas.Riemannian.Surgery.Harnack.Construction
import Canon.Published3.Riemannian.CovariantTensor

/-!
# The covariant derivative of the Ricci tensor

The proof of the trace Harnack inequality computes the components `∇_a Ric_{jk}` from Levi-Civita
data over an algebra of functions. For the data of a metric they are those of the official covariant
derivative of the Ricci tensor.

## Main results

* `Published3.Links.LeviCivitaData.ricDeriv_eq`
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.LeviCivitaData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}

/-- **The covariant derivative of the Ricci tensor.**  The component `∇_a Ric_{jk}` is that of the
official covariant derivative of the Ricci tensor. -/
theorem ricDeriv_eq (h : IsRealised C g U φ) (y : U) (a j k : Fin n) :
    φ y (C.ricDeriv a j k) = Published3.Riemannian.covariantDerivative g
      (Published3.Riemannian.ricciComponents g) ![a, j, k] y := by
  have hr : ∀ (z : U) i l, φ z (C.ric i l) =
      Published3.Riemannian.ricciComponents g ![i, l] z := fun z i l => eval_ric h z i l
  have h0 : ∀ l, Function.update ![j, k] 0 l = ![l, k] := fun l => by ext i; fin_cases i <;> rfl
  have h1 : ∀ l, Function.update ![j, k] 1 l = ![j, l] := fun l => by ext i; fin_cases i <;> rfl
  have ht : Fin.tail ![a, j, k] = ![j, k] := rfl
  simp only [LeviCivita.ricDeriv, Published3.Riemannian.covariantDerivative, map_sub, map_sum,
    map_add, map_mul, eval_Γ h, hr, h.deriv _ _ fun z => hr z j k, ht, Fin.sum_univ_two, h0, h1,
    Finset.sum_add_distrib]
  rfl

end Published3.Links.LeviCivitaData
