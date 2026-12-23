import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCommutator
import Canon.Lemmas.Links3.Proofs.Riemannian.CovariantCurvature
import Canon.Lemmas.Links3.Proofs.Riemannian.RicciEvolution
import Canon.Lemmas.Riemannian.Tensor.Evolution

/-!
# The curvature tensor of Levi-Civita data and its second derivatives

The proofs about Ricci flow compute the curvature tensor `R_{ijkl}` and the second covariant
derivatives of it and of the Ricci tensor from Levi-Civita data over an algebra of functions.  For
data realised by a metric in coordinates these are the official ones.

## Main results

* `Published3.Links.CurvatureTensor.rmLow_eq`, `rm_eq`: the curvature tensor with all indices down.
* `Published3.Links.CurvatureTensor.ricDeriv2_eq`, `rmDeriv2_eq`: the second covariant derivatives
  of the Ricci tensor and of the curvature tensor.
-/

open Riemannian.Coord TensorCalc
open Published3.Links.LeviCivitaData (IsRealised eval_R eval_ric)

namespace Published3.Links.CurvatureTensor

/-- The four slots of the curvature tensor, numbered in the order of the indices `i, j, k, l`. -/
def slots : Fin 2 ⊕ Bool ≃ Fin 4 :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}
  (h : IsRealised C g U φ)

include h

/-- **The curvature tensor with all indices down.**  The component `R_{ijkl}` is that of the
official covariant curvature tensor. -/
theorem rmLow_eq (y : U) (i j k l : Fin n) :
    φ y (C.rmLow i j k l) = Riemannian.riemannTensor g ![i, j, k, l] y := by
  rw [← Riemannian.rmComp_eq]
  simp only [LeviCivita.rmLow, map_sum, map_mul, eval_R h, h.metric]
  rfl

/-- **The curvature tensor**, as a function of the indices in its four slots. -/
theorem rm_eq (y : U) (I : Fin 2 ⊕ Bool → Fin n) :
    φ y (C.rm I) = Riemannian.riemannTensor g
      ![I (.inl 0), I (.inl 1), I (.inr false), I (.inr true)] y :=
  rmLow_eq h y _ _ _ _

/-- If a tensor of the proofs, with slots numbered by `e`, has the components `S` on `U`, then its
second covariant derivative has those of the official one of `S`. -/
theorem nabla_nabla_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (e : κ ≃ Fin m)
    {T : (κ → Fin n) → A} {S : Riemannian.CovariantTensor n m}
    (hS : ∀ (y : U) I, φ y (T fun s => I (e s)) = S I y) (y : U) (i j : Fin n) (I : Fin m → Fin n) :
    φ y (C.nabla (C.nabla T) (cons i (cons j fun s => I (e s)))) =
      Riemannian.iteratedCovariantDerivative g S 2 (Fin.cons i (Fin.cons j I)) y := by
  have hT : ∀ z J, φ z (reindex e T J) = S J z := hS
  rw [← CovariantCommutator.nabla_nabla_eq h hT]
  simp only [LeviCivita.nabla, cov_reindex]
  refine congrArg (fun J => φ y (C.nabla (C.nabla T) J)) (funext fun s => ?_)
  rcases s with _ | _ | s <;> rfl

/-- **The second covariant derivative of the Ricci tensor.**  The component `∇_i ∇_j R_{kl}` is that
of the official second covariant derivative. -/
theorem ricDeriv2_eq (y : U) (i j k l : Fin n) :
    φ y (C.ricDeriv2 i j k l) = Riemannian.iteratedCovariantDerivative g
      (Riemannian.ricciComponents g) 2 ![i, j, k, l] y := by
  have e : (fun c => cond c l k) = fun s => ![k, l] (finTwoEquiv.symm s) :=
    funext fun s => by cases s <;> rfl
  rw [LeviCivita.ricDeriv2, e]
  exact nabla_nabla_eq h finTwoEquiv.symm (fun z I => eval_ric h z _ _) y i j ![k, l]

/-- **The second covariant derivative of the curvature tensor.**  The component `∇_a ∇_b R_{ijkl}`
is that of the official second covariant derivative. -/
theorem rmDeriv2_eq (y : U) (a b i j k l : Fin n) :
    φ y (C.rmDeriv2 a b i j k l) = Riemannian.iteratedCovariantDerivative g
      (Riemannian.riemannTensor g) 2 ![a, b, i, j, k, l] y := by
  have e : quad i j k l = fun s => ![i, j, k, l] (slots s) := funext fun s => by
    rcases s with s | s <;> [fin_cases s; cases s] <;> rfl
  rw [LeviCivita.rmDeriv2, e]
  refine nabla_nabla_eq h slots (fun z I => (rm_eq h z _).trans ?_) y a b ![i, j, k, l]
  refine congrArg (fun J => Riemannian.riemannTensor g J z) (funext fun s => ?_)
  fin_cases s <;> rfl

end Published3.Links.CurvatureTensor
