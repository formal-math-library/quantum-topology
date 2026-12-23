import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Published3.Riemannian.CovariantCommutator

/-!
# Covariant derivatives of tensors in Levi-Civita data

The proofs compute covariant derivatives of the components of tensors over an algebra of functions.
For data realised by a metric in coordinates these are the official covariant derivatives.

## Main results

* `Published3.Links.CovariantCommutator.nabla_eq`, `nabla_nabla_eq`: the first and the second
  covariant derivative of a tensor.
* `Published3.Links.CovariantCommutator.commutator_eq`: the commutator of the second covariant
  derivative is `Published3.Riemannian.covariantCommutator`.
-/

open Riemannian.Coord TensorCalc
open Published3.Links.LeviCivitaData (IsRealised eval_Γ)

namespace Published3.Links.CovariantCommutator

variable {n m : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
  {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}
  (h : IsRealised C g U φ) {T : (Fin m → Fin n) → A} {S : Riemannian.CovariantTensor n m}
  (hS : ∀ (y : U) I, φ y (T I) = S I y)

include h hS

/-- **Covariant derivative.** If a tensor of the proofs has the components `S` on `U`, then its
covariant derivative has those of the official covariant derivative of `S`. -/
theorem nabla_eq (y : U) (i : Fin n) (I : Fin m → Fin n) :
    φ y (C.nabla T (cons i I)) = Riemannian.covariantDerivative g S (Fin.cons i I) y := by
  simp only [cov_cons, Riemannian.covariantDerivative, map_sub, map_sum, map_mul, eval_Γ h, hS,
    h.deriv _ _ (fun z => hS z I), Fin.cons_zero, Fin.tail_cons]
  rfl

/-- **Second covariant derivative.** If a tensor of the proofs has the components `S` on `U`, then
its second covariant derivative has those of the official one of `S`. -/
theorem nabla_nabla_eq (y : U) (i j : Fin n) (I : Fin m → Fin n) :
    φ y (C.nabla (C.nabla T) (cons i (cons j I))) =
      Riemannian.iteratedCovariantDerivative g S 2 (Fin.cons i (Fin.cons j I)) y := by
  let T' : (Fin (m + 1) → Fin n) → A := fun J => C.nabla T (cons (J 0) (Fin.tail J))
  have hT : C.nabla T = reindex (finSuccEquiv m) T' := funext fun J => by
    rw [← cons_eta J]
    rfl
  have hT' : ∀ (z : U) J, φ z (T' J) = Riemannian.covariantDerivative g S J z := fun z J => by
    rw [nabla_eq h hS, Fin.cons_self_tail]
  have e : (fun s => cons i (cons j I) ((finSuccEquiv m).optionCongr s)) =
      cons i (Fin.cons j I) := funext fun s => by
    rcases s with _ | s
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) s
  rw [hT, LeviCivita.nabla, cov_reindex]
  exact (congrArg (fun J => φ y (C.nabla T' J)) e).trans (nabla_eq h hT' y i (Fin.cons j I))

/-- **Commutator of covariant derivatives.** If a tensor of the proofs has the components `S` on
`U`, then the commutator of its second covariant derivative has those of the official one. -/
theorem commutator_eq (y : U) (i j : Fin n) (I : Fin m → Fin n) :
    φ y (C.commutator T (cons i (cons j I))) =
      Riemannian.covariantCommutator g S (Fin.cons i (Fin.cons j I)) y := by
  have e : Fin.cons i (Fin.cons j I) ∘ Equiv.swap 0 1 =
      (Fin.cons j (Fin.cons i I) : Fin (m + 2) → Fin n) := funext fun s => by
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun t => ?_) s) s
    · rw [Function.comp_apply, Equiv.swap_apply_left]
      rfl
    · rw [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
      rfl
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        fun h => Fin.succ_ne_zero t (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))]
      rfl
  rw [LeviCivita.commutator, Pi.sub_apply, LeviCivita.reindex_swapEquiv, map_sub,
    nabla_nabla_eq h hS, nabla_nabla_eq h hS, Riemannian.covariantCommutator, e]

end Published3.Links.CovariantCommutator
