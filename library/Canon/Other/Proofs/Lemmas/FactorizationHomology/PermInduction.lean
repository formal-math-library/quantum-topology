import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Mathlib.GroupTheory.Perm.Fin

/-!
# Induction on renumberings

Every permutation of finitely many numbers is built from the exchange of the first two and the
permutations which fix the first number.

## Main results

* `Canon.perm_induction_fixFirst`: the induction principle.
-/

namespace Canon

/-- An induction on permutations by renumberings fixing the first number and the exchange of the
first two. -/
theorem perm_induction_fixFirst {P : ∀ r, Equiv.Perm (Fin r) → Prop} (one : ∀ r, P r 1)
    (mul : ∀ r (a b : Equiv.Perm (Fin r)), P r a → P r b → P r (a * b))
    (fix : ∀ r a, P r a → P (r + 1) (fixFirst a)) (swap : ∀ r, P (r + 2) (swapFirst r)) :
    ∀ r π, P r π := by
  intro r
  induction r with
  | zero => exact fun π => by rw [Subsingleton.elim π 1]; exact one 0
  | succ r ih =>
    intro π
    obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective π
    have h : Equiv.Perm.decomposeFin.symm (p, e) = Equiv.swap 0 p * fixFirst e :=
      Equiv.ext (Fin.cases (by simp) fun i => by simp)
    rw [h]
    refine mul _ _ _ ?_ (fix _ _ (ih e))
    induction p using Fin.cases with
    | zero => rw [Equiv.swap_self]; exact one _
    | succ j =>
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
      have h' : Equiv.swap 0 j.succ = fixFirst (Equiv.swap 0 j) * swapFirst r *
          (fixFirst (Equiv.swap 0 j))⁻¹ := by
        have e₁ : swapFirst r = Equiv.swap 0 (Fin.succ 0) :=
          Equiv.ext (Fin.cases (by simp [swapFirst]) (Fin.cases (by simp [swapFirst]; rfl)
            fun i => by
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
                fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)]
              rfl))
        rw [e₁, ← Equiv.swap_apply_apply, fixFirst_zero, fixFirst_succ, Equiv.swap_apply_left]
      rw [h']
      refine mul _ _ _ (mul _ _ _ (fix _ _ (ih _)) (swap r)) ?_
      rw [show (fixFirst (Equiv.swap 0 j))⁻¹ = fixFirst (Equiv.swap 0 j) from
        inv_eq_of_mul_eq_one_right (Equiv.ext (Fin.cases (by simp) fun i => by simp))]
      exact fix _ _ (ih _)

end Canon
