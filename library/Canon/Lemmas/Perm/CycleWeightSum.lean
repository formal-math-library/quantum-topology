/-
The recursion of the sums of the cycle weights over the symmetric groups.
-/
import Canon.Lemmas.Perm.CycleWeight
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums of cycle weights

The sum of the cycle weights over the permutations of `n + 1` points is, on deleting the cycle of
one point, the sum over `j` of `n (n - 1) ⋯ (n - j + 1)` times `p (j + 1)` times the sum over
the permutations of `n - j` points: Newton's identity, before dividing by the factorials.

* `Equiv.Perm.sum_cycleWeight_succ`: this recursion.
-/

namespace Equiv.Perm

open _root_.Function InvariantTheory _root_.Finset

variable {A : Type*} [CommSemiring A]

/-- The recursion with the weight `a` at the deleted point. -/
theorem sum_permTrace_update_zero (p : ℕ → A) (n a : ℕ) :
    (∑ σ : Perm (Fin (n + 1)),
      permTrace (fun x : Multiplicative ℕ => p x.toAdd) (fun a b => by rw [mul_comm]) σ
        (update (fun _ => Multiplicative.ofAdd 1) 0 (Multiplicative.ofAdd a))) =
      ∑ j ∈ range (n + 1), (n.descFactorial j : A) * p (a + j) *
        ∑ π : Perm (Fin (n - j)), cycleWeight p π := by
  induction n generalizing a with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_eq_single (1 : Perm (Fin (0 + 1)))
        (fun σ _ hσ => absurd (Equiv.ext fun i => Fin.ext (by
          have := (σ i).isLt; have := i.isLt; simp only [one_apply]; omega)) hσ) (by simp),
      Finset.sum_eq_single (1 : Perm (Fin (0 - 0)))
        (fun σ _ hσ => absurd (Equiv.ext fun i => absurd i.isLt (by simp)) hσ) (by simp),
      Nat.descFactorial_zero, Nat.cast_one, one_mul]
    have : IsEmpty (Fin (0 - 0)) := ⟨fun i => absurd i.isLt (by simp)⟩
    have h1 : (1 : Perm (Fin (0 + 1))) = (finSuccEquiv 0).symm.permCongr 1 := Equiv.ext fun i =>
      Fin.ext (by
        have := i.isLt; have := ((finSuccEquiv 0).symm.permCongr 1 i).isLt
        simp only [one_apply]; omega)
    rw [cycleWeight_of_isEmpty, mul_one]
    refine (congrArg (fun σ => permTrace _ _ σ _) h1).trans ?_
    rw [permTrace_relabel, permTrace_option_fixed _ _ _ _ rfl, permTrace_of_isEmpty, mul_one]
    simp
  | succ n ih =>
    set T := fun x : Multiplicative ℕ => p x.toAdd
    have hT : ∀ a b, T (a * b) = T (b * a) := fun a b => by rw [mul_comm]
    set ones : Fin (n + 1) → Multiplicative ℕ := fun _ => Multiplicative.ofAdd 1
    set s : Option (Fin (n + 1)) → Multiplicative ℕ := fun o =>
      o.elim (Multiplicative.ofAdd a) fun _ => Multiplicative.ofAdd 1 with hs
    have hlab : update (fun _ => Multiplicative.ofAdd 1) 0 (Multiplicative.ofAdd a) ∘
        (finSuccEquiv (n + 1)).symm = s := by
      funext o
      cases o <;> simp [hs]
    rw [← (finSuccEquiv (n + 1)).symm.permCongr.sum_comp,
      sum_congr rfl fun τ _ => (permTrace_relabel T hT _ τ _).trans (by rw [hlab]),
      ← decomposeOption.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
    have hnone : ∀ π : Perm (Fin (n + 1)),
        permTrace T hT (decomposeOption.symm (none, π)) s = p a * cycleWeight p π := by
      intro π
      have h : decomposeOption (decomposeOption.symm (none, π)) = (none, π) :=
        Equiv.apply_symm_apply _ _
      rw [permTrace_option_fixed T hT _ _ (congrArg Prod.fst h)]
      exact congrArg (p a * ·) (congrArg (cycleWeight p) (congrArg Prod.snd h))
    have hsome : ∀ (x : Fin (n + 1)) (π : Perm (Fin (n + 1))),
        permTrace T hT (decomposeOption.symm (some x, π)) s =
          permTrace T hT π (update ones (π.symm x) (Multiplicative.ofAdd (a + 1))) := by
      intro x π
      have h : decomposeOption (decomposeOption.symm (some x, π)) = (some x, π) :=
        Equiv.apply_symm_apply _ _
      set τ := decomposeOption.symm (some x, π)
      have h1 : τ none = some x := congrArg Prod.fst h
      have h2 : Equiv.removeNone τ = π := congrArg Prod.snd h
      obtain ⟨c, hc⟩ : ∃ c, τ (some c) = none := by
        obtain ⟨o, ho⟩ := τ.surjective none
        cases o with
        | none => exact absurd (h1.symm.trans ho) (Option.some_ne_none _)
        | some c => exact ⟨c, ho⟩
      have hπc : π c = x := by
        rw [← h2]
        exact Option.some_injective _ ((Equiv.removeNone_none τ hc).trans h1)
      rw [permTrace_option_merge T hT _ _ hc, h2, ← hπc, Equiv.symm_apply_apply]
      congr 1
      rw [show s (some c) * s none = Multiplicative.ofAdd (a + 1) by
        rw [mul_comm]; exact (ofAdd_add a 1).symm]
      rfl
    have hswap : ∀ c : Fin (n + 1),
        ∑ π, permTrace T hT π (update ones c (Multiplicative.ofAdd (a + 1))) =
          ∑ π, permTrace T hT π (update ones 0 (Multiplicative.ofAdd (a + 1))) := by
      intro c
      rw [← (Equiv.swap 0 c).permCongr.sum_comp]
      refine sum_congr rfl fun π _ => (permTrace_relabel T hT _ π _).trans ?_
      congr 1
      funext y
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · rw [comp_apply, update_of_ne hy, update_of_ne]
        intro h
        exact hy ((Equiv.swap 0 c).injective (h.trans (Equiv.swap_apply_left 0 c).symm))
    have hsum : ∑ x, ∑ π, permTrace T hT (decomposeOption.symm (some x, π)) s =
        ((n + 1 : ℕ) : A) * ∑ π, permTrace T hT π (update ones 0 (Multiplicative.ofAdd (a + 1))) := by
      calc ∑ x, ∑ π, permTrace T hT (decomposeOption.symm (some x, π)) s
          = ∑ π, ∑ x, permTrace T hT π (update ones (π.symm x) (Multiplicative.ofAdd (a + 1))) := by
            rw [sum_comm]; simp only [hsome]
        _ = ∑ π, ∑ c, permTrace T hT π (update ones c (Multiplicative.ofAdd (a + 1))) :=
            sum_congr rfl fun π _ => π.symm.sum_comp fun c =>
              permTrace T hT π (update ones c (Multiplicative.ofAdd (a + 1)))
        _ = _ := by
            rw [sum_comm, sum_congr rfl fun c _ => hswap c, sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    simp only [hnone]
    rw [hsum, ← mul_sum, sum_range_succ' _ (n + 1), ih, mul_sum (a := ((n + 1 : ℕ) : A)), add_comm]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_add_right, add_assoc a 1 j,
        add_comm 1 j, mul_assoc, mul_assoc, mul_assoc]
    · simp

/-- **The recursion of the sums of cycle weights.** -/
theorem sum_cycleWeight_succ (p : ℕ → A) (n : ℕ) :
    ∑ σ : Perm (Fin (n + 1)), cycleWeight p σ =
      ∑ j ∈ range (n + 1), (n.descFactorial j : A) * p (j + 1) *
        ∑ π : Perm (Fin (n - j)), cycleWeight p π := by
  calc ∑ σ : Perm (Fin (n + 1)), cycleWeight p σ
      = ∑ j ∈ range (n + 1), (n.descFactorial j : A) * p (1 + j) *
          ∑ π : Perm (Fin (n - j)), cycleWeight p π := by
        rw [← sum_permTrace_update_zero p n 1, update_eq_self_iff.2 rfl]
        rfl
    _ = _ := sum_congr rfl fun j _ => by rw [add_comm 1 j]

end Equiv.Perm
