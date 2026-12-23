/-
The sum over the ways of directing the closed curves of two involutions.
-/
import Canon.Lemmas.Perm.SwapCycles
import Canon.Lemmas.StateCircles.TwoCycles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Directed closed curves

Let `α` and `τ` be involutions without fixed points.  A direction of the closed curves of the
pair is a Boolean function that both involutions reverse: it marks the cycles of `τ * α` that are
chosen.  The sum over all directions of the product of a weight over the marked darts factors
over the closed curves.

* `StateCircles.sum_directed_pow`: if every cycle carries the exponent `4` or `-4`, and the two
  cycles of a curve opposite exponents, the sum is `(η ^ 4 + η ^ (-4))` to the number of curves.
-/

open Finset Equiv

namespace StateCircles

variable {H : Type*} [Fintype H] [DecidableEq H] {α τ : Perm H}

omit [Fintype H] [DecidableEq H] in
/-- A function reversed by both involutions is constant on the cycles of their product. -/
theorem eq_of_sameCycle_of_reversed {m : H → Bool} (hα : ∀ x, m (α x) = !m x)
    (hτ : ∀ x, m (τ x) = !m x) {x y : H} (h : (τ * α).SameCycle x y) : m x = m y := by
  refine Perm.SameCycle.rel_of_forall_rel_apply (r := fun x y => m x = m y)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun d => ?_) h
  rw [Perm.mul_apply, hτ, hα, Bool.not_not]

/-- **Directed curves.**  The sum over the functions reversed by `α` and `τ` of
`η` to the sum of `w` over the marked darts is `(η ^ 4 + η ^ (-4))` to the number of closed
curves, when the sum of `w` over every cycle of `τ * α` is `4` or `-4` and changes its sign under
`α`. -/
theorem sum_directed_pow {R : Type*} [CommRing R] (η : Rˣ) (w : H → ℤ)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτf : ∀ x, τ x ≠ x)
    (hw : ∀ x, (∑ e with (τ * α).SameCycle x e, w e) = 4 ∨
      (∑ e with (τ * α).SameCycle x e, w e) = -4)
    (hneg : ∀ x, (∑ e with (τ * α).SameCycle (α x) e, w e) =
      -∑ e with (τ * α).SameCycle x e, w e) :
    ∑ m : H → Bool, (if (∀ x, m (α x) = !m x) ∧ ∀ x, m (τ x) = !m x then
        (((η ^ ∑ x with m x = true, w x : Rˣ)) : R) else 0) =
      (((η ^ (4 : ℤ) : Rˣ) : R) + ((η ^ (-4 : ℤ) : Rˣ) : R)) ^ numCircles α τ := by
  classical
  let P : Perm H := τ * α
  let W : H → ℤ := fun x => ∑ e with P.SameCycle x e, w e
  let r : Quotient (circleSetoid α τ) → H := Quotient.out
  let cls : H → Quotient (circleSetoid α τ) := Quotient.mk _
  let g : (Quotient (circleSetoid α τ) → Bool) → H → Bool := fun f x =>
    if P.SameCycle (r (cls x)) x then f (cls x) else !f (cls x)
  have hor : ∀ x, P.SameCycle (r (cls x)) x ∨ P.SameCycle (α (r (cls x))) x := fun x =>
    (circleSetoid_iff_sameCycle hα hτ _ _).1 (Quotient.exact (Quotient.out_eq (cls x)))
  have hno : ∀ q x, P.SameCycle (r q) x → ¬ P.SameCycle (α (r q)) x := fun q x h h' =>
    not_sameCycle_alpha hα hαf hτ hτf (r q) (h.trans h'.symm)
  have hclsα : ∀ x, cls (α x) = cls x := fun x =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left α τ x))
  have hclsP : ∀ x, cls (P x) = cls x := fun x => by
    refine Quotient.sound (Setoid.symm' _ ?_)
    have h := circleSetoid_zpow α τ x 1
    rwa [zpow_one] at h
  have hg : ∀ f, (∀ x, g f (α x) = !g f x) ∧ ∀ x, g f (τ x) = !g f x := by
    intro f
    have h1 : ∀ x, g f (α x) = !g f x := by
      intro x
      simp only [g, hclsα]
      rcases hor x with h | h
      · have h' : ¬ P.SameCycle (r (cls x)) (α x) := fun h2 =>
          not_sameCycle_alpha hα hαf hτ hτf x (h.symm.trans h2)
        rw [if_neg h', if_pos h]
      · have h' : P.SameCycle (r (cls x)) (α x) := by
          have := (sameCycle_alpha_iff hα hτ (α (r (cls x))) x).2 h
          rwa [hα] at this
        rw [if_pos h', if_neg fun h2 => hno _ _ h2 h, Bool.not_not]
    refine ⟨h1, fun x => ?_⟩
    have h2 : g f (P (α x)) = g f (α x) := by
      simp only [g, hclsP, Perm.sameCycle_apply_right]
    rw [← h1 x, ← h2]
    simp [P, hα]
  let e : (Quotient (circleSetoid α τ) → Bool) ≃
      {m : H → Bool // (∀ x, m (α x) = !m x) ∧ ∀ x, m (τ x) = !m x} :=
    { toFun := fun f => ⟨g f, hg f⟩
      invFun := fun m q => m.1 (r q)
      left_inv := fun f => funext fun q => by
        have hq : cls (r q) = q := Quotient.out_eq q
        simp only [g]
        rw [hq, if_pos (Perm.SameCycle.refl _ _)]
      right_inv := fun m => Subtype.ext (funext fun x => by
        simp only [g]
        rcases hor x with h | h
        · rw [if_pos h, eq_of_sameCycle_of_reversed m.2.1 m.2.2 h]
        · rw [if_neg fun h2 => hno _ _ h2 h, ← eq_of_sameCycle_of_reversed m.2.1 m.2.2 h, m.2.1]) }
  have hexp : ∀ f, (∑ x with g f x = true, w x) = ∑ q, cond (f q) (W (r q)) (-W (r q)) := by
    intro f
    rw [← sum_fiberwise _ cls w]
    refine sum_congr rfl fun q _ => ?_
    rw [filter_filter]
    cases hq : f q
    · rw [cond_false, ← hneg]
      refine sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [mem_filter, mem_univ, true_and, g]
      constructor
      · rintro ⟨hx, rfl⟩
        rcases hor x with h | h
        · simp [h, hq] at hx
        · exact h
      · intro h
        have hc : cls x = q := by
          rw [← Quotient.out_eq q]
          exact Quotient.sound (Setoid.symm' _
            ((circleSetoid_iff_sameCycle hα hτ _ _).2 (Or.inr h)))
        rw [hc, if_neg fun h2 => hno _ _ h2 h, hq]
        exact ⟨rfl, rfl⟩
    · rw [cond_true]
      refine sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [mem_filter, mem_univ, true_and, g]
      constructor
      · rintro ⟨hx, rfl⟩
        by_contra h
        simp [P, h, hq] at hx
      · intro h
        have hc : cls x = q := by
          rw [← Quotient.out_eq q]
          exact Quotient.sound (Setoid.symm' _
            ((circleSetoid_iff_sameCycle hα hτ _ _).2 (Or.inl h)))
        rw [hc, if_pos h, hq]
        exact ⟨rfl, rfl⟩
  have hpow : ∀ (k : Quotient (circleSetoid α τ) → ℤ),
      (η ^ ∑ q, k q : Rˣ) = ∏ q, η ^ k q := fun k => by
    induction (univ : Finset (Quotient (circleSetoid α τ))) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
  rw [← sum_filter, sum_subtype (p := fun m : H → Bool =>
      (∀ x, m (α x) = !m x) ∧ ∀ x, m (τ x) = !m x) _ (fun _ => by simp),
    ← e.sum_comp fun m => ((η ^ ∑ x with m.1 x = true, w x : Rˣ) : R)]
  simp only [e, Equiv.coe_fn_mk, hexp, hpow, Units.coe_prod]
  rw [← Fintype.prod_sum fun q b => ((η ^ cond b (W (r q)) (-W (r q)) : Rˣ) : R),
    numCircles, Nat.card_eq_fintype_card, ← card_univ, ← prod_const]
  refine prod_congr rfl fun q _ => ?_
  simp only [Fintype.sum_bool, cond_true, cond_false]
  have hW : W (r q) = 4 ∨ W (r q) = -4 := hw (r q)
  rcases hW with h | h <;> rw [h]
  rw [neg_neg, add_comm]

end StateCircles
