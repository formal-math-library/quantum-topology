/-
Local Artinian rings: products with many non-units vanish.
-/
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Non-units of a local Artinian ring

In a local Artinian ring, not necessarily commutative, the non-units lie in the Jacobson
radical, which is nilpotent. Hence there is a number `ν` such that every product of elements
of the ring in which at least `ν` factors are non-units vanishes.

## Main results

* `IsLocalRing.mem_jacobson_of_mem_nonunits`: a non-unit of a local Artinian ring lies in the
  Jacobson radical.
* `IsLocalRing.exists_list_prod_eq_zero`: long products with many non-units vanish.
* `AddSubgroup.list_prod_eq_zero_of_closure`: if the products of `ν` elements of a set vanish,
  so do the products of `ν` elements of the additive subgroup that it generates.
-/

namespace IsLocalRing

variable {E : Type*} [Ring E] [IsLocalRing E] [IsArtinianRing E]

/-- A non-unit of a local Artinian ring lies in the Jacobson radical. -/
theorem mem_jacobson_of_mem_nonunits {x : E} (hx : x ∈ nonunits E) :
    x ∈ Ideal.jacobson (⊥ : Ideal E) := by
  rw [Ideal.mem_jacobson_iff]
  intro y
  have hyx : ¬ IsUnit (y * x) := fun h => hx (isUnit_of_mul_isUnit_right h)
  have hu : IsUnit (y * x + 1) := by
    rcases isUnit_or_isUnit_of_add_one (a := -(y * x)) (b := y * x + 1) (by abel) with h | h
    · exact absurd ((IsUnit.neg_iff _).1 h) hyx
    · exact h
  obtain ⟨u, hu⟩ := hu
  refine ⟨↑u⁻¹, ?_⟩
  have h1 : (↑u⁻¹ : E) * (y * x + 1) = 1 := by rw [← hu]; exact u.inv_mul
  rw [mul_add, mul_one, ← mul_assoc] at h1
  rw [h1, sub_self]
  exact zero_mem _

open Classical in
/-- In a local Artinian ring there is a number `ν` such that every product in which at least
`ν` factors are non-units vanishes. -/
theorem exists_list_prod_eq_zero (E : Type*) [Ring E] [IsLocalRing E] [IsArtinianRing E] :
    ∃ ν : ℕ, ∀ l : List E, ν ≤ l.countP (fun x => decide (¬ IsUnit x)) → l.prod = 0 := by
  obtain ⟨ν, hν⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := E)
  refine ⟨ν, fun l hl => ?_⟩
  have key : ∀ (l : List E) (c : ℕ), c ≤ l.countP (fun x => decide (¬ IsUnit x)) →
      l.prod ∈ Ideal.jacobson (⊥ : Ideal E) ^ c := by
    intro l
    induction l with
    | nil =>
      intro c hc
      have hc0 : c = 0 := by simpa using hc
      subst hc0
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | cons a t ih =>
      intro c hc
      rw [List.prod_cons]
      by_cases ha : IsUnit a
      · rw [List.countP_cons_of_neg (by simpa using ha)] at hc
        exact Ideal.mul_mem_left _ _ (ih c hc)
      · rw [List.countP_cons_of_pos (by simpa using ha)] at hc
        rcases Nat.eq_zero_or_pos c with h0 | hpos
        · subst h0
          rw [Submodule.pow_zero, Ideal.one_eq_top]
          exact Submodule.mem_top
        · obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [Nat.succ_eq_add_one, Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul (mem_jacobson_of_mem_nonunits ha) (ih c' (by omega))
  have h := key l ν hl
  rw [hν] at h
  simpa using h

end IsLocalRing

/-- If the products of `ν` elements of a set of elements of a ring vanish, so do the products
of `ν` elements of the additive subgroup that it generates. -/
theorem AddSubgroup.list_prod_eq_zero_of_closure {R : Type*} [Ring R] {S : Set R} {ν : ℕ}
    (h : ∀ l : List R, l.length = ν → (∀ x ∈ l, x ∈ S) → l.prod = 0) (l : List R)
    (hl : l.length = ν) (hmem : ∀ x ∈ l, x ∈ AddSubgroup.closure S) : l.prod = 0 := by
  have key : ∀ (l₂ l₁ : List R), (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ AddSubgroup.closure S) →
      l₁.length + l₂.length = ν → (l₁ ++ l₂).prod = 0 := by
    intro l₂
    induction l₂ with
    | nil =>
      intro l₁ h₁ _ hlen
      simpa using h l₁ (by simpa using hlen) h₁
    | cons a t ih =>
      intro l₁ h₁ h₂ hlen
      have ht : ∀ x ∈ t, x ∈ AddSubgroup.closure S := fun x hx =>
        h₂ x (List.mem_cons_of_mem _ hx)
      have hlen' : l₁.length + t.length + 1 = ν := by
        rw [List.length_cons] at hlen
        omega
      have hall : ∀ b ∈ AddSubgroup.closure S, l₁.prod * (b * t.prod) = 0 := by
        intro b hb
        induction hb using AddSubgroup.closure_induction with
        | mem b hb =>
          have h1 := ih (l₁ ++ [b]) (fun x hx => by
            rcases List.mem_append.1 hx with h' | h'
            · exact h₁ x h'
            · rw [List.mem_singleton.1 h']; exact hb) ht (by
            rw [List.length_append, List.length_singleton]; omega)
          rw [List.prod_append, List.prod_append, List.prod_singleton, mul_assoc] at h1
          exact h1
        | zero => rw [zero_mul, mul_zero]
        | add b c _ _ hb hc => rw [add_mul, mul_add, hb, hc, add_zero]
        | neg b _ hb => rw [neg_mul, mul_neg, hb, neg_zero]
      rw [List.prod_append, List.prod_cons]
      exact hall a (h₂ a List.mem_cons_self)
  have h1 := key l [] (by simp) hmem (by simpa using hl)
  simpa using h1
