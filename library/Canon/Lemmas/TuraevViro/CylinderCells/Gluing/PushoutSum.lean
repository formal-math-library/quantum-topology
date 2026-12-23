/-
Products and sums over a set that is glued from two along a common subset.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Products and sums over a set glued from two

## Main definitions

* `Function.IsGluedAlong`: a set is the union of two sets, glued along a common subset.

## Main results

* `Function.IsGluedAlong.prod_eq`: a product over the union.
* `Function.IsGluedAlong.sum_functions`: a sum over the functions on the union.
-/

namespace Function

/-- The set `X` is the union of the images of `A` and `B` under the injections `i` and `j`, and the
images of `a` and `b` agree exactly when both come from one element of `T`. -/
structure IsGluedAlong {A B X T : Type*} (i : A → X) (j : B → X) (α : T → A) (β : T → B) :
    Prop where
  left_injective : Injective i
  right_injective : Injective j
  source_injective : Injective α
  target_injective : Injective β
  exists_or : ∀ x, (∃ a, i a = x) ∨ ∃ b, j b = x
  eq_iff : ∀ a b, i a = j b ↔ ∃ t, α t = a ∧ β t = b

/-- A product over a set, from a part and the rest. -/
theorem Injective.prod_mul_prod_notMem_range {T A M : Type*} [Fintype T] [Fintype A]
    [CommMonoid M] {α : T → A} (hα : Injective α) [DecidablePred (· ∈ Set.range α)] (f : A → M) :
    (∏ t, f (α t)) * ∏ a : {a // a ∉ Set.range α}, f a = ∏ a, f a := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range α) f]
  exact congrArg₂ _ (Fintype.prod_equiv (Equiv.ofInjective α hα) _ _ fun t => rfl) rfl

namespace IsGluedAlong

variable {A B X T : Type*} {i : A → X} {j : B → X} {α : T → A} {β : T → B}
  (h : IsGluedAlong i j α β)
include h

theorem apply_eq (t : T) : i (α t) = j (β t) :=
  (h.eq_iff _ _).2 ⟨t, rfl, rfl⟩

theorem notMem_range {b : B} (hb : b ∉ Set.range β) (a : A) : i a ≠ j b := fun hab =>
  let ⟨t, _, ht⟩ := (h.eq_iff a b).1 hab
  hb ⟨t, ht⟩

/-- The first part and the rest of the second. -/
theorem bijective : Bijective (Sum.elim i fun b : {b // b ∉ Set.range β} => j b) := by
  constructor
  · rintro (a | b) (a' | b') hab
    · exact congrArg _ (h.left_injective hab)
    · exact absurd hab (h.notMem_range b'.2 a)
    · exact absurd hab.symm (h.notMem_range b.2 a')
    · exact congrArg _ (Subtype.ext (h.right_injective hab))
  · intro x
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := h.exists_or x
    · exact ⟨.inl a, rfl⟩
    · by_cases hb : b ∈ Set.range β
      · obtain ⟨t, rfl⟩ := hb
        exact ⟨.inl (α t), h.apply_eq t⟩
      · exact ⟨.inr ⟨b, hb⟩, rfl⟩

/-- **A product over a glued set.**  The factors over the common part are products of two. -/
theorem prod_eq {M : Type*} [CommMonoid M] [Fintype A] [Fintype B] [Fintype X] [Fintype T]
    {g : X → M} {f : A → M} {f' : B → M} (hf : ∀ a ∉ Set.range α, g (i a) = f a)
    (hf' : ∀ b ∉ Set.range β, g (j b) = f' b) (ht : ∀ t, g (i (α t)) = f (α t) * f' (β t)) :
    ∏ x, g x = (∏ a, f a) * ∏ b, f' b := by
  classical
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ h.bijective) (fun x => g _) g fun x => rfl,
    Fintype.prod_sum_type, ← h.source_injective.prod_mul_prod_notMem_range f,
    ← h.target_injective.prod_mul_prod_notMem_range f',
    ← h.source_injective.prod_mul_prod_notMem_range fun a =>
      g (Equiv.ofBijective _ h.bijective (.inl a))]
  have h₁ : ∏ t, g (Equiv.ofBijective _ h.bijective (.inl (α t))) =
      (∏ t, f (α t)) * ∏ t, f' (β t) :=
    (Finset.prod_congr rfl fun t _ => ht t).trans Finset.prod_mul_distrib
  have h₂ : ∏ a : {a // a ∉ Set.range α}, g (Equiv.ofBijective _ h.bijective (.inl a.1)) =
      ∏ a : {a // a ∉ Set.range α}, f a := Finset.prod_congr rfl fun a _ => hf a a.2
  have h₃ : ∏ b : {b // b ∉ Set.range β}, g (Equiv.ofBijective _ h.bijective (.inr b)) =
      ∏ b : {b // b ∉ Set.range β}, f' b := Finset.prod_congr rfl fun b _ => hf' b b.2
  rw [h₁, h₂, h₃, mul_assoc, mul_mul_mul_comm]

/-- **A sum over a glued set.**  The terms over the common part are sums of two. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] [Fintype A] [Fintype B] [Fintype X] [Fintype T]
    {g : X → M} {f : A → M} {f' : B → M} (hf : ∀ a ∉ Set.range α, g (i a) = f a)
    (hf' : ∀ b ∉ Set.range β, g (j b) = f' b) (ht : ∀ t, g (i (α t)) = f (α t) + f' (β t)) :
    ∑ x, g x = (∑ a, f a) + ∑ b, f' b :=
  h.prod_eq (M := Multiplicative M) hf hf' ht

/-- **A sum over the functions on a glued set** is a sum over the functions on both parts, if the
terms of functions which differ on the common part vanish. -/
theorem sum_functions {M Q : Type*} [AddCommMonoid M] [Fintype A] [Fintype B] [Fintype X]
    [Fintype Q] [DecidableEq A] [DecidableEq B] [DecidableEq X] (F : (A → Q) → (B → Q) → M)
    (hF : ∀ l l', l ∘ α ≠ l' ∘ β → F l l' = 0) :
    ∑ l, ∑ l', F l l' = ∑ l : X → Q, F (l ∘ i) (l ∘ j) := by
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_bij_ne_zero (fun l _ _ => (l ∘ i, l ∘ j)) (fun _ _ _ => Finset.mem_univ _)
    (fun l _ _ l' _ _ hl => funext fun x => ?_) (fun l _ hl => ?_) fun _ _ _ => rfl).symm
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := h.exists_or x
    · exact congrFun (congrArg Prod.fst hl) a
    · exact congrFun (congrArg Prod.snd hl) b
  · have hc : l.1 ∘ α = l.2 ∘ β := not_not.1 fun hne => hl (hF _ _ hne)
    let e := Equiv.ofBijective _ h.bijective
    have h₁ : (Sum.elim l.1 (fun b : {b // b ∉ Set.range β} => l.2 b) ∘ e.symm) ∘ i = l.1 :=
      funext fun a => congrArg (Sum.elim _ _) (e.symm_apply_apply (.inl a))
    have h₂ : (Sum.elim l.1 (fun b : {b // b ∉ Set.range β} => l.2 b) ∘ e.symm) ∘ j = l.2 := by
      funext b
      by_cases hb : b ∈ Set.range β
      · obtain ⟨t, rfl⟩ := hb
        refine Eq.trans ?_ (congrFun hc t)
        rw [comp_apply, ← h.apply_eq]
        exact congrFun h₁ (α t)
      · exact congrArg (Sum.elim _ _) (e.symm_apply_apply (.inr ⟨b, hb⟩))
    refine ⟨Sum.elim l.1 (fun b : {b // b ∉ Set.range β} => l.2 b) ∘ e.symm, Finset.mem_univ _, ?_,
      Prod.ext h₁ h₂⟩
    rwa [h₁, h₂]

end IsGluedAlong

end Function
