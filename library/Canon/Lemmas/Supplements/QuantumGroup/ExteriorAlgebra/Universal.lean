import Canon.Lemmas.QuantumGroup.ExteriorWebs.Basic
import Mathlib.Data.Finset.Sort

/-!
# The universal property of the quantum exterior algebra

The quantum exterior algebra is the quotient of the tensor algebra by the quantum symmetric square:
its letters satisfy `x_i x_j = -v x_j x_i` for `i < j` and `x_i ^ 2 = 0`, and no other relations.
We show that the free module on the subsets, with the merge as its product, is this quotient.

## Main results

* `Supplements.ExteriorAlgebra.existsUnique_lift`: elements of an algebra with these relations are
  the images of the letters under exactly one multiplicative map.
-/

open Finset TensorProduct QuantumGroup.ExteriorWebs

namespace Supplements.ExteriorAlgebra

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ) {A : Type*} [Ring A]
  [Algebra R A] (f : I → A)

/-- The product of the values of `f` at the letters of a set, in decreasing order. -/
noncomputable def decreasingProd (S : Finset I) : A := ((S.sort (· ≥ ·)).map f).prod

/-- The product over no letters is one. -/
@[simp] theorem decreasingProd_empty : decreasingProd f ∅ = 1 := by simp [decreasingProd]

/-- A letter above all others comes first. -/
theorem decreasingProd_insert {a : I} {S : Finset I} (h : ∀ x ∈ S, x < a) :
    decreasingProd f (insert a S) = f a * decreasingProd f S := by
  rw [decreasingProd, sort_insert _ (fun b hb => (h b hb).le) fun ha => (h a ha).false,
    List.map_cons, List.prod_cons, decreasingProd]

variable {f}

/-- A letter is put in its place past the larger ones. -/
theorem mul_decreasingProd (h : ∀ i j, i < j → f i * f j = -(v : R) • (f j * f i))
    (h₀ : ∀ i, f i * f i = 0) (a : I) (S : Finset I) :
    f a * decreasingProd f S =
      if a ∈ S then 0 else signPow v (cross {a} S) • decreasingProd f (insert a S) := by
  induction S using Finset.induction_on_max with
  | empty => simpa using (decreasingProd_insert f (a := a) (S := ∅) (by simp)).symm
  | insert b S hb ih =>
    have hbS : b ∉ S := fun hS => (hb b hS).false
    obtain hab | rfl | hab := lt_trichotomy a b
    · rw [decreasingProd_insert f hb, ← mul_assoc, h a b hab, smul_mul_assoc, mul_assoc, ih]
      by_cases ha : a ∈ S
      · simp [ha]
      · have hins : ∀ x ∈ insert a S, x < b := by simpa [hab] using hb
        rw [if_neg ha, if_neg (by simp [ha, hab.ne]), mul_smul_comm, smul_smul, Finset.insert_comm,
          decreasingProd_insert f hins, cross_insert_right _ hbS, cross_singleton, if_pos hab]
        push_cast
        rw [signPow_add, signPow_one]
    · rw [if_pos (mem_insert_self _ _), decreasingProd_insert f hb, ← mul_assoc, h₀, zero_mul]
    · have hlt : ∀ x ∈ insert b S, x < a := by
        simpa [hab] using fun x hx => (hb x hx).trans hab
      rw [if_neg fun ha => (hlt a ha).false, decreasingProd_insert f hlt, cross_singleton_left,
        filter_eq_empty_iff.2 fun x hx => (hlt x hx).not_gt]
      simp

/-- Products in decreasing order multiply as wedges do. -/
theorem decreasingProd_mul (h : ∀ i j, i < j → f i * f j = -(v : R) • (f j * f i))
    (h₀ : ∀ i, f i * f i = 0) (S T : Finset I) :
    decreasingProd f S * decreasingProd f T =
      if Disjoint S T then signPow v (cross S T) • decreasingProd f (S ∪ T) else 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun hS => (ha a hS).false
    rw [decreasingProd_insert f ha, mul_assoc, ih]
    by_cases hd : Disjoint S T
    · rw [if_pos hd, mul_smul_comm, mul_decreasingProd v h h₀]
      by_cases haT : a ∈ T
      · rw [if_pos (mem_union_right _ haT), smul_zero, if_neg (by simp [haT])]
      · have hc : cross {a} (S ∪ T) = cross {a} T := by
          rw [cross_union_right _ hd, cross_singleton_left, filter_eq_empty_iff.2 fun x hx =>
            (ha x hx).not_gt, card_empty, zero_add]
        rw [if_neg (by simp [haS, haT]), if_pos (by simp [haT, hd]), smul_smul, hc, insert_union,
          cross_insert_left haS, ← signPow_add]
        congr 2
        push_cast
        ring
    · rw [if_neg hd, mul_zero, if_neg fun h' => hd (disjoint_of_subset_left (subset_insert a S) h')]

/-- The **universal property** of the quantum exterior algebra. -/
theorem existsUnique_lift (h : ∀ i j, i < j → f i * f j = -(v : R) • (f j * f i))
    (h₀ : ∀ i, f i * f i = 0) :
    ∃! φ : (Finset I →₀ R) →ₗ[R] A, φ (bas ∅) = 1 ∧ (∀ i, φ (bas {i}) = f i) ∧
      ∀ x y, φ (mul v (x ⊗ₜ y)) = φ x * φ y := by
  have hφ (S : Finset I) : Finsupp.linearCombination R (decreasingProd f) (bas S) =
      decreasingProd f S := by simp [bas]
  refine ⟨Finsupp.linearCombination R (decreasingProd f), ⟨by simp [hφ], fun i => ?_, ?_⟩, ?_⟩
  · rw [hφ, ← insert_empty_eq, decreasingProd_insert f (by simp), decreasingProd_empty, mul_one]
  · have e : Finsupp.linearCombination R (decreasingProd f) ∘ₗ mul v =
        LinearMap.mul' R A ∘ₗ TensorProduct.map (Finsupp.linearCombination R (decreasingProd f))
          (Finsupp.linearCombination R (decreasingProd f)) := tensor_hom_ext fun S T => by
      simp only [LinearMap.comp_apply, mul_bas, TensorProduct.map_tmul, LinearMap.mul'_apply, hφ,
        decreasingProd_mul v h h₀, mulBas]
      split_ifs <;> simp [hφ]
    exact fun x y => LinearMap.congr_fun e (x ⊗ₜ y)
  · rintro ψ ⟨h1, h2, h3⟩
    refine hom_ext fun S => ?_
    rw [hφ]
    induction S using Finset.induction_on_max with
    | empty => rw [h1, decreasingProd_empty]
    | insert a S ha ih =>
      have e : mul v (bas {a} ⊗ₜ[R] bas S) = bas (insert a S) := by
        rw [mul_bas, mulBas, if_pos (by simpa using fun hS => (ha a hS).false),
          cross_singleton_left, filter_eq_empty_iff.2 fun x hx => (ha x hx).not_gt, card_empty,
          Nat.cast_zero, signPow_zero, one_smul, ← insert_eq]
      rw [← e, h3, h2, ih, decreasingProd_insert f ha]

end Supplements.ExteriorAlgebra
