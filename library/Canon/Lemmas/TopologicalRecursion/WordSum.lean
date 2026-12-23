/-
Sums of a symmetric function over words in two kinds of letters.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum

/-!
# Sums over words in two kinds of letters

The sum of a symmetric function over all words is one over those in which the letters of the first
kind come first.

## Main result

* `TopologicalRecursion.sum_words`: with the factors `1 / n!` and `1 / (i! j!)` there are no others.
-/

open Finset

namespace TopologicalRecursion

variable {α β : Type*} [Fintype α] [Fintype β] {M : Type*} [AddCommGroup M]

/-- The sum over the words in which exactly the first `i` letters are of the first kind. -/
private theorem sum_choose {n : ℕ} {F : (Fin n → α ⊕ β) → M}
    (hF : ∀ (π : Equiv.Perm (Fin n)) e, F (e ∘ π) = F e) :
    ∑ e, F e = ∑ i ∈ range (n + 1), n.choose i •
      ∑ e with ∀ k : Fin n, (e k).isLeft ↔ k.1 < i, F e := by
  classical
  let G (s : Finset (Fin n)) : M := ∑ e with ∀ k : Fin n, (e k).isLeft ↔ k ∈ s, F e
  have h1 : ∑ e, F e = ∑ s, G s := by
    rw [← Finset.sum_fiberwise _ fun e : Fin n → α ⊕ β => univ.filter fun k => (e k).isLeft]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr (Finset.filter_congr fun e _ => ?_)
      fun _ _ => rfl
    simp [Finset.ext_iff]
  have h2 (s t : Finset (Fin n)) (hst : s.card = t.card) : G s = G t := by
    have e₀ : {k // k ∈ t} ≃ {k // k ∈ s} := Fintype.equivOfCardEq (by simp [hst])
    have hπ (k) : e₀.extendSubtype k ∈ s ↔ k ∈ t :=
      ⟨fun h => by_contra fun hk => e₀.extendSubtype_not_mem k hk h, e₀.extendSubtype_mem k⟩
    refine Finset.sum_bij' (fun e _ => e ∘ e₀.extendSubtype)
      (fun e _ => e ∘ e₀.extendSubtype.symm) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact fun k => (he _).trans (hπ k)
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact fun k => (he _).trans (by rw [← hπ, Equiv.apply_symm_apply])
    · intro e _
      ext k
      simp
    · intro e _
      ext k
      simp
    · exact fun e _ => (hF _ e).symm
  rw [h1, ← Finset.powerset_univ]
  have h3 : ∀ s ∈ (univ : Finset (Fin n)).powerset, G s =
      ∑ e with ∀ k : Fin n, (e k).isLeft ↔ k.1 < s.card, F e := fun s _ => by
    refine (h2 s (univ.filter fun k => k.1 < s.card) ?_).trans ?_
    · rw [Fin.card_filter_val_lt]
      exact (min_eq_right (card_finset_fin_le s)).symm
    · simp [G]
  rw [Finset.sum_congr rfl h3, Finset.sum_powerset_apply_card fun i =>
    ∑ e with ∀ k : Fin n, (e k).isLeft ↔ k.1 < i, F e]
  simp

/-- These words are pairs of words. -/
private theorem sum_append {m n : ℕ} (F : (Fin (m + n) → α ⊕ β) → M) :
    ∑ e with ∀ k : Fin (m + n), (e k).isLeft ↔ k.1 < m, F e =
      ∑ a : Fin m → α, ∑ b : Fin n → β, F (Fin.append (Sum.inl ∘ a) (Sum.inr ∘ b)) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : (Fin m → α) × (Fin n → β) =>
    Fin.append (Sum.inl ∘ p.1) (Sum.inr ∘ p.2)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro p _
    simp only [mem_filter, mem_univ, true_and]
    exact fun k => k.addCases (by simp) (by simp)
  · intro p _ q _ h
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simpa using congrFun h (k.castAdd n)
    · simpa using congrFun h (k.natAdd m)
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    have h1 (k : Fin m) : ∃ a, e (k.castAdd n) = Sum.inl a :=
      Sum.isLeft_iff.1 ((he _).2 (by simp))
    have h2 (k : Fin n) : ∃ b, e (k.natAdd m) = Sum.inr b :=
      Sum.isRight_iff.1 (by rw [← Sum.not_isLeft, he]; simp)
    choose a ha using h1
    choose b hb using h2
    refine ⟨(a, b), by simp, funext fun k => ?_⟩
    refine k.addCases (fun k => ?_) fun k => ?_
    · simp [ha]
    · simp [hb]

/-- **Symmetric functions of words.**  Let the function `F` of the words with `n` letters not depend
on their order.  The sum over all words, divided by `n!`, is that over the pairs of a word in the
letters of the first kind, with `i` letters, and one in those of the second kind, with `j` letters,
divided by `i! j!`. -/
theorem sum_words {K : Type*} [Field K] [CharZero K] [Module K M] {n : ℕ}
    {F : (n : ℕ) → (Fin n → α ⊕ β) → M}
    (hF : ∀ (π : Equiv.Perm (Fin n)) e, F n (e ∘ π) = F n e) :
    ∑ e, (n.factorial : K)⁻¹ • F n e = ∑ m ∈ HasAntidiagonal.antidiagonal n,
      ∑ a : Fin m.1 → α, ∑ b : Fin m.2 → β, (m.1.factorial * m.2.factorial : K)⁻¹ •
        F _ (Fin.append (Sum.inl ∘ a) (Sum.inr ∘ b)) := by
  have h1 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i _ => n.choose i • ∑ e with ∀ k : Fin n, (e k).isLeft ↔ k.1 < i, F n e) n
  rw [← Finset.smul_sum, sum_choose hF, ← Nat.succ_eq_add_one, ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  subst hij
  have h2 : ((i + j).factorial : K) = (i + j).choose i * (i.factorial * j.factorial) := by
    rw [← mul_assoc]
    exact_mod_cast (Nat.choose_symm_add ▸ Nat.add_choose_mul_factorial_mul_factorial i j).symm
  have h3 : ((i + j).choose i : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  simp only [← Finset.smul_sum]
  rw [sum_append, ← Nat.cast_smul_eq_nsmul K, smul_smul, h2, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ h3, mul_one]

end TopologicalRecursion
