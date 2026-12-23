/-
The parity of the crossings of a component of a closed braid with itself.
-/
import Canon.Lemmas.Burau.ColouredTrivialStrand
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# The crossings of a component with itself

Let `S` be a set of strands of a braid word.  The signed number of the crossings of two strands
of `S` is the weighted sum of the exponents of the products `Burau.passProd`, and its parity is
that of the permutation which the word induces on the positions of `S`
(`StandardForms.Torres.exists_perm_sign_eq`).  For the strands of one cycle of the permutation of
the strands it has the parity of their number minus one
(`StandardForms.Torres.neg_one_zpow_selfCrossing`).
-/

namespace StandardForms.Torres

open Burau Braid Equiv

variable {m : ℕ}

/-- The weighted sum of the exponents of the products of a word with a first letter: the letter
adds its sign times the weights of its two strands. -/
theorem sum_mul_passProd_cons (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool))
    (c : Fin m → ℤ) :
    ∑ k, c k * (passProd (l :: w) (fun j => Multiplicative.ofAdd (c j)) k).toAdd =
      (if l.2 then 1 else -1) * (c (lo l.1) * c (hi l.1)) +
        ∑ k, c (BraidGroup.adjSwap m l.1 k) *
          (passProd w (fun j => Multiplicative.ofAdd (c (BraidGroup.adjSwap m l.1 j))) k).toAdd := by
  simp only [passProd_cons, toAdd_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · obtain ⟨i, b⟩ := l
    cases b <;>
      simp [apply_ite (Multiplicative.toAdd), Finset.sum_ite_eq', mul_comm]
  · rw [← Equiv.sum_comp (BraidGroup.adjSwap m l.1)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjSwap_adjSwap]
    rfl

/-- **The crossings inside a set of strands and the sign of the permutation of the set.**  Let `p`
send a position to the strand in it and let `R` fix the strands outside `S` and carry `S` to
itself in the order of the positions.  After the word such a permutation exists whose sign is that
of `R` times `-1` to the number of the crossings of two strands of `S`. -/
theorem exists_perm_sign_eq (S : Fin m → Prop) [DecidablePred S]
    (w : List (Fin (m - 1) × Bool)) (p R : Perm (Fin m)) (hfix : ∀ a, ¬ S a → R a = a)
    (hmem : ∀ a, S a → S (R a))
    (hmono : ∀ a b, S a → S b → a < b → p⁻¹ (R a) < p⁻¹ (R b)) :
    ∃ R' : Perm (Fin m), (∀ a, ¬ S a → R' a = a) ∧ (∀ a, S a → S (R' a)) ∧
      (∀ a b, S a → S b → a < b →
        strandPerm w (p⁻¹ (R' a)) < strandPerm w (p⁻¹ (R' b))) ∧
      Perm.sign R' = Perm.sign R * (-1 : ℤˣ) ^ ∑ k, (if S (p k) then (1 : ℤ) else 0) *
        (passProd w (fun j => Multiplicative.ofAdd (if S (p j) then (1 : ℤ) else 0)) k).toAdd := by
  induction w generalizing p R with
  | nil => exact ⟨R, hfix, hmem, by simpa using hmono, by simp⟩
  | cons l w ih =>
    set τ : Perm (Fin m) := BraidGroup.adjSwap m l.1 with hτ
    have hττ : ∀ k, τ (τ k) = k := adjSwap_adjSwap l.1
    have hinv : ∀ x, (p * τ)⁻¹ x = τ (p⁻¹ x) := fun x => by
      rw [Perm.inv_def, Equiv.symm_apply_eq, Perm.mul_apply, hττ, Perm.inv_def, apply_symm_apply]
    rw [sum_mul_passProd_cons l w fun k => if S (p k) then (1 : ℤ) else 0]
    by_cases hboth : S (p (lo l.1)) ∧ S (p (hi l.1))
    · -- the two strands of the letter lie in `S`: they are exchanged
      set q : Perm (Fin m) := Equiv.swap (p (lo l.1)) (p (hi l.1)) with hq
      have hqS : ∀ x, S (q x) ↔ S x := fun x => by
        rcases eq_or_ne x (p (lo l.1)) with rfl | h1
        · simp [hq, hboth]
        · rcases eq_or_ne x (p (hi l.1)) with rfl | h2
          · simp [hq, hboth]
          · rw [hq, swap_apply_of_ne_of_ne h1 h2]
      have hqτ : ∀ x, τ (p⁻¹ (q x)) = p⁻¹ x := fun x => by
        have h : q x = p (τ (p⁻¹ x)) := by
          have h1 := Equiv.swap_apply_apply p (lo l.1) (hi l.1)
          rw [hq, h1]
          rfl
        rw [h, Perm.inv_def, symm_apply_apply, hττ]
      obtain ⟨R', h1, h2, h3, h4⟩ := ih (p * τ) (q * R)
        (fun a ha => by
          have h5 : a ≠ p (lo l.1) := fun h => ha (h ▸ hboth.1)
          have h6 : a ≠ p (hi l.1) := fun h => ha (h ▸ hboth.2)
          rw [Perm.mul_apply, hfix a ha, hq, swap_apply_of_ne_of_ne h5 h6])
        (fun a ha => (hqS _).2 (hmem a ha))
        (fun a b ha hb hab => by
          rw [hinv, hinv, Perm.mul_apply, Perm.mul_apply, hqτ, hqτ]
          exact hmono a b ha hb hab)
      refine ⟨R', h1, h2, fun a b ha hb hab => ?_, ?_⟩
      · have := h3 a b ha hb hab
        rwa [hinv, hinv] at this
      · have hne : p (lo l.1) ≠ p (hi l.1) := fun h => lo_ne_hi l.1 (p.injective h)
        rw [h4, map_mul, hq, Perm.sign_swap hne, if_pos hboth.1, if_pos hboth.2, zpow_add]
        simp only [Perm.mul_apply]
        cases l.2 <;> simp [hτ, mul_comm]
    · -- the letter does not change the order of the strands of `S`
      obtain ⟨R', h1, h2, h3, h4⟩ := ih (p * τ) R hfix hmem (fun a b ha hb hab => by
        rw [hinv, hinv]
        have hlt := hmono a b ha hb hab
        by_contra hcon
        apply hboth
        have hval : ∀ k : Fin m, (τ k).val = if k.val = l.1.val then l.1.val + 1
            else if k.val = l.1.val + 1 then l.1.val else k.val := fun k => by
          split_ifs with h1 h2
          · exact adjSwap_val_left l.1 h1
          · exact adjSwap_val_right l.1 h2
          · exact adjSwap_val_other l.1 h1 h2
        rw [Fin.lt_def] at hlt hcon
        rw [hval, hval] at hcon
        have h5 : p⁻¹ (R a) = lo l.1 ∧ p⁻¹ (R b) = hi l.1 := by
          constructor <;> refine Fin.ext ?_ <;> simp only [lo_val, hi_val] <;>
            split_ifs at hcon <;> omega
        rw [← h5.1, ← h5.2, Perm.inv_def, apply_symm_apply, apply_symm_apply]
        exact ⟨hmem a ha, hmem b hb⟩)
      refine ⟨R', h1, h2, fun a b ha hb hab => ?_, ?_⟩
      · have := h3 a b ha hb hab
        rwa [hinv, hinv] at this
      · rw [h4]
        congr 2
        simp only [Perm.mul_apply]
        rw [not_and_or] at hboth
        rcases hboth with h | h <;> simp [h, hτ]

/-- **The crossings of a component with itself.**  For the strands of one cycle of the permutation
of the strands, the signed number of their crossings among themselves has the parity of their
number minus one. -/
theorem neg_one_zpow_selfCrossing (w : List (Fin (m - 1) × Bool)) (x₀ : Fin m)
    (S : Fin m → Prop) [DecidablePred S] (hS : ∀ k, S k ↔ (strandPerm w).SameCycle x₀ k) :
    (-1 : ℤˣ) ^ (∑ k, (if S k then (1 : ℤ) else 0) *
        (passProd w (fun j => Multiplicative.ofAdd (if S j then (1 : ℤ) else 0)) k).toAdd) =
      -(-1) ^ (Finset.univ.filter S).card := by
  obtain ⟨R, hfix, hmem, hmono, hsign⟩ := exists_perm_sign_eq S w 1 1 (fun _ _ => rfl)
    (fun _ h => h) fun a b _ _ h => h
  simp only [inv_one, Perm.one_apply, map_one, one_mul] at hmono hsign
  have hσS : ∀ k, S (strandPerm w k) ↔ S k := fun k => by
    rw [hS, hS, Perm.sameCycle_apply_right]
  -- an increasing map of the set to itself is the identity
  let g : {a // S a} → {a // S a} := fun a => ⟨strandPerm w (R a), (hσS _).2 (hmem a a.2)⟩
  have hg : StrictMono g := fun a b hab => hmono a b a.2 b.2 hab
  have hid : ∀ a, S a → strandPerm w (R a) = a := fun a ha =>
    congrArg Subtype.val (le_antisymm (hg.apply_le (x := ⟨a, ha⟩)) (hg.le_apply (x := ⟨a, ha⟩)))
  have hR : R⁻¹ = (strandPerm w).cycleOf x₀ := by
    refine Equiv.ext fun x => ?_
    rw [Perm.cycleOf_apply, Perm.inv_def, symm_apply_eq]
    split_ifs with h
    · have hx : S (R.symm x) := by
        by_contra hn
        have := hfix _ hn
        rw [apply_symm_apply] at this
        exact hn (this ▸ (hS x).2 h)
      have := hid _ hx
      rw [apply_symm_apply] at this
      rw [this, apply_symm_apply]
    · exact (hfix x fun hx => h ((hS x).1 hx)).symm
  refine (Eq.trans (by convert hsign.symm using 0; congr!) (Perm.sign_inv R).symm).trans ?_
  rw [hR]
  by_cases hx : strandPerm w x₀ = x₀
  · have h1 : Finset.univ.filter S = {x₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hS]
      exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ Perm.SameCycle.refl _ _⟩
    rw [(Perm.cycleOf_eq_one_iff _).2 hx, h1]
    simp
  · have h1 : ((strandPerm w).cycleOf x₀).support = Finset.univ.filter S := by
      ext k
      simp only [Perm.mem_support_cycleOf_iff' hx, Finset.mem_filter, Finset.mem_univ, true_and, hS]
    rw [(Perm.isCycle_cycleOf _ hx).sign, h1]

end StandardForms.Torres
