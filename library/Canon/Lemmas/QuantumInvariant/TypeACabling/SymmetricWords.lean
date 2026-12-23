/-
Deformed symmetric tensors and the weighted trace of a projection onto them.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Deformed symmetric tensors

A function on the words of length `m` in a linearly ordered alphabet is `a`-symmetric when its
value is multiplied by `a` whenever two neighbouring letters in increasing order are exchanged.
It is determined by its values at the weakly increasing words, and those are arbitrary, so the
diagonally weighted trace of a projection onto the `a`-symmetric functions is the sum of the
weights of the weakly increasing words.

## Main definitions

* `QuantumInvariant.IsWordSymmetric a v`: the condition.

## Main results

* `QuantumInvariant.IsWordSymmetric.eq_zero`: it is determined by the increasing words.
* `QuantumInvariant.sum_smul_prod_of_isWordSymmetric`: the weighted trace.
-/

open Finset

namespace QuantumInvariant

variable {K : Type*} [CommRing K] {ι : Type*} [LinearOrder ι] {m : ℕ}

/-- The place `i` of the neighbours `i`, `i + 1`. -/
abbrev leftPlace (i : Fin (m - 1)) : Fin m := ⟨i, lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩

/-- The place `i + 1` of the neighbours `i`, `i + 1`. -/
abbrev rightPlace (i : Fin (m - 1)) : Fin m := ⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩

/-- The pairs of places at which a word decreases. -/
def wordInversions (g : Fin m → ι) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ g p.2 < g p.1

/-- Exchanging two neighbours in increasing order adds one inversion. -/
theorem card_wordInversions_swap (g : Fin m → ι) (i : Fin (m - 1))
    (h : g (leftPlace i) < g (rightPlace i)) :
    (wordInversions (g ∘ Equiv.swap (leftPlace i) (rightPlace i))).card =
      (wordInversions g).card + 1 := by
  classical
  set σ := Equiv.swap (leftPlace i) (rightPlace i) with hσ
  have hmem : (leftPlace i, rightPlace i) ∈ wordInversions (g ∘ σ) := by
    simp only [wordInversions, mem_filter, mem_univ, true_and, Function.comp_apply, hσ,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨Fin.mk_lt_mk.2 (Nat.lt_succ_self _), h⟩
  have hval : ∀ a : Fin m, (σ a : ℕ) =
      if (a : ℕ) = i then (i : ℕ) + 1 else if (a : ℕ) = i + 1 then (i : ℕ) else a := by
    intro a
    rw [hσ, Equiv.swap_apply_def]
    simp only [Fin.ext_iff]
    split_ifs <;> rfl
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_nbij' (fun p => (σ p.1, σ p.2)) (fun p => (σ p.1, σ p.2)) ?_ ?_
    (fun p _ => by simp [hσ]) (fun p _ => by simp [hσ])
  · intro p hp
    simp only [coe_erase, Set.mem_sdiff, Finset.mem_coe, wordInversions, mem_filter, mem_univ,
      true_and, Function.comp_apply, Set.mem_singleton_iff] at hp ⊢
    refine ⟨?_, hp.1.2⟩
    have h1 := hp.1.1
    have h2 := hp.2
    simp only [Prod.ext_iff, Fin.ext_iff] at h2
    rw [Fin.lt_def] at h1 ⊢
    rw [hval, hval]
    split_ifs <;> omega
  · intro p hp
    simp only [coe_erase, Set.mem_sdiff, Finset.mem_coe, wordInversions, mem_filter, mem_univ,
      true_and, Function.comp_apply, Set.mem_singleton_iff] at hp ⊢
    have hne : ¬ ((p.1 : ℕ) = i ∧ (p.2 : ℕ) = i + 1) := fun hh => by
      have e1 : p.1 = leftPlace i := Fin.ext hh.1
      have e2 : p.2 = rightPlace i := Fin.ext hh.2
      rw [e1, e2] at hp
      exact lt_asymm h hp.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1 := hp.1
      rw [Fin.lt_def] at h1 ⊢
      rw [hval, hval]
      split_ifs <;> omega
    · rw [hσ, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact hp.2
    · intro e
      have h1 := hp.1
      simp only [Prod.ext_iff, Fin.ext_iff, hval] at e
      rw [Fin.lt_def] at h1
      split_ifs at e <;> omega

/-- The value is multiplied by `a` when two neighbours in increasing order are exchanged. -/
def IsWordSymmetric (a : K) (v : (Fin m → ι) → K) : Prop :=
  ∀ (i : Fin (m - 1)) (g : Fin m → ι), g (leftPlace i) < g (rightPlace i) →
    v (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) = a * v g

/-- **A symmetric function that vanishes at the increasing words is zero.** -/
theorem IsWordSymmetric.eq_zero {a : K} {v : (Fin m → ι) → K} (hv : IsWordSymmetric a v)
    (h0 : ∀ f, Monotone f → v f = 0) : v = 0 := by
  funext g
  induction hk : (wordInversions g).card using Nat.strong_induction_on generalizing g with
  | _ k ih =>
    by_cases hg : Monotone g
    · exact h0 g hg
    obtain ⟨i, hi⟩ : ∃ i : Fin (m - 1), g (rightPlace i) < g (leftPlace i) := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      refine hg ?_
      cases m with
      | zero => exact fun i => i.elim0
      | succ m => exact Fin.monotone_iff_le_succ.2 fun i => hne i
    have h' : (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) (leftPlace i) <
        (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) (rightPlace i) := by simpa using hi
    have e : (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) ∘
        Equiv.swap (leftPlace i) (rightPlace i) = g := funext fun j => by simp
    have hc := card_wordInversions_swap _ i h'
    rw [e] at hc
    have hstep := hv i _ h'
    rw [e] at hstep
    have hlt : (wordInversions (g ∘ Equiv.swap (leftPlace i) (rightPlace i))).card < k := by
      omega
    rw [hstep, ih _ hlt _ rfl]
    exact mul_zero a

open Classical in
/-- The symmetric function of the letters of the increasing word `f`. -/
noncomputable def symWord (a : K) (f g : Fin m → ι) : K :=
  if (univ.val.map g : Multiset ι) = univ.val.map f then a ^ (wordInversions g).card else 0

/-- It is symmetric. -/
theorem isWordSymmetric_symWord (a : K) (f : Fin m → ι) : IsWordSymmetric a (symWord a f) := by
  intro i g hg
  have e : (univ.val.map (g ∘ Equiv.swap (leftPlace i) (rightPlace i)) : Multiset ι) =
      univ.val.map g := by
    rw [← Multiset.map_map]
    congr 1
    exact congrArg Finset.val (Finset.map_univ_equiv (Equiv.swap (leftPlace i) (rightPlace i)))
  simp only [symWord, e, card_wordInversions_swap g i hg]
  split_ifs
  · ring
  · rw [mul_zero]

/-- An increasing word has no inversion. -/
theorem wordInversions_eq_empty {f : Fin m → ι} (hf : Monotone f) : wordInversions f = ∅ :=
  filter_eq_empty_iff.2 fun _ _ hp => (hf hp.1.le).not_gt hp.2

/-- Two increasing words with the same letters are equal. -/
theorem eq_of_monotone_of_map_eq {f f' : Fin m → ι} (hf : Monotone f) (hf' : Monotone f')
    (h : (univ.val.map f : Multiset ι) = univ.val.map f') : f = f' := by
  rw [Fin.univ_def, Multiset.map_coe, Multiset.map_coe, Multiset.coe_eq_coe,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  exact List.ofFn_injective (List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    hf.sortedLE_ofFn.pairwise hf'.sortedLE_ofFn.pairwise h)

open Classical in
/-- **The weighted trace of a projection onto the symmetric functions** is the sum of the weights
of the increasing words. -/
theorem sum_smul_prod_of_isWordSymmetric [Fintype ι] [DecidableEq (Fin m → ι)] {S : Type*}
    [CommRing S] [Algebra K S] (x : ι → S) {a : K}
    (P : Matrix (Fin m → ι) (Fin m → ι) K)
    (hrange : ∀ v, IsWordSymmetric a (P.mulVec v))
    (hfix : ∀ v, IsWordSymmetric a v → P.mulVec v = v) :
    ∑ g, P g g • ∏ j, x (g j) = ∑ f : Fin m → ι with Monotone f, ∏ j, x (f j) := by
  have hsym1 : ∀ f : Fin m → ι, Monotone f → ∀ f' : Fin m → ι, Monotone f' →
      symWord a f f' = if f' = f then 1 else 0 := by
    intro f hf f' hf'
    rw [symWord, wordInversions_eq_empty hf', card_empty, pow_zero]
    by_cases he : f' = f
    · rw [if_pos (by rw [he]), if_pos he]
    · rw [if_neg fun h => he (eq_of_monotone_of_map_eq hf' hf h), if_neg he]
  have hexp : ∀ v, P.mulVec v =
      fun g => ∑ f : Fin m → ι with Monotone f, P.mulVec v f * symWord a f g := by
    intro v
    refine sub_eq_zero.1 (IsWordSymmetric.eq_zero (a := a) ?_ fun f' hf' => ?_)
    · intro i g hg
      simp only [Pi.sub_apply, hrange v i g hg, mul_sum, mul_sub]
      congr 1
      exact sum_congr rfl fun f _ => by
        rw [isWordSymmetric_symWord a f i g hg]
        ring
    · rw [Pi.sub_apply, Finset.sum_eq_single f' (fun f hf hne => by
        rw [hsym1 f (mem_filter.1 hf).2 f' hf', if_neg hne.symm, mul_zero])
        fun h => absurd (mem_filter.2 ⟨mem_univ _, hf'⟩) h, hsym1 f' hf' f' hf', if_pos rfl,
        mul_one, sub_self]
  have hdiag : ∀ g, P g g = ∑ f : Fin m → ι with Monotone f, P f g * symWord a f g := by
    intro g
    have h := congrFun (hexp (Pi.single g 1)) g
    simpa [Matrix.mulVec_single] using h
  simp only [hdiag, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  have hw : ∀ g, (P f g * symWord a f g) • ∏ j, x (g j) =
      (P f g * symWord a f g) • ∏ j, x (f j) := by
    intro g
    by_cases h : (univ.val.map g : Multiset ι) = univ.val.map f
    · have hx : ∀ g' : Fin m → ι, ∏ j, x (g' j) =
          ((univ.val.map g' : Multiset ι).map x).prod := fun g' => by
        rw [Multiset.map_map]
        rfl
      rw [hx g, hx f, h]
    · rw [symWord, if_neg h, mul_zero, zero_smul, zero_smul]
  rw [sum_congr rfl fun g _ => hw g, ← Finset.sum_smul]
  have h := congrFun (hfix _ (isWordSymmetric_symWord a f)) f
  rw [hsym1 f (mem_filter.1 hf).2 f (mem_filter.1 hf).2, if_pos rfl] at h
  simp only [Matrix.mulVec, dotProduct] at h
  rw [h, one_smul]

end QuantumInvariant
