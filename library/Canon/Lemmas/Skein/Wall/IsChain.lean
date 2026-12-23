/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps

/-!
# Chains of families of germs of tangles

A chain (`Skein.KRel.IsChain`) is a finite sequence of families of germs, the end of each being
the beginning of the next.  This file has the operations on chains which the assembly of the
wall chain theorem uses.

## Main results

* `Skein.KRel.IsChain.refl`, `Skein.KRel.IsChain.single`, `Skein.KRel.IsChain.snoc`,
  `Skein.KRel.IsChain.trans`: the empty chain, the chain of one family, a chain followed by one
  family, and the concatenation of two chains.
* `Skein.KRel.IsChain.induction_on`: a property of germs which holds at the beginning of a chain
  and is carried from the beginning to the end of every family of the chain holds at its end.
* `Skein.KRel.IsChain.bind`: every family of a chain is replaced by a chain with the same ends.
* `Skein.KRel.IsChain.rel_of_realisations`: germs have realisations in a type with a transitive
  relation; if two realisations of one germ are always related, and the two ends of every family
  of a chain have related realisations, then every realisation of the first germ of the chain is
  related to every realisation of the last.
-/

namespace Skein.KRel

variable {S : Type*} {n m : ℕ}
  {P Q : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop}
  {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}

/-- The empty chain from a germ to itself. -/
theorem IsChain.refl (P : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : IsChain P c c a a :=
  ⟨0, fun _ _ => c, fun _ _ => a, rfl, rfl, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- **Induction along a chain.**  A property of germs which holds for the first germ of a chain
and which, for every family of the chain, holds at the end of the family if it holds at its
beginning, holds for the last germ of the chain. -/
theorem IsChain.induction_on {R : (Fin n → ℝ × ℝ → S × ℝ) → (Fin m → ℝ × ℝ → S × ℝ) → Prop}
    (h : IsChain P c c' a a') (h0 : R c a)
    (hstep : ∀ K L, P K L → R (K 0) (L 0) → R (K 1) (L 1)) : R c' a' := by
  obtain ⟨N, K, L, rfl, rfl, rfl, rfl, hKL⟩ := h
  have key : ∀ k ≤ N, R (K k 0) (L k 0) := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := hKL k hk
      rw [← h1, ← h2]
      exact hstep _ _ h3 (ih (Nat.le_of_succ_le hk))
  exact key N le_rfl

/-- A chain followed by one more family. -/
theorem IsChain.snoc {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsChain P c (K 0) a (L 0)) (hKL : P K L) : IsChain P c (K 1) a (L 1) := by
  obtain ⟨N, K', L', hK0, hL0, hKN, hLN, hstep⟩ := h
  refine ⟨N + 1, fun k => if k < N then K' k else if k = N then K else fun _ => K 1,
    fun k => if k < N then L' k else if k = N then L else fun _ => L 1, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hK0.symm.trans hKN |>.symm
    · simpa [hN] using hK0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hL0.symm.trans hLN |>.symm
    · simpa [hN] using hL0
  · simp
  · simp
  · intro k hk
    rcases Nat.lt_or_ge (k + 1) N with h1 | h1
    · have h2 : k < N := Nat.lt_of_succ_lt h1
      simpa [h1, h2] using hstep k h2
    · rcases Nat.lt_or_ge k N with h2 | h2
      · obtain rfl : k + 1 = N := le_antisymm h2 h1
        obtain ⟨e1, e2, e3⟩ := hstep k h2
        simp only [Nat.lt_succ_self, if_true, lt_irrefl, if_false]
        exact ⟨e1.trans hKN, e2.trans hLN, e3⟩
      · obtain rfl : k = N := le_antisymm (Nat.lt_succ_iff.1 hk) h2
        simpa using hKL

/-- The chain of one family. -/
theorem IsChain.single {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hKL : P K L) : IsChain P (K 0) (K 1) (L 0) (L 1) :=
  (IsChain.refl P (K 0) (L 0)).snoc hKL

/-- The concatenation of two chains. -/
theorem IsChain.trans (h : IsChain P c c' a a') (h' : IsChain P c' c'' a' a'') :
    IsChain P c c'' a a'' :=
  h'.induction_on (R := fun x y => IsChain P c x a y) h fun _ _ hKL hc => hc.snoc hKL

/-- Every family of a chain is replaced by a chain with the same ends. -/
theorem IsChain.bind (h : IsChain P c c' a a')
    (hPQ : ∀ K L, P K L → IsChain Q (K 0) (K 1) (L 0) (L 1)) : IsChain Q c c' a a' :=
  h.induction_on (R := fun x y => IsChain Q c x a y) (IsChain.refl Q c a)
    fun K L hKL hc => hc.trans (hPQ K L hKL)

/-- **Chains and realisations.**  Let `V c a t` say that `t` is a realisation of the germ
`(c, a)`, and let `r` be a transitive relation on the realisations.  If two realisations of one
germ are always related, and the two ends of every family of a chain have related realisations,
then every realisation of the first germ of the chain is related to every realisation of the
last. -/
theorem IsChain.rel_of_realisations {α : Type*}
    {V : (Fin n → ℝ × ℝ → S × ℝ) → (Fin m → ℝ × ℝ → S × ℝ) → α → Prop} {r : α → α → Prop}
    (hr : ∀ x y z, r x y → r y z → r x z) (h : IsChain P c c' a a')
    (huniq : ∀ c a t t', V c a t → V c a t' → r t t')
    (hstep : ∀ K L, P K L → ∃ t t', V (K 0) (L 0) t ∧ V (K 1) (L 1) t' ∧ r t t')
    {t t' : α} (ht : V c a t) (ht' : V c' a' t') : r t t' := by
  refine h.induction_on (R := fun x y => ∀ t', V x y t' → r t t') (fun t' => huniq c a t t' ht)
    (fun K L hKL ih t' ht' => ?_) t' ht'
  obtain ⟨t₁, t₂, h₁, h₂, h₁₂⟩ := hstep K L hKL
  exact hr _ _ _ (hr _ _ _ (ih t₁ h₁) h₁₂) (huniq _ _ _ _ h₂ ht')

end Skein.KRel
