import Canon.Lemmas.QuantumAffine.AlgorithmUnique

/-!
# The stages of the expansion algorithm

A node at which a monomial has its full colour is not moved by expanding that monomial.  In every
state that a run reaches, the coefficient of a monomial other than the first one is its largest
colour.  In finite type, off the roots of unity, the expanded monomials have full colours and none
of those left is higher than one of them.

## Main statements

* `QuantumAffine.Algorithm.State.process_c_of_full`: the expansion at a full node changes nothing.
* `QuantumGroup.QuantumAffine.AlgorithmReaches.eq_sup_colour`: the coefficient is the largest
  colour.
* `QuantumGroup.QuantumAffine.AlgorithmReaches.colour_eq_and_downwards`: expanded monomials are
  full and lie above those left.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine (monomialWeight)
open _root_.QuantumAffine.Algorithm (State start)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- Where the colour of `m` at `i` is full, expanding `m` leaves all colours at `i` as they
were. -/
theorem _root_.QuantumAffine.Algorithm.State.process_c_of_full (S : State I)
    (L : I → (I × ℂˣ →₀ ℤ) →₀ ℕ) (m : I × ℂˣ →₀ ℤ) (hm : S.s m ≠ 0)
    (hL : ∀ i, S.c i m < S.s m → IsSl2Expansion C q i m (L i)) {i : I}
    (hi : S.c i m = S.s m) : (S.process C q L m hm hL).c i = S.c i := by
  funext n
  by_cases hn : n = m
  · simp [State.process, State.newColour, hn, hi]
  · simp [State.process, State.newColour, hn, hi]

/-- Where all colours of `m` are full, expanding `m` only records it as expanded. -/
theorem IsExpansion.eq_of_full {S S' : State I} {m : I × ℂˣ →₀ ℤ} (h : IsExpansion C q S m S')
    (hfull : ∀ i, S.c i m = S.s m) :
    S'.s = S.s ∧ S'.c = S.c ∧ S'.done = insert m S.done := by
  obtain ⟨-, hm, L, hL, rfl⟩ := h
  refine ⟨Finsupp.ext fun n => ?_, funext fun i => S.process_c_of_full L m hm hL (hfull i), rfl⟩
  simp only [State.process, Finsupp.onFinset_apply]
  split_ifs with hn
  · rw [hn]
  · refine max_eq_left (Finset.sup_le fun i _ => ?_)
    have := congrFun (S.process_c_of_full L m hm hL (hfull i)) n
    exact le_of_eq_of_le this (S.c_le i n)

variable {r : (I → ℤ) → (I → ℤ) → Prop} {top : I × ℂˣ →₀ ℤ} {S : State I} {k : ℕ}

/-- In a reached state the coefficient of a monomial other than the first is its largest
colour. -/
theorem AlgorithmReaches.eq_sup_colour (h : AlgorithmReaches C q r top S k)
    {n : I × ℂˣ →₀ ℤ} (hn : n ≠ top) : S.s n = Finset.univ.sup fun i => S.c i n := by
  induction h generalizing n with
  | start =>
    exact (Finsupp.single_eq_of_ne hn).trans
      (Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => le_rfl)).symm
  | @step S S' k m _ hx hE ih =>
    obtain ⟨-, hm, L, hL, rfl⟩ := hE
    simp only [State.process, Finsupp.onFinset_apply]
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos rfl]
      refine le_antisymm ?_ (Finset.sup_le fun i _ => by simp [State.newColour])
      by_contra hlt
      refine hm ((ih hn).trans (Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)))
      exact absurd ((le_of_eq (by simp [State.newColour])).trans
        (Finset.le_sup (f := fun i => S.newColour L n i n) (Finset.mem_univ i))) hlt
    · rw [if_neg hnm, ih hn]
      refine max_eq_right (Finset.sup_mono_fun fun i _ => ?_)
      simp [State.newColour, hnm]

/-- A monomial other than the first occurs in a reached state only with a colour. -/
theorem AlgorithmReaches.exists_colour_ne_zero (h : AlgorithmReaches C q r top S k)
    {n : I × ℂˣ →₀ ℤ} (hn : n ≠ top) (h0 : S.s n ≠ 0) : ∃ i, S.c i n ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h0 (by rw [h.eq_sup_colour hn]; simp [hall])

/-- In finite type, off the roots of unity, an expanded monomial of a reached state has full
colour at every node, and no monomial left in the state is higher. -/
theorem AlgorithmReaches.colour_eq_and_downwards (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hr : IsWeightOrder C r) (h : AlgorithmReaches C q r top S k) {n : I × ℂˣ →₀ ℤ}
    (hn : n ∈ S.done) :
    (∀ i, S.c i n = S.s n) ∧
      ∀ m ∉ S.done, S.s m ≠ 0 → ¬ r (monomialWeight n) (monomialWeight m) := by
  obtain ⟨p, hp⟩ := exists_runInvariant hC hq hr (eq_chosenExpansion hq) h
  exact ⟨hp.colour_done n hn, hp.downwards n hn⟩

end QuantumGroup.QuantumAffine
