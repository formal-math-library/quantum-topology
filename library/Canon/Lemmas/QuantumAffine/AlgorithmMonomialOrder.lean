import Canon.Lemmas.QuantumAffine.Algorithm
import Canon.Lemmas.QuantumAffine.AlgorithmUnique

/-!
# Runs along the order of the monomials

The runs that only respect the order of the monomials by their quotients expand from the top
down: no monomial that is above an expanded one appears later. So their finished states agree
with one another and with those of the runs along any total order of the weights.

## Main statements

* `QuantumGroup.QuantumAffine.ReachesAlong.exists_runInvariant`.
* `QuantumGroup.QuantumAffine.ReachesAlong.finished_eq`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine.Algorithm (State)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- In finite type, off the roots of unity, the quotient order of monomials is strict. -/
theorem isStrictOrder_isAProductBelow (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    IsStrictOrder (I × ℂˣ →₀ ℤ) (IsAProductBelow C q) :=
  { irrefl := fun _ h => h.1 rfl
    trans := fun _ _ _ hab hbc => hab.trans hC hq hbc }

/-- Expansions go down in the quotient order. -/
theorem IsSl2Expansion.isAProductBelow (hq : ¬ IsOfFinOrder q) {j : I} {m n : I × ℂˣ →₀ ℤ}
    {L : (I × ℂˣ →₀ ℤ) →₀ ℕ} (hL : IsSl2Expansion C q j m L) (hne : n ≠ m) (hn : L n ≠ 0) :
    IsAProductBelow C q n m := by
  obtain ⟨β, rfl⟩ := (hL.spec hq).2.1 n hn
  exact ⟨hne, β.mapDomain (Prod.mk j), sub_sum_add_aProduct β⟩

variable {top : I × ℂˣ →₀ ℤ} {S : State I} {k : ℕ}

/-- Every state of a run along the order of the monomials satisfies the invariant. -/
theorem ReachesAlong.exists_runInvariant (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) :
    ∃ p, RunInvariant (IsAProductBelow C q) top (chosenExpansion C q) S p := by
  have := isStrictOrder_isAProductBelow hC hq
  induction h with
  | start => exact ⟨_, runInvariant_start⟩
  | step _ hx hE ih =>
    obtain ⟨p, hp⟩ := ih
    exact hp.expansion (eq_chosenExpansion hq)
      (fun _ _ _ _ hL hne h0 => hL.isAProductBelow hq hne h0) hx.1
      (fun m hlt hm => hx.2.2 m hlt hm) hE

/-- Two finished runs along the order of the monomials have the same coefficients and colours. -/
theorem ReachesAlong.finished_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {S' : State I} {k' : ℕ} (h : ReachesAlong C q (IsAProductBelow C q) top S k)
    (h' : ReachesAlong C q (IsAProductBelow C q) top S' k') (hf : S.IsFinished) (hf' : S'.IsFinished) :
    S.s = S'.s ∧ S.c = S'.c := by
  obtain ⟨p, hp⟩ := h.exists_runInvariant hC hq
  obtain ⟨p', hp'⟩ := h'.exists_runInvariant hC hq
  have := isStrictOrder_isAProductBelow hC hq
  exact hp.finished_eq (chosenExpansion_lt
    fun _ _ _ _ hL hne h0 => hL.isAProductBelow hq hne h0) hp' hf hf'

/-- A finished run along the order of the monomials ends like one along an order of the
weights. -/
theorem ReachesAlong.finished_eq_algorithmReaches (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    {S' : State I} {k' : ℕ} (h : ReachesAlong C q (IsAProductBelow C q) top S k)
    (h' : AlgorithmReaches C q r top S' k') (hf : S.IsFinished) (hf' : S'.IsFinished) :
    S.s = S'.s ∧ S.c = S'.c := by
  obtain ⟨p, hp⟩ := h.exists_runInvariant hC hq
  obtain ⟨p', hp'⟩ := QuantumGroup.QuantumAffine.exists_runInvariant hC hq hr
    (eq_chosenExpansion hq) h'
  have := isStrictOrder_isAProductBelow hC hq
  exact hp.finished_eq (chosenExpansion_lt
    fun _ _ _ _ hL hne h0 => hL.isAProductBelow hq hne h0) hp' hf hf'

end QuantumGroup.QuantumAffine
