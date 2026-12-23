/-
Families of numbers of markings on several legs that are continued between adjacent legs.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.RationalPair
import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Markings on several legs

A marking is a leg and a positive integer.  A family of numbers indexed by the finite multisets of
markings is continued between the legs `i` and `i + 1` if, the other markings being fixed, the two
sequences in the integer of one marking are continued along the framing of `i`, up to nonzero
factors.  Two such families that agree when all markings lie on the first leg are equal.

## Main results

* `TopologicalVertex.Continuation.eq_of_isContinued`: the uniqueness.
-/

namespace TopologicalVertex.Continuation

variable {K : Type*} [Field K] [Algebra ℚ K] {N : ℕ}

/-- **A continued family is determined by the first leg**, for framings that are not rational. -/
theorem eq_of_isContinued {β : Fin N → K} (hβ : ∀ i, ∀ r : ℚ, β i ≠ r) {c d : Fin N → ℕ → K}
    (hd : ∀ i m, 0 < m → d i m ≠ 0) {A B : Multiset (Fin (N + 1) × ℕ) → K}
    (hA : ∀ i L, (∀ p ∈ L, 0 < p.2) → IsContinued (β i)
      (fun m => c i m * A ((i.castSucc, m) ::ₘ L)) fun l => d i l * A ((i.succ, l) ::ₘ L))
    (hB : ∀ i L, (∀ p ∈ L, 0 < p.2) → IsContinued (β i)
      (fun m => c i m * B ((i.castSucc, m) ::ₘ L)) fun l => d i l * B ((i.succ, l) ::ₘ L))
    (h0 : ∀ L, (∀ p ∈ L, p.1 = 0 ∧ 0 < p.2) → A L = B L) {L : Multiset (Fin (N + 1) × ℕ)}
    (hL : ∀ p ∈ L, 0 < p.2) : A L = B L := by
  induction hs : (L.map fun p => (p.1 : ℕ)).sum using Nat.strong_induction_on generalizing L with
  | _ s ih =>
    by_cases hzero : ∀ p ∈ L, p.1 = 0
    · exact h0 L fun p hp => ⟨hzero p hp, hL p hp⟩
    · push Not at hzero
      obtain ⟨⟨j, l⟩, hp, hj⟩ := hzero
      obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
      obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hp
      have hl : 0 < l := hL _ (Multiset.mem_cons_self _ _)
      have hM : ∀ q ∈ M, 0 < q.2 := fun q hq => hL q (Multiset.mem_cons_of_mem hq)
      have e := ((hA i M hM).add ((hB i M hM).const_mul (-1))).eq_zero (hβ i) (fun m hm => by
        have h : A ((i.castSucc, m) ::ₘ M) = B ((i.castSucc, m) ::ₘ M) :=
          ih _ (by simp [← hs]) (by simpa [hm] using hM) rfl
        simp [h]) l hl
      rw [neg_one_mul, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero, sub_eq_zero] at e
      exact e.resolve_left (hd i l hl)

end TopologicalVertex.Continuation
