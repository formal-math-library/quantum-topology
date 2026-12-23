import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Face

/-!
# Walking towards a cusp

A cusp beyond a dart is reached through finitely many triangles: the chords crossing the chord
from the opposite corner to the cusp become fewer at each step.

## Main results

* `Canon.Farey.Triangulation.induction_beyond`
-/

namespace Canon.Farey.Triangulation

open FareyCusp

variable {I : Type*} {G : I → Subgroup ModularWord} {P : Triangulation G}

variable (P) in
/-- The chords that cross the chord from the apex of a dart to a cusp. -/
def crossingSet (w : P.Dart) (z : FareyCusp) : Set (FareyCusp × FareyCusp) :=
  {p | P.chord w.idx p.1 p.2 ∧ Crosses w.apex z p.1 p.2}

/-- Induction on the darts that have the cusp `z` on their right. The triangle across such a dart
`x.rev` has `z` as its corner, or has `z` beyond one of its two other sides, and in that case the
property may be assumed there. -/
theorem induction_beyond {z : FareyCusp} {motive : P.Dart → Prop}
    (apex : ∀ x : P.Dart, sbtw x.dst z x.src → x.apex = z → motive x.rev)
    (next : ∀ x : P.Dart, sbtw x.dst z x.src → sbtw x.dst z x.apex → motive x.next → motive x.rev)
    (next_next : ∀ x : P.Dart, sbtw x.dst z x.src → sbtw x.apex z x.src → motive x.next.next →
      motive x.rev)
    (w : P.Dart) (hz : sbtw w.src z w.dst) : motive w := by
  induction hn : (P.crossingSet w z).ncard using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨x, rfl⟩ : ∃ x : P.Dart, x.rev = w := ⟨w.rev, rfl⟩
    change sbtw x.dst z x.src at hz
    have q₁ : sbtw x.src x.rev.apex x.dst := sbtw_cyclic_left x.rev.isTriangle.1
    have q₂ := x.isTriangle.1
    rcases eq_or_ne z x.apex with rfl | hzd
    · exact apex x hz rfl
    -- a chord crossing the shorter chord crosses the longer one
    have step : ∀ {a' : FareyCusp}, P.chord x.idx x.rev.apex a' →
        (∀ q, Crosses a' z x.rev.apex q → Crosses x.src x.dst x.rev.apex q) →
        (a' = x.src ∨ a' = x.dst) →
        {p : FareyCusp × FareyCusp | P.chord x.idx p.1 p.2 ∧ Crosses a' z p.1 p.2}.ncard <
          (P.crossingSet x.rev z).ncard := by
      intro a' hba hend hor
      have hcr : Crosses x.rev.apex z x.src x.dst := crosses_comm.1 (crosses_of_sbtw q₁ hz)
      refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (P.finite_crossing _ _ _)
      · rintro ⟨p, q⟩ ⟨hpq, hc⟩
        refine ⟨hpq, ?_⟩
        rcases crosses_triangle (c := x.rev.apex) hc with e | e | e | e
        · exact crosses_swap_left.1 e
        · exact absurd e (P.noncrossing _ _ _ _ _ hba hpq)
        · change p = x.rev.apex at e
          subst e
          exact absurd (hend q hc) (P.noncrossing _ _ _ _ _ x.chord hpq)
        · change q = x.rev.apex at e
          subst e
          exact absurd (hend p (crosses_swap_right.1 hc))
            (P.noncrossing _ _ _ _ _ x.chord (P.symm _ _ _ hpq))
      · have := (hsub (a := (x.src, x.dst)) ⟨x.chord, hcr⟩).2
        unfold Crosses at this
        rcases hor with rfl | rfl <;> simp at this
    rcases sbtw_or_sbtw (ne_of_sbtw q₂).2.1 (ne_of_sbtw hz).1.symm hzd with h | h
    · -- beyond the side from `dst` to the apex
      have hlt : (P.crossingSet x.next z).ncard < n := by
        rw [← hn, crossingSet, x.apex_next]
        refine step (P.symm _ _ _ x.rev.isTriangle.2.2.1) (fun q hq => ?_) (Or.inl rfl)
        rcases crosses_iff_sbtw.1 hq with ⟨-, h₂⟩ | ⟨-, h₂⟩
        · exact crosses_of_sbtw q₁ (sbtw_trans_left hz h₂)
        · exact absurd h₂ (sbtw_asymm (sbtw_trans_right q₁ (sbtw_cyclic_right hz)))
      exact next x hz h (ih _ hlt x.next h rfl)
    · -- beyond the side from the apex to `src`
      rcases sbtw_or_sbtw (ne_of_sbtw q₂).2.2 hzd (ne_of_sbtw hz).2.1 with h' | h'
      swap
      · exact absurd (sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left h)
          (sbtw_cyclic_left h'))) (sbtw_asymm hz)
      have hlt : (P.crossingSet x.next.next z).ncard < n := by
        rw [← hn, crossingSet, show x.next.next.apex = x.dst from x.next.apex_next]
        refine step x.rev.isTriangle.2.2.2 (fun q hq => ?_) (Or.inr rfl)
        rcases crosses_iff_sbtw.1 hq with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
        · exact absurd (sbtw_cyclic_left (sbtw_trans_right hz (sbtw_cyclic_right q₁)))
            (sbtw_asymm h₁)
        · exact crosses_of_sbtw q₁ (sbtw_trans_right h₁ hz)
      exact next_next x hz h' (ih _ hlt x.next.next (by rw [x.next_next_eq]; exact h') rfl)

end Canon.Farey.Triangulation
