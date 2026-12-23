import Canon.Other.Proofs.Lemmas.Knot.ClassCount
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Adequacy read off the first order part of a state sum

The state sum with weights `1` and `ε`, `ε² = 0`, in the variable `X` of a circle knows the
circles of an extreme state and of its neighbours. It is `X^s + ε C X^(s-1)` exactly when that
state is adequate with `s` circles and there are `C` crossings.

## Main results

* `Canon.UnorientedDiagram.isAAdequate_of_smoothingSum`
* `Canon.UnorientedDiagram.isBAdequate_of_smoothingSum`
-/

open Finset Polynomial DualNumber

namespace Canon

/-- The sum of the values at the singletons is the first order part of a sum over sets. -/
theorem sum_eps_pow_card_mul {ι R : Type*} [Fintype ι] [CommRing R]
    (g : Finset ι → R) :
    ∑ B : Finset ι, (ε : R[ε]) ^ B.card * algebraMap R R[ε] (g B) =
      algebraMap R R[ε] (g ∅) + ε * algebraMap R R[ε] (∑ c, g {c}) := by
  classical
  have hzero : ∀ B : Finset ι, 2 ≤ B.card → (ε : R[ε]) ^ B.card = 0 := fun B hB => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hB
    rw [hk, pow_add, pow_two, eps_mul_eps, zero_mul]
  rw [← sum_filter_add_sum_filter_not univ (fun B : Finset ι => B.card < 2),
    sum_eq_zero (s := univ.filter fun B : Finset ι => ¬B.card < 2) fun B hB => by
      rw [hzero B (not_lt.1 (mem_filter.1 hB).2), zero_mul],
    add_zero,
    show (univ.filter fun B : Finset ι => B.card < 2) = insert ∅ (univ.image fun c => {c}) by
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact .inl (card_eq_zero.1 (Nat.lt_one_iff.1 h))
        · obtain ⟨c, rfl⟩ := card_eq_one.1 h
          exact .inr ⟨c, rfl⟩
      · rintro (rfl | ⟨c, rfl⟩) <;> simp,
    sum_insert (by simp), sum_image (fun x _ y _ h => singleton_injective h), map_sum, mul_sum]
  simp

/-- If the exponents of a sum of `X ^ e c` are those of `C X ^ k`, all of them are `k`. -/
theorem forall_eq_and_card_of_sum_X_pow {ι : Type*} [Fintype ι] {e : ι → ℕ} {k : ℕ} {C : ℤ}
    (h : ∑ c, (X : ℤ[X]) ^ e c = Polynomial.C C * X ^ k) :
    (∀ c, e c = k) ∧ (Fintype.card ι : ℤ) = C := by
  have hall : ∀ c, e c = k := fun c => by
    by_contra hne
    have hc := congrArg (fun p : ℤ[X] => p.coeff (e c)) h
    simp only [finsetSum_coeff, coeff_X_pow, coeff_C_mul, if_neg hne, mul_zero, sum_boole,
      Nat.cast_eq_zero, card_eq_zero] at hc
    exact (eq_empty_iff_forall_notMem.1 hc) c (mem_filter.2 ⟨mem_univ _, rfl⟩)
  refine ⟨hall, ?_⟩
  have hc := congrArg (fun p : ℤ[X] => p.coeff k) h
  simpa [hall, coeff_X_pow] using hc

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- The state sum is the same for two codes of one diagram. -/
theorem IsIso.smoothingSum_eq {R : Type*} [CommRing R] (a b d : R) (h : D.IsIso D') :
    D.smoothingSum a b d = D'.smoothingSum a b d := by
  obtain ⟨e, he⟩ := h.exists_stateCircles_eq
  exact Fintype.sum_equiv e.finsetCongr _ _ fun B => by simp [he, h.numCrossings_eq]

/-- If every state next to `B` has fewer circles than `B`, the two arcs at each crossing of `B`
lie on different circles. -/
theorem not_stateSetoid_of_stateCircles_lt {B B' : Finset (Fin D.numCrossings)}
    {c : Fin D.numCrossings} (h : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ B'))
    (hlt : D.stateCircles B' < D.stateCircles B) : ¬D.stateSetoid B (c, 0) (c, 2) := by
  intro hr
  refine hlt.not_ge ?_
  rw [stateCircles_eq, stateCircles_eq]
  refine Nat.add_le_add_right (Setoid.card_quotient_le_of_le_o (Setoid.eqvGen_le ?_)) _
  have hp : ∀ s, D.stateSetoid B (c, s) (D.smoothPartner B (c, s)) :=
    fun s => .rel _ _ (Or.inr rfl)
  have hall : ∀ s, D.stateSetoid B (c, 0) (c, s) := by
    intro s
    by_cases hcB : c ∈ B
    · have h03 : D.stateSetoid B (c, 0) (c, 3) := by simpa [smoothPartner, hcB] using hp 0
      have h21 : D.stateSetoid B (c, 2) (c, 1) := by simpa [smoothPartner, hcB] using hp 2
      fin_cases s
      exacts [.refl _, .trans _ _ _ hr h21, hr, h03]
    · have h01 : D.stateSetoid B (c, 0) (c, 1) := by simpa [smoothPartner, hcB] using hp 0
      have h23 : D.stateSetoid B (c, 2) (c, 3) := by simpa [smoothPartner, hcB] using hp 2
      fin_cases s
      exacts [.refl _, h01, hr, .trans _ _ _ hr h23]
  rintro ⟨d, s⟩ y (rfl | rfl)
  · exact .rel _ _ (Or.inl rfl)
  · by_cases hd : d = c
    · subst hd
      exact .trans _ _ _ (.symm _ _ (hall s)) (hall _)
    · rw [← D.smoothPartner_of_iff (B := B) (x := (d, s)) (h d hd)]
      exact .rel _ _ (Or.inr rfl)

/-- The first order part of the state sum at the all-`A` state. -/
theorem smoothingSum_one_eps (D : UnorientedDiagram) :
    D.smoothingSum 1 ε (algebraMap ℤ[X] ℤ[X][ε] X) =
      algebraMap ℤ[X] ℤ[X][ε] (X ^ D.stateCircles ∅) +
        ε * algebraMap ℤ[X] ℤ[X][ε] (∑ c, X ^ D.stateCircles {c}) := by
  rw [← sum_eps_pow_card_mul fun B => X ^ D.stateCircles B, smoothingSum]
  simp only [one_pow, one_mul, map_pow]

/-- The first order part of the state sum at the all-`B` state. -/
theorem smoothingSum_eps_one (D : UnorientedDiagram) :
    D.smoothingSum ε 1 (algebraMap ℤ[X] ℤ[X][ε] X) =
      algebraMap ℤ[X] ℤ[X][ε] (X ^ D.stateCircles univ) +
        ε * algebraMap ℤ[X] ℤ[X][ε] (∑ c, X ^ D.stateCircles {c}ᶜ) := by
  have h := sum_eps_pow_card_mul fun B : Finset (Fin D.numCrossings) =>
    (X : ℤ[X]) ^ D.stateCircles Bᶜ
  rw [compl_empty] at h
  rw [← h, smoothingSum]
  refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun B => ?_
  simp [card_compl, map_pow]

/-- A state sum `X^s + ε C X^(s-1)` at the all-`A` state gives `A`-adequacy with `s` circles and
`C` crossings. -/
theorem isAAdequate_of_smoothingSum {s : ℕ} {C : ℤ}
    (h : D.smoothingSum 1 ε (algebraMap ℤ[X] ℤ[X][ε] X) =
      algebraMap ℤ[X] ℤ[X][ε] (X ^ s) +
        ε * algebraMap ℤ[X] ℤ[X][ε] (Polynomial.C C * X ^ (s - 1))) :
    D.IsAAdequate ∧ D.stateCircles ∅ = s ∧ (D.numCrossings : ℤ) = C := by
  rw [smoothingSum_one_eps] at h
  have h0 := congrArg TrivSqZeroExt.fst h
  have h1 := congrArg TrivSqZeroExt.snd h
  simp [TrivSqZeroExt.algebraMap_eq_inl, -map_sum, -eq_intCast] at h0 h1
  replace h0 := by simpa using congrArg natDegree h0
  obtain ⟨hall, hC⟩ := forall_eq_and_card_of_sum_X_pow h1
  rw [Fintype.card_fin] at hC
  refine ⟨fun c hc => ?_, h0, hC⟩
  have hlt : D.stateCircles {c} < D.stateCircles ∅ := by
    have := hall c
    have : 1 ≤ D.stateCircles ∅ := D.one_le_stateCircles (.inl (by have := c.pos; omega)) ∅
    omega
  exact not_stateSetoid_of_stateCircles_lt (fun d hd => by simp [hd]) hlt
    ((mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective).1 hc)

/-- A state sum `X^s + ε C X^(s-1)` at the all-`B` state gives `B`-adequacy with `s` circles and
`C` crossings. -/
theorem isBAdequate_of_smoothingSum {s : ℕ} {C : ℤ}
    (h : D.smoothingSum ε 1 (algebraMap ℤ[X] ℤ[X][ε] X) =
      algebraMap ℤ[X] ℤ[X][ε] (X ^ s) +
        ε * algebraMap ℤ[X] ℤ[X][ε] (Polynomial.C C * X ^ (s - 1))) :
    D.IsBAdequate ∧ D.stateCircles univ = s ∧ (D.numCrossings : ℤ) = C := by
  rw [smoothingSum_eps_one] at h
  have h0 := congrArg TrivSqZeroExt.fst h
  have h1 := congrArg TrivSqZeroExt.snd h
  simp [TrivSqZeroExt.algebraMap_eq_inl, -map_sum, -eq_intCast] at h0 h1
  replace h0 := by simpa using congrArg natDegree h0
  obtain ⟨hall, hC⟩ := forall_eq_and_card_of_sum_X_pow h1
  rw [Fintype.card_fin] at hC
  refine ⟨fun c hc => ?_, h0, hC⟩
  have hlt : D.stateCircles {c}ᶜ < D.stateCircles univ := by
    have := hall c
    have : 1 ≤ D.stateCircles univ := D.one_le_stateCircles (.inl (by have := c.pos; omega)) univ
    omega
  exact not_stateSetoid_of_stateCircles_lt (fun d hd => by simp [hd]) hlt
    ((mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective).1 hc)

end UnorientedDiagram

end Canon
