import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketSeries

/-!
# The order at which bracketed series reach degree `n`

A circle left by `ι_n` has `2n` points and one more for each of its brackets, so an alternating
sum with `v` brackets on `k` circles needs `v + 2nk` ends of chords. Hence `ι_n` reads a series
with `2n` brackets at the one order `n + nk`.

## Main results

* `Canon.FiniteType.LMO.iotaChord_eq_zero_of_lt`.
* `Canon.FiniteType.LMO.iotaSeries_eq_mk_of_mem_bracketSpan`.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open ChordWord BracketWord

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k d v : ℕ}

/-- A sum of fewer chords than its brackets and the circles ask for is sent to zero. -/
theorem iotaChord_eq_zero_of_lt (h : 2 * d < v + 2 * n * k)
    {x : FramedChordSpace R (Skeleton.circles k) d}
    (hx : x ∈ bracketSpan R (Skeleton.circles k) v d) : iotaChord R n k d x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    by_cases hc : ∀ a, ∑ c, (expand (fun _ => false) (L c)).count a = 2
    swap
    · rw [bracketSum, map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [classOf, dif_neg fun h' => hc fun a => Eq.trans (Finset.sum_congr rfl fun c _ =>
        (perm_expand _ s (L c)).count_eq a) (h'.2 a)]
      simp
    obtain ⟨c, hlt⟩ : ∃ c : Fin k, (expand (fun _ => false) (L (.inl c))).length <
        2 * n + (names (L (.inl c))).length := by
      by_contra hall
      push Not at hall
      have h1 : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : Fin k → List α),
          ∑ a, ∑ i, (f i).count a = ∑ i, (f i).length := fun f => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          simpa using Multiset.sum_count_eq_card (s := Finset.univ) (m := Multiset.ofList (f i))
            (by simp)
      have hpts : ∑ i : Fin k, (expand (fun _ => false) (L (.inl i))).length = 2 * d := by
        rw [← h1 fun i => expand (fun _ => false) (L (.inl i))]
        rw [Finset.sum_congr rfl (g := fun _ => 2) fun a _ => by
          have h' := hc a
          rw [Fintype.sum_sum_type] at h'
          simpa using h']
        simp [mul_comm]
      have hbr : ∑ i : Fin k, (names (L (.inl i))).length = v := by
        rw [← h1 fun i => names (L (.inl i))]
        rw [Finset.sum_congr rfl (g := fun _ => 1) fun b _ => by
          have h' := hL b
          rw [Fintype.sum_sum_type] at h'
          simpa using h']
        simp
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hall i
      rw [Finset.sum_add_distrib, hpts, hbr] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      rw [mul_comm k] at hsum
      omega
    exact iotaChord_bracketSum_eq_zero_of_lt hL hlt
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- A series with `2n` brackets on `k` circles is read at the order `n + nk` alone. -/
theorem iotaSeries_eq_mk_of_mem_bracketSpan
    (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d)
    (hJ : ∀ d, J d ∈ bracketSpan R (Skeleton.circles k) (2 * n) d) :
    iotaSeries n J =
      Ideal.Quotient.mk (degreeGTIdeal R n) (iotaChord R n k (n + n * k) (J (n + n * k))) := by
  rw [iotaSeries, Finset.sum_range_succ,
    Finset.sum_eq_zero fun d hd => iotaChord_eq_zero_of_lt (v := 2 * n) ?_ (hJ d), zero_add]
  rw [Finset.mem_range] at hd
  rw [mul_assoc]
  omega

end Canon.FiniteType.LMO
