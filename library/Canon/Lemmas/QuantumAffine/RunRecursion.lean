import Canon.Lemmas.QuantumAffine.AlgorithmMonomialOrder

/-!
# The runs of the algorithm in the sources

Frenkel and Mukhin expand the monomials along a total order of the weights. Hernandez and Leclerc
define the coefficients by a recursion, in which a monomial receives from every higher one. Both are
compared with the runs along an order of the monomials.

## Main results

* `QuantumGroup.QuantumAffine.reachesAlong_iff_algorithmReaches`: the runs along a total order of
  the weights.
* `QuantumGroup.QuantumAffine.ReachesAlong.recursion`: the recursion for the coefficients.

## See more

* E. Frenkel, E. Mukhin, *Combinatorics of q-characters of finite-dimensional representations of
  quantum affine algebras*, section 5.5.
* D. Hernandez, B. Leclerc, *Cluster algebras and quantum affine algebras*, p. 18.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine (monomialWeight)
open _root_.QuantumAffine.Algorithm (State)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {top : I × ℂˣ →₀ ℤ} {S : State I} {k : ℕ}

/-- Along a total order of the weights, read on monomials through their weights, exactly those
monomials may be expanded next that may in the algorithm of Frenkel and Mukhin. -/
theorem canExpandAlong_iff_canExpand {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    {m : I × ℂˣ →₀ ℤ} :
    CanExpandAlong (fun n n' => r (monomialWeight n) (monomialWeight n')) S m ↔ CanExpand C r S m :=
  (and_iff_right hr).symm

/-- **The runs of Frenkel and Mukhin** are the runs along a total order of the weights. -/
theorem reachesAlong_iff_algorithmReaches {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r) :
    ReachesAlong C q (fun n n' => r (monomialWeight n) (monomialWeight n')) top S k ↔
      AlgorithmReaches C q r top S k := by
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | step _ hm hE ih => exact ih.step ((canExpandAlong_iff_canExpand hr).1 hm) hE
  · induction h with
    | start => exact .start
    | step _ hm hE ih => exact ih.step ((canExpandAlong_iff_canExpand hr).2 hm) hE

open Classical in
/-- **The recursion of Hernandez and Leclerc.** A run along the order of the monomials that is
finished has found the coefficients `s n` with `s top = 1` and `s n = max σ i n` for the other
monomials, where `σ i top = 0`, and `σ i n` is the sum over the other `i`-dominant monomials `m` of
`s m - σ i m` times the coefficient of `n` in the expansion of `m` at `i`. -/
theorem ReachesAlong.recursion (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) (hf : S.IsFinished)
    {L : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ}
    (hL : ∀ i m, IsDominantAt i m → IsSl2Expansion C q i m (L i m)) :
    ∃ σ : I → (I × ℂˣ →₀ ℤ) → ℕ, S.s top = 1 ∧ (∀ i, σ i top = 0) ∧
      (∀ n ≠ top, S.s n = Finset.univ.sup fun i => σ i n) ∧
      ∀ i n, σ i n = ∑ m ∈ S.s.support with m ≠ n ∧ IsDominantAt i m,
        (S.s m - σ i m) * L i m n := by
  obtain ⟨p, hp⟩ := h.exists_runInvariant hC hq
  have := isStrictOrder_isAProductBelow hC hq
  have hd : S.done = S.s.support := by
    ext m
    exact ⟨fun hm => Finsupp.mem_support_iff.2 (S.done_occurs m hm), fun hm =>
      hf m (Finsupp.mem_support_iff.1 hm)⟩
  -- a monomial that receives something is below an expanded one
  have habove : ∀ i n, p i n ≠ 0 → ∃ m ∈ S.done, IsAProductBelow C q n m := fun i n hn => by
    obtain ⟨m, hm, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.received i n ▸ hn)
    exact ⟨m, Finset.mem_of_mem_erase hm, hp.lower n m (Finset.mem_of_mem_erase hm)
      (Finset.ne_of_mem_erase hm).symm i h0⟩
  -- so the first monomial receives nothing
  have htop : ∀ i, p i top = 0 := fun i => by
    by_contra h0
    obtain ⟨m₀, hm₀, h1⟩ := habove i top h0
    obtain ⟨⟨m, hm⟩, -, hmax⟩ := ((S.done.filter (IsAProductBelow C q top)).wellFoundedOn
      (r := Function.swap (IsAProductBelow C q))).has_min Set.univ
        ⟨⟨m₀, Finset.mem_filter.2 ⟨hm₀, h1⟩⟩, trivial⟩
    obtain ⟨hm, h2⟩ := Finset.mem_filter.1 hm
    have h3 := S.done_occurs m hm
    rw [hp.coeff, if_neg h2.1.symm, Nat.zero_max] at h3
    obtain ⟨j, -, h4⟩ : ∃ j ∈ Finset.univ, p j m ≠ 0 := by
      by_contra! h
      exact h3 (Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => (h j hj).le))
    obtain ⟨m', hm', h5⟩ := habove j m h4
    exact hmax ⟨m', Finset.mem_filter.2 ⟨hm', h2.trans hC hq h5⟩⟩ trivial h5
  refine ⟨p, ?_, htop, fun n hn => ?_, fun i n => ?_⟩
  · rw [hp.coeff, if_pos rfl]
    simp [htop]
  · rw [hp.coeff, if_neg hn, Nat.zero_max]
  · rw [hp.received, hd, ← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : IsDominantAt i m
    · simp only [hm, and_true, eq_chosenExpansion hq i m _ (hL i m hm)]
    · have h0 : chosenExpansion C q i m = 0 := dif_neg fun ⟨_, h⟩ => hm h.1
      simp [hm, h0]

end QuantumGroup.QuantumAffine
