/-
The generators of the nested pieces stay outside the rational derived series.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.RationalDerivedSeries

/-!
# The depth of nested pieces

The groups of the nested pieces give subgroups `H n, H (n - 1), …, H 0` of the group of the closed
manifold, each in the commutator subgroup of the one before, with chosen elements `μ k ∈ H k`, the
generators of first homology.  If one step never lets the chosen element fall too deep, the last
one lies outside the rational derived term of index `n + 1`.

## Main results

* `TopologicalFour.InfiniteRank.le_derivedSeries_of_nested`: how deep the pieces lie.
* `TopologicalFour.InfiniteRank.notMem_rationalDerivedSeries_of_nested`: the induction.
-/

namespace TopologicalFour.InfiniteRank

variable {G : Type*} [Group G] {n : ℕ} {H : ℕ → Subgroup G}

/-- Each of the nested subgroups lies one derived term deeper than the one before. -/
theorem le_derivedSeries_of_nested (h : ∀ k < n, H k ≤ ⁅H (k + 1), H (k + 1)⁆) :
    ∀ i ≤ n, H (n - i) ≤ derivedSeries G i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have he : n - i = n - (i + 1) + 1 := by omega
    have hn : H (n - (i + 1) + 1) ≤ derivedSeries G i := he ▸ ih (by omega)
    exact (h _ (by omega)).trans
      ((Subgroup.commutator_mono hn hn).trans (derivedSeries_succ G i).ge)

/-- **The induction.** If the first of the chosen elements is outside the first rational term and
every step keeps the element outside, the last one is outside the term of index `n + 1`. -/
theorem notMem_rationalDerivedSeries_of_nested (h : ∀ k < n, H k ≤ ⁅H (k + 1), H (k + 1)⁆)
    {μ : ℕ → G} (htop : μ n ∉ rationalDerivedSeries G 1)
    (hstep : ∀ i < n, H (n - i) ≤ derivedSeries G i →
      μ (n - i) ∉ rationalDerivedSeries G (i + 1) →
      μ (n - (i + 1)) ∉ rationalDerivedSeries G (i + 2)) :
    μ 0 ∉ rationalDerivedSeries G (n + 1) := by
  suffices hall : ∀ i ≤ n, μ (n - i) ∉ rationalDerivedSeries G (i + 1) by
    simpa using hall n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => by simpa using htop
  | succ i ih =>
    exact fun hi => hstep i (by omega) (le_derivedSeries_of_nested h i (by omega)) (ih (by omega))

end TopologicalFour.InfiniteRank
