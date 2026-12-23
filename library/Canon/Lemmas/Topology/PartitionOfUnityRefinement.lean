import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Countable refinement of a partition of unity

Let `ρ` be a partition of unity on a space `B`, indexed by an arbitrary type.  Following Dold,
the cover of `B` by the supports of the functions of `ρ` is refined by a countable cover
`W 0, W 1, …` in which each `W n` is a disjoint union of open sets, each of them inside the
support of one function of `ρ`, and which carries a locally finite sequence of non-negative
functions with closed supports inside the sets `W n` that do not vanish simultaneously.  A bundle
that is trivial over the supports of the functions of `ρ` is therefore trivial over each `W n`.

For a finite set `S` of indices, `ρ.dominance S` is positive exactly where every function with
index in `S` exceeds the sum of the functions with index outside `S`.  Two sets of indices of the
same cardinality dominate at disjoint sets of points, and `W n` is where some set of `n + 1`
indices dominates.

## Main results

* `PartitionOfUnity.exists_seq_refinement`: the countable refinement.
-/

open Set Function Topology

namespace PartitionOfUnity

variable {ι B : Type*} [TopologicalSpace B] (ρ : PartitionOfUnity ι B)

/-- The dominance of a finite set `S` of indices at a point `x`: the product over `i ∈ S` of the
positive parts of `ρ i x + ∑ k ∈ S, ρ k x - 1`, the excess of `ρ i x` over the sum of the functions
with index outside `S`. -/
noncomputable def dominance (S : Finset ι) (x : B) : ℝ :=
  ∏ i ∈ S, max 0 (ρ i x + ∑ k ∈ S, ρ k x - 1)

/-- The dominance `ρ.dominance S` of a finite set `S` of indices is a continuous function. -/
theorem continuous_dominance (S : Finset ι) : Continuous (ρ.dominance S) :=
  continuous_finsetProd _ fun i _ => continuous_const.max
    (((ρ i).continuous.add (continuous_finsetSum _ fun k _ => (ρ k).continuous)).sub
      continuous_const)

/-- The dominance `ρ.dominance S x` is nonnegative. -/
theorem dominance_nonneg (S : Finset ι) (x : B) : 0 ≤ ρ.dominance S x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

/-- A finite partial sum of a partition of unity is at most `1`. -/
theorem finset_sum_le_one (T : Finset ι) (x : B) : ∑ k ∈ T, ρ k x ≤ 1 := by
  classical
  calc ∑ k ∈ T, ρ k x ≤ ∑ k ∈ T ∪ ρ.finsupport x, ρ k x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ => ρ.nonneg k x
    _ = 1 := ρ.sum_finsupport' (mem_univ x) Finset.subset_union_right

variable {ρ}

/-- Where the dominance of `S` does not vanish, `ρ i x + ∑ k ∈ S, ρ k x` exceeds `1` for every index
`i ∈ S`. -/
theorem one_lt_of_dominance_ne_zero {S : Finset ι} {x : B} (h : ρ.dominance S x ≠ 0) {i : ι}
    (hi : i ∈ S) : 1 < ρ i x + ∑ k ∈ S, ρ k x := by
  by_contra hle
  exact h (Finset.prod_eq_zero hi (max_eq_left (by linarith)))

/-- Where a set of indices dominates, its functions are positive. -/
theorem pos_of_dominance_ne_zero {S : Finset ι} {x : B} (h : ρ.dominance S x ≠ 0) {i : ι}
    (hi : i ∈ S) : 0 < ρ i x := by
  have h1 := one_lt_of_dominance_ne_zero h hi
  have h2 := ρ.finset_sum_le_one S x
  linarith

/-- Where a set of indices dominates, its functions exceed the functions with index outside
it. -/
theorem lt_of_dominance_ne_zero {S : Finset ι} {x : B} (h : ρ.dominance S x ≠ 0) {i j : ι}
    (hi : i ∈ S) (hj : j ∉ S) : ρ j x < ρ i x := by
  classical
  have h1 := one_lt_of_dominance_ne_zero h hi
  have h2 := ρ.finset_sum_le_one (insert j S) x
  rw [Finset.sum_insert hj] at h2
  linarith

/-- Two sets of indices of the same cardinality that dominate at one point are equal. -/
theorem eq_of_dominance_ne_zero {S S' : Finset ι} {x : B} (hc : S.card = S'.card)
    (h : ρ.dominance S x ≠ 0) (h' : ρ.dominance S' x ≠ 0) : S = S' := by
  by_contra hne
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub hc.symm.le)
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub hc.le).symm
  have h1 := lt_of_dominance_ne_zero h hi hj'
  have h2 := lt_of_dominance_ne_zero h' hj hi'
  linarith

variable (ρ)

/-- At every point the set of the indices of the functions that do not vanish there
dominates. -/
theorem dominance_finsupport_pos (x : B) : 0 < ρ.dominance (ρ.finsupport x) x := by
  refine Finset.prod_pos fun i hi => lt_max_of_lt_right ?_
  rw [ρ.sum_finsupport (mem_univ x)]
  have h1 : ρ i x ≠ 0 := (ρ.mem_finsupport x).1 hi
  have h2 := ρ.nonneg i x
  have h3 : 0 < ρ i x := lt_of_le_of_ne h2 (Ne.symm h1)
  linarith

/-- At every point `x` some function of the partition of unity does not vanish: `ρ.finsupport x` is
nonempty. -/
theorem finsupport_nonempty (x : B) : (ρ.finsupport x).Nonempty := by
  refine Finset.nonempty_of_sum_ne_zero (f := fun i => ρ i x) ?_
  rw [ρ.sum_finsupport (mem_univ x)]
  exact one_ne_zero

/-- The supports of the dominances `ρ.dominance S` of the finite sets `S` of indices are a locally
finite family. -/
theorem locallyFinite_dominance : LocallyFinite fun S : Finset ι => support (ρ.dominance S) := by
  classical
  intro x
  obtain ⟨t, ht, hfin⟩ := ρ.locallyFinite x
  refine ⟨t, ht, (hfin.toFinset.powerset.finite_toSet).subset ?_⟩
  rintro S ⟨y, hy, hyt⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun i hi => ?_)
  exact hfin.mem_toFinset.2 ⟨y, (pos_of_dominance_ne_zero hy hi).ne', hyt⟩

/-- The weight of the sets of `n + 1` indices at a point: the dominance of the set of `n + 1`
indices that dominates there, and `0` when there is none. -/
noncomputable def cardWeight (n : ℕ) (x : B) : ℝ :=
  ∑ᶠ (S : Finset ι) (_ : S.card = n + 1), ρ.dominance S x

/-- The weight `ρ.cardWeight n` is a continuous function. -/
theorem continuous_cardWeight (n : ℕ) : Continuous (ρ.cardWeight n) :=
  continuous_finsum_cond (fun S _ => ρ.continuous_dominance S) ρ.locallyFinite_dominance

/-- The weight `ρ.cardWeight n x` is nonnegative. -/
theorem cardWeight_nonneg (n : ℕ) (x : B) : 0 ≤ ρ.cardWeight n x :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => ρ.dominance_nonneg _ x

variable {ρ}

/-- Where the dominance of a set `S` of `n + 1` indices does not vanish, the weight `ρ.cardWeight n`
is the dominance of `S`. -/
theorem cardWeight_eq {n : ℕ} {S : Finset ι} {x : B} (hS : S.card = n + 1)
    (h : ρ.dominance S x ≠ 0) : ρ.cardWeight n x = ρ.dominance S x := by
  unfold cardWeight
  rw [finsum_eq_single _ S, finsum_eq_if, if_pos hS]
  intro S' hS'
  rw [finsum_eq_if]
  split_ifs with hc
  · by_contra h'
    exact hS' (eq_of_dominance_ne_zero (hc.trans hS.symm) h' h)
  · rfl

/-- Where the weight `ρ.cardWeight n` does not vanish, the dominance of some set of `n + 1` indices
does not vanish. -/
theorem exists_of_cardWeight_ne_zero {n : ℕ} {x : B} (h : ρ.cardWeight n x ≠ 0) :
    ∃ S : Finset ι, S.card = n + 1 ∧ ρ.dominance S x ≠ 0 := by
  by_contra hno
  refine h (finsum_eq_zero_of_forall_eq_zero fun S => ?_)
  rw [finsum_eq_if]
  split_ifs with hc
  · by_contra hS
    exact hno ⟨S, hc, hS⟩
  · rfl

variable (ρ)

/-- Near every point, the weights of the sets of `n + 1` indices vanish for all large `n`. -/
theorem exists_nhds_cardWeight_eq_zero (x : B) :
    ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ V, ρ.cardWeight n y = 0 := by
  classical
  obtain ⟨t, ht, hfin⟩ := ρ.locallyFinite x
  refine ⟨t, ht, hfin.toFinset.card, fun n hn y hy => ?_⟩
  by_contra hne
  obtain ⟨S, hS, hSy⟩ := exists_of_cardWeight_ne_zero hne
  have hsub : S ⊆ hfin.toFinset := fun i hi =>
    hfin.mem_toFinset.2 ⟨y, (pos_of_dominance_ne_zero hSy hi).ne', hy⟩
  have := Finset.card_le_card hsub
  omega

/-- The supports of the weights `ρ.cardWeight n` are a locally finite family. -/
theorem locallyFinite_cardWeight : LocallyFinite fun n : ℕ => support (ρ.cardWeight n) := by
  intro x
  obtain ⟨V, hV, N, hN⟩ := ρ.exists_nhds_cardWeight_eq_zero x
  refine ⟨V, hV, (finite_lt_nat N).subset ?_⟩
  rintro n ⟨y, hy, hyV⟩
  by_contra hn
  exact hy (hN n (not_lt.1 hn) y hyV)

/-- The sum of the weights of all the finite sets of indices. -/
noncomputable def totalWeight (x : B) : ℝ :=
  ∑ᶠ n : ℕ, ρ.cardWeight n x

/-- The total weight `ρ.totalWeight` is a continuous function. -/
theorem continuous_totalWeight : Continuous ρ.totalWeight :=
  continuous_finsum ρ.continuous_cardWeight ρ.locallyFinite_cardWeight

/-- At every point `x` only finitely many of the weights `ρ.cardWeight n x` are not zero. -/
theorem finite_support_cardWeight (x : B) : (support fun n : ℕ => ρ.cardWeight n x).Finite :=
  ρ.locallyFinite_cardWeight.point_finite x

/-- The total weight `ρ.totalWeight x` is positive at every point `x`. -/
theorem totalWeight_pos (x : B) : 0 < ρ.totalWeight x := by
  obtain ⟨n, hn⟩ : ∃ n, (ρ.finsupport x).card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 (ρ.finsupport_nonempty x)).ne'
  refine finsum_pos (fun n => ρ.cardWeight_nonneg n x) ⟨n, ?_⟩ (ρ.finite_support_cardWeight x)
  rw [cardWeight_eq hn (ρ.dominance_finsupport_pos x).ne']
  exact ρ.dominance_finsupport_pos x

/-- **Dold's countable refinement** of a partition of unity `ρ`.  There are a sequence of open
sets `W n`, a locally finite sequence of non-negative continuous functions `r n` with closed
supports inside the sets `W n` that do not vanish simultaneously, and on each `W n` a locally
constant choice `j n` of an index of `ρ` whose function does not vanish at the point. -/
theorem exists_seq_refinement :
    ∃ (r : ℕ → C(B, ℝ)) (W : ℕ → Set B) (j : ℕ → B → ι),
      (∀ n x, 0 ≤ r n x) ∧ (∀ x, ∃ n, r n x ≠ 0) ∧
      (∀ x, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ n, N ≤ n → ∀ y ∈ V, r n y = 0) ∧
      (∀ n, IsOpen (W n)) ∧ (∀ n, tsupport (r n) ⊆ W n) ∧
      ∀ n, ∀ x ∈ W n, ρ (j n x) x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, j n y = j n x := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
    exact ⟨fun _ => 0, fun _ => ∅, fun _ x => (hB.false x).elim, fun _ x => (hB.false x).elim,
      fun x => (hB.false x).elim, fun x => (hB.false x).elim, fun _ => isOpen_empty,
      fun _ x _ => (hB.false x).elim, fun _ x => (hB.false x).elim⟩
  | inr hB =>
    obtain ⟨x₀⟩ := hB
    have hι : Nonempty ι := (ρ.exists_pos (mem_univ x₀)).nonempty
    let pick : Finset ι → ι := fun S => if h : S.Nonempty then h.choose else Classical.arbitrary ι
    have hpick : ∀ S : Finset ι, S.Nonempty → pick S ∈ S := fun S h => by
      change (if h : S.Nonempty then h.choose else Classical.arbitrary ι) ∈ S
      rw [dif_pos h]
      exact h.choose_spec
    let sel : ℕ → B → Finset ι := fun n x =>
      if h : ∃ S : Finset ι, S.card = n + 1 ∧ ρ.dominance S x ≠ 0 then h.choose else ∅
    have hsel : ∀ n x (S : Finset ι), S.card = n + 1 → ρ.dominance S x ≠ 0 → sel n x = S := by
      intro n x S hS hSx
      have h : ∃ S : Finset ι, S.card = n + 1 ∧ ρ.dominance S x ≠ 0 := ⟨S, hS, hSx⟩
      change (if h : ∃ S : Finset ι, S.card = n + 1 ∧ ρ.dominance S x ≠ 0 then h.choose else ∅) = S
      rw [dif_pos h]
      exact eq_of_dominance_ne_zero (h.choose_spec.1.trans hS.symm) h.choose_spec.2 hSx
    let r : ℕ → C(B, ℝ) := fun n =>
      ⟨fun x => max 0 (ρ.cardWeight n x - ρ.totalWeight x * (1 / 2) ^ (n + 2)),
        continuous_const.max ((ρ.continuous_cardWeight n).sub
          (ρ.continuous_totalWeight.mul continuous_const))⟩
    have hr : ∀ n x, r n x = max 0 (ρ.cardWeight n x - ρ.totalWeight x * (1 / 2) ^ (n + 2)) :=
      fun _ _ => rfl
    refine ⟨r, fun n => {x | ρ.cardWeight n x ≠ 0}, fun n x => pick (sel n x),
      fun n x => le_max_left _ _, fun x => ?_, fun x => ?_, fun n => ?_, fun n => ?_,
      fun n x hx => ?_⟩
    · by_contra hno
      have hle : ∀ n, ρ.cardWeight n x ≤ ρ.totalWeight x * (1 / 2) ^ (n + 2) := fun n => by
        have h0 : r n x = 0 := by
          by_contra h0
          exact hno ⟨n, h0⟩
        rw [hr] at h0
        by_contra hlt
        have h1 : 0 < ρ.cardWeight n x - ρ.totalWeight x * (1 / 2) ^ (n + 2) := by linarith
        rw [max_eq_right h1.le] at h0
        linarith
      obtain ⟨N, hN⟩ := (ρ.finite_support_cardWeight x).bddAbove
      have hsub : (support fun n : ℕ => ρ.cardWeight n x) ⊆ ↑(Finset.range (N + 1)) :=
        fun n hn => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hN hn)))
      have hpos := ρ.totalWeight_pos x
      have hsum : ρ.totalWeight x = ∑ n ∈ Finset.range (N + 1), ρ.cardWeight n x :=
        finsum_eq_sum_of_support_subset _ hsub
      have hgeo := sum_geometric_two_le (N + 1)
      have hbound : ∑ n ∈ Finset.range (N + 1), ρ.cardWeight n x ≤
          ρ.totalWeight x * (1 / 4) * ∑ n ∈ Finset.range (N + 1), (1 / (2 : ℝ)) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => (hle n).trans (le_of_eq ?_)
        ring
      nlinarith
    · obtain ⟨V, hV, N, hN⟩ := ρ.exists_nhds_cardWeight_eq_zero x
      refine ⟨V, hV, N, fun n hn y hy => ?_⟩
      rw [hr, hN n hn y hy]
      have h1 : 0 ≤ ρ.totalWeight y * (1 / 2) ^ (n + 2) :=
        mul_nonneg (ρ.totalWeight_pos y).le (by positivity)
      exact max_eq_left (by linarith)
    · exact (ρ.continuous_cardWeight n).isOpen_preimage _ isOpen_ne
    · have hcl : IsClosed {x | ρ.totalWeight x * (1 / 2) ^ (n + 2) ≤ ρ.cardWeight n x} :=
        isClosed_le (ρ.continuous_totalWeight.mul continuous_const) (ρ.continuous_cardWeight n)
      have hsub : support (r n) ⊆ {x | ρ.totalWeight x * (1 / 2) ^ (n + 2) ≤ ρ.cardWeight n x} := by
        intro x hx
        by_contra hlt
        have hlt' : ρ.cardWeight n x < ρ.totalWeight x * (1 / 2) ^ (n + 2) := not_le.1 hlt
        refine hx ?_
        rw [hr]
        exact max_eq_left (by linarith)
      intro x hx
      have h1 : ρ.totalWeight x * (1 / 2) ^ (n + 2) ≤ ρ.cardWeight n x :=
        closure_minimal hsub hcl hx
      have h2 : 0 < ρ.totalWeight x * (1 / 2) ^ (n + 2) :=
        mul_pos (ρ.totalWeight_pos x) (by positivity)
      exact (h2.trans_le h1).ne'
    · obtain ⟨S, hS, hSx⟩ := exists_of_cardWeight_ne_zero hx
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      refine ⟨?_, ?_⟩
      · change ρ (pick (sel n x)) x ≠ 0
        rw [hsel n x S hS hSx]
        exact (pos_of_dominance_ne_zero hSx (hpick S hne)).ne'
      · have hopen : IsOpen {y | ρ.dominance S y ≠ 0} :=
          (ρ.continuous_dominance S).isOpen_preimage _ isOpen_ne
        filter_upwards [hopen.mem_nhds hSx] with y hy
        rw [hsel n y S hS hy, hsel n x S hS hSx]

end PartitionOfUnity
