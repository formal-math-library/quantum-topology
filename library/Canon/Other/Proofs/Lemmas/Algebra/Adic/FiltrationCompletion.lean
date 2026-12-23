import Canon.Other.Proofs.Lemmas.Algebra.Adic.Reindex
import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Canon.Other.Proofs.Lemmas.Algebra.Adic.FilteredCompletion

/-!
# Completions along filtrations

For additive subgroups `F k` of a module, divisible by high powers of `t` as `k` grows, the sums
`∑ f k` with `f k` in `F k` form the completion along them. With `F k` the multiples `c k • L` of
one subgroup this is the completion of `L` along `c`; other choices keep track of more than `L`.

## Main definitions

* `Canon.filtrationCompletion`: the completion.

## Main results

* `Canon.mem_filtrationCompletion_of_hasAdicSum`: sums of families.
* `Canon.mul_mem_filtrationCompletion`: products.
-/

namespace Canon

open Finset

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The sums `∑ f k` in the `t`-adic topology with every `f k` in `F k`. -/
def filtrationCompletion (t : R) (F : ℕ → AddSubgroup M) : AddSubgroup M where
  carrier := {x | ∃ f : ℕ → M, (∀ k, f k ∈ F k) ∧ HasAdicSum t f x}
  zero_mem' := ⟨0, fun k ↦ (F k).zero_mem, HasAdicSum.zero⟩
  add_mem' := by
    rintro x y ⟨f, hf, hx⟩ ⟨g, hg, hy⟩
    exact ⟨f + g, fun k ↦ (F k).add_mem (hf k) (hg k), hx.add hy⟩
  neg_mem' := by
    rintro x ⟨f, hf, hx⟩
    refine ⟨-f, fun k ↦ (F k).neg_mem (hf k), ?_⟩
    simpa [Pi.smul_def, Pi.neg_def] using hx.smul (-1)

variable {t : R} {F : ℕ → AddSubgroup M} {x : M}

/-- Each step of the filtration lies in the completion. -/
theorem mem_filtrationCompletion_of_mem {k : ℕ} (hx : x ∈ F k) :
    x ∈ filtrationCompletion t F := by
  refine ⟨Pi.single k x, fun j ↦ ?_, hasAdicSum_single k x⟩
  rcases eq_or_ne j k with rfl | hj
  · simpa using hx
  · simp [hj]

/-- A family with members in steps of indices tending to infinity sums into the completion. -/
theorem mem_filtrationCompletion_of_hasAdicSum {P : Type*} {m : P → ℕ}
    (hm : ∀ j, {p | m p ≤ j}.Finite) {f : P → M} (hf : ∀ p, f p ∈ F (m p))
    (hx : HasAdicSum t f x) : x ∈ filtrationCompletion t F := by
  classical
  have hfin : ∀ j, {p | m p = j}.Finite := fun j ↦
    (hm j).subset fun p (hp : m p = j) ↦ hp.le
  refine ⟨fun j ↦ ∑ p ∈ (hfin j).toFinset, f p, fun j ↦ (F j).sum_mem fun p hp ↦
    (show m p = j by simpa using hp) ▸ hf p, fun Q ↦ ?_⟩
  obtain ⟨s, hs⟩ := hx Q
  refine ⟨range (s.sup m + 1), fun S hS ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs (S.biUnion fun j ↦ (hfin j).toFinset) fun p hp ↦ mem_biUnion.2
    ⟨m p, hS (mem_range.2 (Nat.lt_succ_of_le (le_sup hp))), by simp⟩
  refine ⟨y, hy ▸ congrArg (x - ·) ?_⟩
  exact (sum_biUnion fun i _ j _ hij ↦ disjoint_left.2 fun p hi hj ↦
    hij ((show m p = i by simpa using hi).symm.trans (show m p = j by simpa using hj))).symm

/-- The completion along multiples of one subgroup lies in its completion along the scalars. -/
theorem filtrationCompletion_le_filteredCompletion {c : ℕ → R} {L : AddSubgroup M}
    (h : ∀ k, ∀ y ∈ F k, ∃ u ∈ L, y = c k • u) :
    filtrationCompletion t F ≤ filteredCompletion t c L := fun x ⟨f, hf, hx⟩ ↦ by
  choose u hu hfu using fun k ↦ h k _ (hf k)
  exact ⟨u, hu, by simpa only [← hfu] using hx⟩

/-- The members of the steps are divisible by powers of `t` that tend to infinity. -/
theorem isAdicNull_of_mem (hF : ∀ Q : ℕ, ∃ K, ∀ k, K ≤ k → ∀ y ∈ F k, ∃ z, y = t ^ Q • z)
    {f : ℕ → M} (hf : ∀ k, f k ∈ F k) : IsAdicNull t f := fun Q ↦ by
  obtain ⟨K, hK⟩ := hF Q
  exact (Set.finite_Iio K).subset fun k hk ↦
    lt_of_not_ge fun (h : K ≤ k) ↦ hk (hK k h _ (hf k))

/-- A linear map that takes each step into the completion along the later steps takes the completion
into the completion. -/
theorem map_mem_filtrationCompletion_of_forall
    (hF : ∀ Q : ℕ, ∃ K, ∀ k, K ≤ k → ∀ y ∈ F k, ∃ z, y = t ^ Q • z) {G : ℕ → AddSubgroup N}
    (hG : ∀ Q : ℕ, ∃ K, ∀ k, K ≤ k → ∀ y ∈ G k, ∃ z, y = t ^ Q • z) (g : M →ₗ[R] N)
    (hg : ∀ k, ∀ y ∈ F k, g y ∈ filtrationCompletion t fun j ↦ G (max k j))
    (hx : x ∈ filtrationCompletion t F) : g x ∈ filtrationCompletion t G := by
  obtain ⟨f, hf, hx⟩ := hx
  choose u hu hsum using fun k ↦ hg k _ (hf k)
  refine mem_filtrationCompletion_of_hasAdicSum (m := fun q : ℕ × ℕ ↦ max q.1 q.2)
    (fun j ↦ ((Set.finite_Iic j).prod (Set.finite_Iic j)).subset fun q hq ↦
      Set.mk_mem_prod (le_trans (le_max_left _ _) hq : q.1 ≤ j)
        (le_trans (le_max_right _ _) hq : q.2 ≤ j))
    (f := fun q ↦ u q.1 q.2) (fun q ↦ hu q.1 q.2)
    (HasAdicSum.of_rows hsum (fun Q ↦ ?_) (hx.map g))
  obtain ⟨K, hK⟩ := hF Q
  obtain ⟨K', hK'⟩ := hG Q
  refine ⟨range (max K K'), fun k hk ↦ ?_⟩
  have hk' : max K K' ≤ k := not_lt.1 fun h ↦ hk (mem_range.2 h)
  obtain ⟨z, hz⟩ := hK k (le_trans (le_max_left _ _) hk') _ (hf k)
  exact ⟨⟨g z, by rw [hz, map_smul]⟩, fun j ↦
    hK' _ ((le_trans (le_max_right _ _) hk').trans (le_max_left _ _)) _ (hu k j)⟩

/-- A linear map that takes each step into the step of the same index takes the completion into
the completion. -/
theorem map_mem_filtrationCompletion {G : ℕ → AddSubgroup N} (g : M →ₗ[R] N)
    (hg : ∀ k, ∀ y ∈ F k, g y ∈ G k) (hx : x ∈ filtrationCompletion t F) :
    g x ∈ filtrationCompletion t G :=
  let ⟨f, hf, hx⟩ := hx
  ⟨fun k ↦ g (f k), fun k ↦ hg k _ (hf k), hx.map g⟩

/-- The completion is closed under products when the step `max j k` receives the products of the
steps `j` and `k`. -/
theorem mul_mem_filtrationCompletion {A : Type*} [Ring A] [Algebra R A] {F : ℕ → AddSubgroup A}
    (hF : ∀ Q : ℕ, ∃ K, ∀ k, K ≤ k → ∀ y ∈ F k, ∃ z, y = t ^ Q • z)
    (hmul : ∀ j k, ∀ y ∈ F j, ∀ z ∈ F k, y * z ∈ F (max j k)) {x y : A}
    (hx : x ∈ filtrationCompletion t F) (hy : y ∈ filtrationCompletion t F) :
    x * y ∈ filtrationCompletion t F := by
  obtain ⟨f, hf, hx⟩ := hx
  obtain ⟨g, hg, hy⟩ := hy
  refine mem_filtrationCompletion_of_hasAdicSum (m := fun q : ℕ × ℕ ↦ max q.1 q.2)
    (fun j ↦ ((Set.finite_Iic j).prod (Set.finite_Iic j)).subset fun q hq ↦ ?_)
    (fun q ↦ hmul _ _ _ (hf q.1) _ (hg q.2))
    (hx.mul_prod hy (isAdicNull_of_mem hF hf) (isAdicNull_of_mem hF hg))
  exact Set.mk_mem_prod (le_trans (le_max_left _ _) hq : q.1 ≤ j)
    (le_trans (le_max_right _ _) hq : q.2 ≤ j)

end Canon
