/-
Finished graphs behind a chain: the length of the chain is fixed by the modulus.
-/
import Canon.Lemmas.SmallIndexSubfactors.NormBound
import Canon.Lemmas.SmallIndexSubfactors.Vines.ChainRatio
import Canon.Lemmas.Subfactor.Gap.ChainWeight

/-!
# Vines: finished graphs behind a chain of any length

Let a weighted graded graph with eigenvalue `d` be a chain of depths `0, …, n` followed by
finitely many further vertices, with edge counts `M` among them and `a` to the end of the chain,
independent of `n`. A left combination `y` with `y (d - M) = σ a` eliminates their weights and
leaves `σ * cheb d (n + 1) = (y · a) * cheb d n`. At `d = √5` this determines `n`: the graphs of
one such family have their modulus strictly increasing with `n`.

* `SmallIndexSubfactors.Vines.chain_relation`: the relation, for every `d`.
* `SmallIndexSubfactors.Vines.length_mem_chainZeros`: at `d = √5`, a decidable check of `y` and
  of a bound `N` confines `n` to an explicit list, which is empty when the family is excluded.
-/

open GapArithmetic Subfactor.Gap Finset

namespace SmallIndexSubfactors.Vines

variable {V ι : Type*} [Fintype ι] {G : WGraph V} {d : ℝ}

/-- **The relation between the last chain weight and the next value.** If the vertices of depth
above `n` are the `f i` and `y (d - M) = σ a` for their edge counts, then
`σ * cheb d (n + 1) = (y · a) * cheb d n`. -/
theorem chain_relation (h : G.IsGraded d) {n : ℕ} {c : ℕ → V} (hc : G.IsChainOf (n + 1) c)
    (f : ι ↪ V) (hrange : ∀ v, n < G.depth v ↔ v ∈ Set.range f) (a : ι → ℕ) (M : ι → ι → ℕ)
    (ha : ∀ i, nearAdj G (c n) (f i) = a i) (hM : ∀ i j, nearAdj G (f i) (f j) = M i j)
    (y : ι → ℝ) (σ : ℝ) (hy : ∀ j, d * y j - ∑ i, y i * M i j = σ * a j) :
    σ * cheb d (n + 1) = (∑ i, y i * a i) * cheb d n := by
  classical
  have hcn : G.depth (c n) = n := (hc.1 n n.lt_succ_self).1
  have hwn : G.wt (c n) = cheb d n := h.wt_chain_eq_cheb hc n n.lt_succ_self
  have hnot : ∀ w, G.depth w ≤ n → w ∉ univ.map f := fun w hw hmem => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hmem
    exact absurd ((hrange _).2 ⟨i, rfl⟩) (not_lt.2 hw)
  have hrow : ∀ i, d * G.wt (f i) = a i * cheb d n + ∑ j, (M i j : ℝ) * G.wt (f j) := by
    intro i
    have hi : n < G.depth (f i) := (hrange _).2 ⟨i, rfl⟩
    rw [← sum_nearAdj_mul_wt_eq_of_subset h (f i) (insert (c n) (univ.map f)) fun w hw => ?_]
    · rw [sum_insert (hnot _ hcn.le), sum_map, nearAdj_comm h (f i) (c n), ha, hwn]
      simp only [hM]
    · by_cases hw' : n < G.depth w
      · obtain ⟨j, rfl⟩ := (hrange w).1 hw'
        exact mem_insert_of_mem (mem_map_of_mem f (mem_univ j))
      · rw [(hc.1 n n.lt_succ_self).2 w (by omega)]
        exact mem_insert_self _ _
  have hend : ∑ i, (a i : ℝ) * G.wt (f i) = cheb d (n + 1) := by
    rcases n with _ | k
    · have := sum_nearAdj_mul_wt_eq_of_subset h (c 0) (univ.map f) fun w hw => by
        obtain ⟨j, rfl⟩ := (hrange w).1 (by omega)
        exact mem_map_of_mem f (mem_univ j)
      rw [sum_map, hwn, cheb_zero, mul_one] at this
      simp only [ha] at this
      rw [this, zero_add, cheb_one]
    · have hck : G.depth (c k) = k := (hc.1 k (by omega)).1
      have := sum_nearAdj_mul_wt_eq_of_subset h (c (k + 1)) (insert (c k) (univ.map f))
          fun w hw => by
        by_cases hw' : k + 1 < G.depth w
        · obtain ⟨j, rfl⟩ := (hrange w).1 hw'
          exact mem_insert_of_mem (mem_map_of_mem f (mem_univ j))
        · rw [(hc.1 k (by omega)).2 w (by omega)]
          exact mem_insert_self _ _
      rw [sum_insert (hnot _ (by omega)), sum_map, hwn, nearAdj_comm h (c (k + 1)) (c k),
        nearAdj_of_succ (by omega), hc.2 k (by omega), Nat.cast_one, one_mul,
        h.wt_chain_eq_cheb hc k (by omega)] at this
      simp only [ha] at this
      rw [cheb_add_two]
      linarith
  have hlhs : ∑ j, y j * (d * G.wt (f j)) =
      (∑ i, y i * a i) * cheb d n + ∑ j, (∑ i, y i * M i j) * G.wt (f j) := by
    simp only [hrow, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm (f := fun j i => y i * (M i j : ℝ) * G.wt (f j))]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => by ring)
      (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have hrhs : ∑ j, y j * (d * G.wt (f j)) =
      σ * cheb d (n + 1) + ∑ j, (∑ i, y i * M i j) * G.wt (f j) := by
    rw [← hend, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    calc y j * (d * G.wt (f j))
        = (σ * a j + ∑ i, y i * M i j) * G.wt (f j) := by rw [← hy j]; ring
      _ = σ * (a j * G.wt (f j)) + (∑ i, y i * M i j) * G.wt (f j) := by ring
  linarith

/-- The check that `y (√5 - M) = σ a` in `ℤ√5` and that from step `N` on the relation between
`σ` and `τ = y · a` has no solution. -/
def vineCheck (a : ι → ℕ) (M : ι → ι → ℕ) (y : ι → Zsqrtd ((5 : ℕ) : ℤ))
    (σ : Zsqrtd ((5 : ℕ) : ℤ)) (N : ℕ) : Bool :=
  decide (∀ j, Zsqrtd.sqrtd * y j - ∑ i, y i * (M i j : Zsqrtd ((5 : ℕ) : ℤ)) =
      σ * (a j : Zsqrtd ((5 : ℕ) : ℤ))) &&
    noZeroFrom σ (∑ i, y i * (a i : Zsqrtd ((5 : ℕ) : ℤ))) N

/-- **A vine at index five has only the listed chain lengths.** If a weighted graded graph with
eigenvalue `√5` is a chain of depths `0, …, n` followed by the vertices `f i` with edge counts
`a`, `M`, and the check succeeds, then `n` is one of the zeros found below `N`. -/
theorem length_mem_chainZeros (h : G.IsGraded (√5)) {n : ℕ} {c : ℕ → V}
    (hc : G.IsChainOf (n + 1) c) (f : ι ↪ V) (hrange : ∀ v, n < G.depth v ↔ v ∈ Set.range f)
    (a : ι → ℕ) (M : ι → ι → ℕ) (ha : ∀ i, nearAdj G (c n) (f i) = a i)
    (hM : ∀ i j, nearAdj G (f i) (f j) = M i j) {y : ι → Zsqrtd ((5 : ℕ) : ℤ)}
    {σ : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ} (hcheck : vineCheck a M y σ N = true) :
    n ∈ chainZeros σ (∑ i, y i * (a i : Zsqrtd ((5 : ℕ) : ℤ))) N := by
  obtain ⟨hy, hN⟩ := (Bool.and_eq_true _ _).mp hcheck
  refine mem_chainZeros hN ?_
  rw [chain_relation h hc f hrange a M ha hM (fun i => value (y i)) (value σ) fun j => ?_]
  · simp only [map_sum, map_mul, map_natCast]
  · have := congrArg value ((of_decide_eq_true hy) j)
    simpa only [map_sub, map_mul, map_sum, map_natCast, value_sqrtd] using this

end SmallIndexSubfactors.Vines
