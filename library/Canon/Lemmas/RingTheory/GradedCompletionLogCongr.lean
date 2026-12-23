import Canon.Lemmas.RingTheory.GradedCompletionLogIdeal

/-!
# The logarithm in a graded completion and congruence modulo a two-sided ideal

Let `N` be a submodule of a graded algebra that absorbs multiplication on both sides, and `g`,
`g'` elements of the graded completion with term `1` in degree `0`. Their terms up to degree `k`
are congruent modulo `N` exactly when those of their logarithms are.

## Main results

* `GradedCompletion.forall_component_log_sub_mem_iff`: the equivalence.
* `GradedCompletion.forall_component_log_mem_iff`: the same for one element, with `g' = 1`.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {N : Submodule R A}

omit [Algebra ℚ R] in
/-- Powers respect a congruence of the terms up to a degree. -/
theorem component_pow_sub_mem (hl : ∀ y, ∀ x ∈ N, y * x ∈ N) (hr : ∀ y, ∀ x ∈ N, x * y ∈ N)
    {x x' : GradedCompletion 𝒜} {d : ℕ} (h : ∀ n ≤ d, component 𝒜 n x - component 𝒜 n x' ∈ N)
    (j : ℕ) : ∀ n ≤ d, component 𝒜 n (x ^ j) - component 𝒜 n (x' ^ j) ∈ N := by
  induction j with
  | zero =>
    intro n _
    rw [pow_zero, pow_zero, sub_self]
    exact Submodule.zero_mem _
  | succ j ih =>
    intro n hn
    rw [pow_succ, pow_succ, component_mul, component_mul, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have e : component 𝒜 p.1 (x ^ j) * component 𝒜 p.2 x -
        component 𝒜 p.1 (x' ^ j) * component 𝒜 p.2 x' =
        (component 𝒜 p.1 (x ^ j) - component 𝒜 p.1 (x' ^ j)) * component 𝒜 p.2 x +
          component 𝒜 p.1 (x' ^ j) * (component 𝒜 p.2 x - component 𝒜 p.2 x') := by
      rw [sub_mul, mul_sub]
      abel
    rw [e]
    exact Submodule.add_mem _ (hr _ _ (ih p.1 (by omega))) (hl _ _ (h p.2 (by omega)))

omit [Algebra ℚ R] in
/-- For elements without a term of degree `0`, the term of degree `d` of a power with exponent at
least `2` depends modulo `N` only on the terms of degree below `d`. -/
theorem component_pow_sub_mem_of_forall_lt (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {x x' : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0)
    (hx' : component 𝒜 0 x' = 0) {d : ℕ}
    (h : ∀ n < d, component 𝒜 n x - component 𝒜 n x' ∈ N) {j : ℕ} (hj : 1 ≤ j) :
    component 𝒜 d (x ^ (j + 1)) - component 𝒜 d (x' ^ (j + 1)) ∈ N := by
  have h0 : ∀ y : GradedCompletion 𝒜, component 𝒜 0 y = 0 → component 𝒜 0 (y ^ j) = 0 :=
    fun y hy => by
      rw [component_apply, SubmonoidClass.coe_pow]
      exact coeff_pow_eq_zero_of_lt (constantCoeff_coe_of_component_zero hy) (by omega)
  rw [pow_succ, pow_succ, component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · rw [h1, h0 x hx, h0 x' hx', zero_mul, zero_mul, sub_self]
    exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos p.2 with h2 | h2
  · rw [h2, hx, hx', mul_zero, mul_zero, sub_self]
    exact Submodule.zero_mem _
  have e : component 𝒜 p.1 (x ^ j) * component 𝒜 p.2 x -
      component 𝒜 p.1 (x' ^ j) * component 𝒜 p.2 x' =
      (component 𝒜 p.1 (x ^ j) - component 𝒜 p.1 (x' ^ j)) * component 𝒜 p.2 x +
        component 𝒜 p.1 (x' ^ j) * (component 𝒜 p.2 x - component 𝒜 p.2 x') := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  exact Submodule.add_mem _
    (hr _ _ (component_pow_sub_mem hl hr (d := d - 1) (fun n hn => h n (by omega)) j p.1
      (by omega)))
    (hl _ _ (h p.2 (by omega)))

/-- The term of degree `d` of the logarithm minus that of the element depends modulo `N` only on
the terms of degree below `d`. -/
theorem component_log_sub_component_sub_mem (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {g g' : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1)
    (hg' : component 𝒜 0 g' = 1) {d : ℕ}
    (h : ∀ n < d, component 𝒜 n g - component 𝒜 n g' ∈ N) :
    (component 𝒜 d (log g) - component 𝒜 d g) -
      (component 𝒜 d (log g') - component 𝒜 d g') ∈ N := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [component_log, component_log, hg, hg']
    simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have e : ∀ {g : GradedCompletion 𝒜}, component 𝒜 0 g = 1 →
      component 𝒜 (d + 1) (log g) - component 𝒜 (d + 1) g =
        ∑ j ∈ Finset.range d, algebraMap ℚ R ((-1) ^ (j + 1) / ((j + 1 : ℕ) + 1)) •
          component 𝒜 (d + 1) ((g - 1) ^ (j + 1 + 1)) := by
    intro g hg
    have h1 : algebraMap ℚ R ((-1) ^ 0 / ((0 : ℕ) + 1)) •
        component 𝒜 (d + 1) ((g - 1) ^ (0 + 1)) = component 𝒜 (d + 1) g := by
      rw [pow_zero, Nat.cast_zero, zero_add, div_one, map_one, one_smul, pow_one,
        component_sub_one hg, if_neg (Nat.succ_ne_zero d)]
    rw [component_log, Finset.sum_range_succ', h1, add_sub_cancel_right]
  rw [e hg, e hg', ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ (component_pow_sub_mem_of_forall_lt hl hr ?_ ?_ ?_ (by omega))
  · rw [component_sub_one hg, if_pos rfl]
  · rw [component_sub_one hg', if_pos rfl]
  · intro n hn
    rw [map_sub, map_sub, sub_sub_sub_cancel_right]
    exact h n hn

/-- Two elements with term `1` in degree `0` are congruent modulo `N` up to degree `k` exactly
when their logarithms are. -/
theorem forall_component_log_sub_mem_iff (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {g g' : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1)
    (hg' : component 𝒜 0 g' = 1) {k : ℕ} :
    (∀ d ≤ k, component 𝒜 d (log g) - component 𝒜 d (log g') ∈ N) ↔
      ∀ d ≤ k, component 𝒜 d g - component 𝒜 d g' ∈ N := by
  constructor
  · intro h d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have h1 := component_log_sub_component_sub_mem hl hr hg hg' (d := d)
        fun n hn => ih n hn (by omega)
      have h2 := Submodule.sub_mem _ (h d hd) h1
      rwa [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel] at h2
  · intro h d hd
    have h1 := component_log_sub_component_sub_mem hl hr hg hg' (d := d)
      fun n hn => h n (by omega)
    have h2 := Submodule.add_mem _ h1 (h d hd)
    rwa [sub_sub_sub_comm, sub_add_cancel] at h2

/-- If an element has the term `1` in degree `0`, its terms of positive degree below `k` lie in `N`
exactly when the terms of its logarithm below `k` do. -/
theorem forall_component_log_mem_iff (hl : ∀ y, ∀ x ∈ N, y * x ∈ N)
    (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) {k : ℕ} :
    (∀ n < k, component 𝒜 n (log g) ∈ N) ↔ ∀ n < k, 0 < n → component 𝒜 n g ∈ N := by
  obtain _ | k := k
  · simp
  have h := forall_component_log_sub_mem_iff hl hr hg (g' := 1)
    ((component_one 0).trans (if_pos rfl)) (k := k)
  simp only [log_one, map_zero, sub_zero, ← Nat.lt_succ_iff] at h
  refine h.trans (forall₂_congr fun n _ => ?_)
  obtain _ | n := n <;> simp [hg]

end GradedCompletion
