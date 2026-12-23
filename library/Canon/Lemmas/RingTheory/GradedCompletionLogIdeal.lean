import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The logarithm in a graded completion modulo a left ideal

Let `N` be a submodule of a graded algebra `A` that absorbs multiplication on the left, and `g`
an element of the graded completion of `A` whose term of degree `0` is `1`. If the terms of `g`
in the degrees `0 < n < k` lie in `N`, then so do the terms of `log g` in the degrees `n < k`,
and the term of degree `k` of `log g` is the term of degree `k` of `g` modulo `N`: every other
contribution to `log g` in these degrees is a product of at least two terms of positive degree
of `g`, the last of which has degree below `k`.

## Main results

* `GradedCompletion.component_pow_mem_of_forall_lt`: the terms of the higher powers.
* `GradedCompletion.component_log_mem`: the terms of `log g` of degree below `k`.
* `GradedCompletion.component_log_sub_mem`: the term of `log g` of degree `k`.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

omit [Algebra ℚ R] in
/-- Let `N` absorb multiplication on the left and let `x` have no term of degree `0`. If the
terms of `x` of degree below `d` lie in `N`, then the term of degree `d` of a power of `x` with
exponent at least `2` lies in `N`. -/
theorem component_pow_mem_of_forall_lt {N : Submodule R A} (hN : ∀ y, ∀ x ∈ N, y * x ∈ N)
    {x : GradedCompletion 𝒜} (hx0 : component 𝒜 0 x = 0) {d : ℕ}
    (hx : ∀ n < d, component 𝒜 n x ∈ N) {j : ℕ} (hj : 1 ≤ j) :
    component 𝒜 d (x ^ (j + 1)) ∈ N := by
  rw [pow_succ, component_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  by_cases h2 : p.2 < d
  · exact hN _ _ (hx p.2 h2)
  · have h1 : p.1 = 0 := by omega
    have h0 : component 𝒜 p.1 (x ^ j) = 0 := by
      rw [h1, component_apply, SubmonoidClass.coe_pow]
      exact coeff_pow_eq_zero_of_lt (constantCoeff_coe_of_component_zero hx0) (by omega)
    rw [h0, zero_mul]
    exact Submodule.zero_mem _

omit [Algebra ℚ R] in
/-- The terms of `g - 1`: none in degree `0`, those of `g` in the positive degrees. -/
theorem component_sub_one {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) (n : ℕ) :
    component 𝒜 n (g - 1) = if n = 0 then 0 else component 𝒜 n g := by
  rw [map_sub, component_one]
  split_ifs with h
  · rw [h, hg, sub_self]
  · rw [sub_zero]

/-- Let `N` absorb multiplication on the left and let the term of degree `0` of `g` be `1`. If
the terms of `g` in the degrees `0 < n < k` lie in `N`, then the terms of `log g` in the degrees
`n < k` lie in `N`. -/
theorem component_log_mem {N : Submodule R A} (hN : ∀ y, ∀ x ∈ N, y * x ∈ N)
    {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) {k : ℕ}
    (h : ∀ n, 0 < n → n < k → component 𝒜 n g ∈ N) {n : ℕ} (hn : n < k) :
    component 𝒜 n (log g) ∈ N := by
  have hx0 : component 𝒜 0 (g - 1) = 0 := by rw [component_sub_one hg, if_pos rfl]
  have hx : ∀ i < k, component 𝒜 i (g - 1) ∈ N := fun i hi => by
    rw [component_sub_one hg]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · exact h i (Nat.pos_of_ne_zero h0) hi
  rw [component_log]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_add, pow_one]
    exact hx n hn
  · exact component_pow_mem_of_forall_lt hN hx0 (fun i hi => hx i (hi.trans hn)) hj

/-- Let `N` absorb multiplication on the left and let the term of degree `0` of `g` be `1`. If
the terms of `g` in the degrees `0 < n < k` lie in `N`, then the terms of degree `k` of `log g`
and of `g` differ by an element of `N`. -/
theorem component_log_sub_mem {N : Submodule R A} (hN : ∀ y, ∀ x ∈ N, y * x ∈ N)
    {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) {k : ℕ} (hk : 0 < k)
    (h : ∀ n, 0 < n → n < k → component 𝒜 n g ∈ N) :
    component 𝒜 k (log g) - component 𝒜 k g ∈ N := by
  have hx0 : component 𝒜 0 (g - 1) = 0 := by rw [component_sub_one hg, if_pos rfl]
  have hx : ∀ i < k, component 𝒜 i (g - 1) ∈ N := fun i hi => by
    rw [component_sub_one hg]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · exact h i (Nat.pos_of_ne_zero h0) hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [component_log, Finset.sum_range_succ']
  have h1 : algebraMap ℚ R ((-1) ^ 0 / ((0 : ℕ) + 1)) •
      component 𝒜 (k + 1) ((g - 1) ^ (0 + 1)) = component 𝒜 (k + 1) g := by
    rw [pow_zero, Nat.cast_zero, zero_add, div_one, map_one, one_smul, pow_one,
      component_sub_one hg, if_neg (Nat.succ_ne_zero k)]
  rw [h1, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (component_pow_mem_of_forall_lt hN hx0 hx (Nat.succ_le_succ (Nat.zero_le j)))

end GradedCompletion
