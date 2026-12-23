import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Power series in more variables are not free over power series in fewer variables

Let `e : σ ↪ τ` be an embedding of sets of variables that misses a variable `t`, with `σ`
non-empty, and let `K` be a non-trivial commutative ring.  Then the ring `K[[τ]]` of power series
is not a free module over `K[[σ]]`, which acts through the renaming of variables along `e`.

## Main statements

* `MvPowerSeries.linearIndependent_X_pow_of_notMem_range`: the powers of `t` are linearly
  independent over `K[[σ]]`, so that a basis of `K[[τ]]` is infinite.
* `MvPowerSeries.exists_forall_X_pow_dvd_sub`: `K[[τ]]` is complete for each of its variables
  `s`: every series `∑ sⁿ cₙ` has a sum.
* `MvPowerSeries.not_free_of_notMem_range`: `K[[τ]]` is not free over `K[[σ]]`; a sum
  `∑ sⁿ bₙ` over infinitely many vectors `bₙ` of a basis would have infinitely many coordinates
  different from zero.
-/

namespace MvPowerSeries

variable {σ τ K : Type*} [CommRing K]

/-- A monomial with a positive exponent at a variable outside the image of `e` is not the image
of a monomial in the variables of `σ`. -/
theorem notMem_range_mapDomain_of_ne_zero (e : σ ↪ τ) {t : τ} (ht : t ∉ Set.range e)
    {x : τ →₀ ℕ} (hx : x t ≠ 0) : x ∉ Set.range (Finsupp.mapDomain e) := by
  rintro ⟨x', rfl⟩
  exact hx (Finsupp.mapDomain_of_notMem_range _ _ ht)

/-- The powers of a variable `t` outside the image of `e` are linearly independent over the
power series in the variables of `σ`, which act on `K[[τ]]` through the renaming along `e`. -/
theorem linearIndependent_X_pow_of_notMem_range (e : σ ↪ τ) {t : τ} (ht : t ∉ Set.range e) :
    letI := Module.compHom (MvPowerSeries τ K)
      (rename e : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K).toRingHom
    LinearIndependent (MvPowerSeries σ K) fun n : ℕ => (X t : MvPowerSeries τ K) ^ n := by
  let _ := Module.compHom (MvPowerSeries τ K)
    (rename e : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K).toRingHom
  classical
  rw [linearIndependent_iff']
  intro F g hg n hn
  ext m
  have h := congrArg (coeff (Finsupp.embDomain e m + Finsupp.single t n)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single n] at h
  · change coeff _ (rename e (g n) * X t ^ n) = 0 at h
    rw [X_pow_eq, coeff_add_mul_monomial, mul_one, coeff_embDomain_rename] at h
    rw [h, map_zero]
  · intro k _ hkn
    change coeff _ (rename e (g k) * X t ^ k) = 0
    rw [X_pow_eq, coeff_mul_monomial]
    split_ifs with hle
    · rw [mul_one]
      refine coeff_rename_eq_zero _ _ (notMem_range_mapDomain_of_ne_zero e ht ?_)
      have h₁ := hle t
      have h₂ : Finsupp.embDomain e m t = 0 := Finsupp.embDomain_of_notMem_range _ _ _ ht
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, h₂, zero_add] at h₁
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_eq_same, h₂, zero_add]
      omega
    · rfl
  · intro hn'
    exact absurd hn hn'

/-- The ring `K[[τ]]` is complete for each variable `s`: for every sequence `c` of power series
there is a power series `u`, the sum of the series `∑ sⁿ cₙ`, which differs from each partial
sum `∑_{n < N} sⁿ cₙ` by a multiple of `s ^ N`. -/
theorem exists_forall_X_pow_dvd_sub (s : τ) (c : ℕ → MvPowerSeries τ K) :
    ∃ u : MvPowerSeries τ K, ∀ N : ℕ,
      (X s : MvPowerSeries τ K) ^ N ∣ u - ∑ n ∈ Finset.range N, X s ^ n * c n := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : MvPowerSeries τ K, ∀ m : τ →₀ ℕ,
      coeff m u = ∑ n ∈ Finset.range (m s + 1), coeff (m - Finsupp.single s n) (c n) :=
    ⟨fun m => ∑ n ∈ Finset.range (m s + 1), coeff (m - Finsupp.single s n) (c n),
      fun m => rfl⟩
  refine ⟨u, fun N => ?_⟩
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, map_sum, sub_eq_zero, hu]
  have h : ∀ n ∈ Finset.range N, coeff m (X s ^ n * c n) =
      if n ≤ m s then coeff (m - Finsupp.single s n) (c n) else 0 := by
    intro n _
    rw [X_pow_eq, coeff_monomial_mul, one_mul]
    simp only [Finsupp.single_le_iff]
  rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- If the embedding `e : σ ↪ τ` misses a variable `t` and `σ` is not empty, then `K[[τ]]` is
not a free module over `K[[σ]]`, which acts through the renaming of variables along `e`. -/
theorem not_free_of_notMem_range [Nontrivial K] (e : σ ↪ τ) (s : σ) {t : τ}
    (ht : t ∉ Set.range e) :
    letI := Module.compHom (MvPowerSeries τ K)
      (rename e : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K).toRingHom
    ¬ Module.Free (MvPowerSeries σ K) (MvPowerSeries τ K) := by
  let _ := Module.compHom (MvPowerSeries τ K)
    (rename e : MvPowerSeries σ K →ₐ[K] MvPowerSeries τ K).toRingHom
  classical
  rintro ⟨⟨ι, b⟩⟩
  -- a basis is infinite, the powers of `t` being linearly independent
  have hinf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfin' : Finite (Set.range b) := Set.finite_range b
    have := (linearIndependent_X_pow_of_notMem_range (K := K) e ht).finite_of_le_span_finite _
      (Set.range b) (by rw [b.span_eq]; exact le_top)
    exact not_finite ℕ
  -- the sum `u` of the series `∑ sⁿ bₙ` over a sequence of distinct vectors of the basis
  obtain ⟨u, hu⟩ := exists_forall_X_pow_dvd_sub (K := K) (e s)
    fun n => b (Infinite.natEmbedding ι n)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    ((b.repr u).support.preimage (Infinite.natEmbedding ι)
      (Infinite.natEmbedding ι).injective.injOn)
  rw [Finset.mem_preimage, Finsupp.notMem_support_iff] at hn
  obtain ⟨v, hv⟩ := hu (n + 1)
  have hsmul : ∀ (k : ℕ) (w : MvPowerSeries τ K),
      (X (e s) : MvPowerSeries τ K) ^ k * w = (X s ^ k : MvPowerSeries σ K) • w := fun k w => by
    change _ = rename e (X s ^ k) * w
    rw [map_pow, rename_X]
  have h := congrArg (fun w => b.repr w (Infinite.natEmbedding ι n)) hv
  simp only [hsmul, map_sub, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_sub,
    Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    hn, zero_sub, smul_eq_mul, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true] at h
  -- the coefficient of `sⁿ`: `-1` on the left, `0` on the right
  have h₁ := congrArg (coeff (Finsupp.single s n)) h
  rw [map_neg, coeff_X_pow, if_pos rfl,
    (X_pow_dvd_iff (s := s) (n := n + 1)).1 (Dvd.intro _ rfl) (Finsupp.single s n)
      (by rw [Finsupp.single_eq_same]; exact Nat.lt_succ_self n)] at h₁
  exact one_ne_zero (neg_eq_zero.1 h₁)

end MvPowerSeries
