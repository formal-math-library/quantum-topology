import Mathlib

/-!
# The trace of a linear map of prime order

Let `T` be an endomorphism of a finite-dimensional vector space `V` over an algebraically closed
field with `T ^ p = 1`, `p` a prime, and let `ζ` be a primitive `p`-th root of unity. The
eigenvalues of `T` are powers of `ζ`, hence congruent to `1` modulo `1 - ζ` in the ring of
algebraic integers; so the trace of `T` is congruent to the dimension of `V` modulo `1 - ζ`
(`ModularData.isIntegral_trace_sub_finrank_div`).
-/

namespace ModularData

open Module

variable {F : Type*} [Field F]

/-- A `p`-th root of unity is congruent to `1` modulo `1 - ζ`, for a primitive `p`-th root of
unity `ζ`: the quotient `(μ - 1) / (1 - ζ)` is an algebraic integer. -/
theorem isIntegral_sub_one_div_one_sub {p : ℕ} (hp : 0 < p) {ζ μ : F}
    (hζ : IsPrimitiveRoot ζ p) (hp1 : 1 < p) (hμ : μ ^ p = 1) :
    IsIntegral ℤ ((μ - 1) / (1 - ζ)) := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  have hζ1 : (1 : F) - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp1).symm
  have h3 : (ζ ^ i - 1) / (1 - ζ) = -∑ j ∈ Finset.range i, ζ ^ j := by
    rw [div_eq_iff hζ1, neg_mul, geom_sum_mul_neg]
    ring
  rw [h3]
  exact (IsIntegral.sum _ fun j _ => (hζ.isIntegral hp).pow j).neg

/-- **The trace of a linear map of prime order is congruent to the dimension.** For an
endomorphism `T` of a finite-dimensional vector space over an algebraically closed field with
`T ^ p = 1`, `p` prime, and a primitive `p`-th root of unity `ζ`, the difference of the trace of
`T` and the dimension of the space is `1 - ζ` times an algebraic integer. -/
theorem isIntegral_trace_sub_finrank_div [IsAlgClosed F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {p : ℕ} (hp : p.Prime) {ζ : F}
    (hζ : IsPrimitiveRoot ζ p) (T : Module.End F V) (hT : T ^ p = 1) :
    IsIntegral ℤ ((LinearMap.trace F V T - (finrank F V : F)) / (1 - ζ)) := by
  have hsplit : T.charpoly.Splits := IsAlgClosed.splits _
  have hcard : T.charpoly.roots.card = finrank F V := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, LinearMap.charpoly_natDegree]
  have h1 : LinearMap.trace F V T - (finrank F V : F) =
      (T.charpoly.roots.map fun μ => μ - 1).sum := by
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits hsplit, Multiset.sum_map_sub,
      Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul, mul_one]
  have h2 : (T.charpoly.roots.map fun μ => μ - 1).sum / (1 - ζ) =
      (T.charpoly.roots.map fun μ => (μ - 1) / (1 - ζ)).sum := by
    simp_rw [div_eq_mul_inv]
    rw [Multiset.sum_map_mul_right]
  rw [h1, h2]
  refine IsIntegral.multiset_sum fun x hx => ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
  have hroot : T.charpoly.IsRoot μ := (Polynomial.mem_roots'.mp hμ).2
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr hroot).exists_hasEigenvector
  have h3 : (T ^ p) v = μ ^ p • v := by
    have h4 : ∀ n : ℕ, (T ^ n) v = μ ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul,
          smul_smul, pow_succ]
    exact h4 p
  rw [hT, Module.End.one_apply] at h3
  have h5 : μ ^ p = 1 := by
    have h6 : (1 - μ ^ p) • v = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    rcases smul_eq_zero.mp h6 with h7 | h7
    · exact (sub_eq_zero.mp h7).symm
    · exact absurd h7 hv.2
  exact isIntegral_sub_one_div_one_sub hp.pos hζ hp.one_lt h5

end ModularData
