/-
The elements `K_γ` of the h-adic quantum group are exponentials.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal

/-!
# The elements `K_γ` of `U_h(𝔤)` are exponentials

The element `QuantumGroup.UhB.rootK k C t γ` of the complete algebra `U_h(𝔤)` is the sum of the
exponential series of `t h H_γ` in the `h`-adic topology.

## Main results

* `QuantumGroup.UhB.eq_rootK_iff`: the element `K_γ` is the `h`-adic exponential of `t h H_γ`.
-/

open PowerSeries Finset

namespace QuantumGroup.UhB

/-- The exponential series, with a series `X * a` in place of its variable, is congruent modulo
`X ^ N` to the sum of its first `N` terms. -/
theorem exists_exp_subst_eq_sum_add {A : Type*} [CommRing A] [Algebra ℚ A] (a : A⟦X⟧) (N : ℕ) :
    ∃ r : A⟦X⟧, (exp A).subst (X * a) =
      ∑ n ∈ range N, algebraMap ℚ A⟦X⟧ (n.factorial : ℚ)⁻¹ * (X * a) ^ n + X ^ N * r := by
  have hs : HasSubst (X * a) := HasSubst.of_constantCoeff_zero' (by simp)
  refine ⟨a ^ N * (PowerSeries.mk fun i => coeff (i + N) (exp A)).subst (X * a), ?_⟩
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc N (exp A)]
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, mul_pow, mul_assoc, add_comm,
    subst_coe hs, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
  refine congrArg (· + _) (sum_congr rfl fun n _ => ?_)
  rw [coeff_exp, one_div, ← IsScalarTower.algebraMap_apply]

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  {R : Type*} [CommSemiring R] [Algebra R k]

/-- **The element `K_γ` of `U_h(𝔤)` is the exponential of `t h H_γ`**: it is the one element whose
difference with the sum of the first `N` terms `(t h)ⁿ H_γⁿ / n!` is a multiple of `h ^ N` for
every `N`. -/
theorem eq_rootK_iff (γ : I →₀ R) (x : UhB k C t) :
    x = rootK k C t γ ↔ ∀ N, ∃ y : UhB k C t,
      x - ∑ n ∈ range N, ((n.factorial : ℚ)⁻¹ • (X * t) ^ n) • rootH k C t γ ^ n =
        (X ^ N : k⟦X⟧) • y := by
  have h : ∀ N, ∃ y : UhB k C t, (rootK k C t γ : UhB k C t) -
      ∑ n ∈ range N, ((n.factorial : ℚ)⁻¹ • (X * t) ^ n) • rootH k C t γ ^ n =
        (X ^ N : k⟦X⟧) • y := fun N => by
    obtain ⟨r, hr⟩ := exists_exp_subst_eq_sum_add
      (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C t) N
    refine ⟨cartanEval k (rootH k C t γ) r, ?_⟩
    have ha : cartanEval k (rootH k C t γ)
        (X * (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C t)) =
          (X * t) • rootH k C t γ := by
      rw [map_mul, map_mul, cartanEval_map_C, cartanEval, Hadic.seriesEval_X, Hadic.seriesEval_C,
        polyHom_X, smul_one_mul, mul_smul, ← Algebra.commutes, ← Algebra.smul_def]
    rw [rootK_eq_cartanEval, cartanArg, mul_assoc, hr, map_add, map_sum, map_mul, map_pow,
      cartanEval, Hadic.seriesEval_X, ← cartanEval, smul_pow, one_pow, smul_one_mul,
      add_sub_right_comm, add_eq_right, sub_eq_zero]
    refine sum_congr rfl fun n _ => ?_
    have hn : cartanEval k (rootH k C t γ) (algebraMap ℚ (Polynomial k)⟦X⟧ (n.factorial : ℚ)⁻¹) =
        algebraMap k⟦X⟧ (UhB k C t) (algebraMap ℚ k⟦X⟧ (n.factorial : ℚ)⁻¹) :=
      RingHom.congr_fun (Subsingleton.elim ((cartanEval k (rootH k C t γ)).comp (algebraMap ℚ _))
        ((algebraMap k⟦X⟧ (UhB k C t)).comp (algebraMap ℚ _))) _
    rw [map_mul, map_pow, ha, hn, smul_pow, ← Algebra.smul_def, smul_smul, ← Algebra.smul_def]
  refine ⟨fun hx => hx ▸ h, fun hx => sub_eq_zero.1 ?_⟩
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun N => ?_
  obtain ⟨y, hy⟩ := hx N
  obtain ⟨z, hz⟩ := h N
  exact ⟨y - z, by rw [smul_sub, ← hy, ← hz, sub_sub_sub_cancel_right]⟩

end QuantumGroup.UhB
