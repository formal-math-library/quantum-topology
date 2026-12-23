/-
The minimal index is at least the size of the relative commutant.
-/
import Canon.Lemmas.VonNeumann.MinimalIndex

/-!
# The minimal index and the relative commutant

Let `N ⊆ M` be factors, and let `p k` be nonzero orthogonal projections of `M` that commute with
`N` and have sum one. A conditional expectation of `M` onto `N` takes a scalar value on each, at
least the inverse of its index by the inequality of Pimsner and Popa, and these values have sum one.
So the index is at least the number of projections.

## Main results

* `VonNeumannAlgebra.card_le_minimalIndex`: the bound.
* `VonNeumannAlgebra.two_le_minimalIndex`: the case of one projection and its complement.
-/

open scoped InnerProductSpace ENNReal NNReal ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **The minimal index is at least the number of projections** in a partition of unity of the
relative commutant. -/
theorem card_le_minimalIndex {κ : Type*} [Fintype κ] {p : κ → H →L[ℂ] H}
    (hp : ∀ k, IsStarProjection (p k)) (h0 : ∀ k, p k ≠ 0) (h1 : ∑ k, p k = 1)
    (hM : ∀ k, p k ∈ M) (hN : ∀ k, p k ∈ N.commutant) :
    (Fintype.card κ : ℝ≥0∞) ≤ minimalIndex N M := by
  refine le_iInf₂ fun E hE => le_iInf fun h => ?_
  have := h.1
  by_cases htop : quasiBasisIndex M E = ⊤
  · exact htop ▸ le_top
  obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top htop
  have hr1 : (1 : ℝ) ≤ r := hb.one_le hE.1 hr
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr1
  have hs : ∀ k, ∃ c : ℂ, E (p k) = c • 1 := fun k =>
    h.2.1 _ (hE.1.map_mem (hM k)) (mem_commutant_iff.2 fun a ha => by
      rw [← hE.1.map_mul_left ha (hM k), ← hE.1.map_mul_right (hM k) ha,
        mem_commutant_iff.1 (hN k) a ha])
  choose c hc using hs
  have hle : ∀ k, (r : ℝ)⁻¹ ≤ (c k).re := fun k => by
    obtain ⟨w, hw⟩ : ∃ w, p k w ≠ 0 := by
      by_contra! hw
      exact h0 k (ContinuousLinearMap.ext hw)
    have hpp : star (p k) * p k = p k := by
      rw [(hp k).isSelfAdjoint.star_eq, (hp k).isIdempotentElem.eq]
    have h2 := hb.inv_smul_le hE.1 hr hr0.ne' (hM k)
    rw [hpp, hc, ← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at h2
    have h3 := h2.inner_nonneg_right (p k w)
    have h4 : p k (p k w) = p k w := congrArg (fun T : H →L[ℂ] H => T w) (hp k).isIdempotentElem.eq
    rw [sub_apply, smul_apply, smul_apply, h4, one_apply_eq_self, inner_sub_right,
      inner_smul_right, inner_smul_right, ← sub_mul, inner_self_eq_norm_sq_to_K] at h3
    have h5 : 0 ≤ ((c k).re - (r : ℝ)⁻¹) * ‖p k w‖ ^ 2 := by
      have h6 : 0 ≤ ((c k - ((r : ℝ)⁻¹ : ℝ)) * ((‖p k w‖ : ℝ) : ℂ) ^ 2).re :=
        (Complex.le_def.1 h3).1
      rwa [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.sub_re, Complex.ofReal_re] at h6
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h5 (by positivity))
  have hsum : ∑ k, (c k).re = 1 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : H)
    have h2 : (∑ k, c k) • (1 : H →L[ℂ] H) = 1 := by
      rw [Finset.sum_smul, ← Finset.sum_congr rfl fun k _ => hc k,
        ← hE.1.map_sum _ fun k _ => hM k, h1, hE.1.map_one]
    have h3 := congrArg (fun T : H →L[ℂ] H => T w) h2
    have h4 : ∑ k, c k = 1 := smul_left_injective ℂ hw (h3.trans (one_smul ℂ w).symm)
    rw [← Complex.re_sum, h4, Complex.one_re]
  have hcard : (Fintype.card κ : ℝ) ≤ r := by
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hle k
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_one hr0] at h2
    exact h2
  rw [quasiBasisIndex_eq hE.1 hb hr]
  exact_mod_cast hcard

/-- **A projection of the relative commutant**, neither zero nor one, makes the minimal index at
least two. -/
theorem two_le_minimalIndex {p : H →L[ℂ] H} (hp : IsStarProjection p) (h0 : p ≠ 0) (h1 : p ≠ 1)
    (hM : p ∈ M) (hN : p ∈ N.commutant) : 2 ≤ minimalIndex N M := by
  have h := card_le_minimalIndex (N := N) (M := M) (p := ![p, 1 - p])
    (Fin.forall_fin_two.2 ⟨hp, hp.one_sub⟩)
    (Fin.forall_fin_two.2 ⟨h0, sub_ne_zero.2 h1.symm⟩) (by simp)
    (Fin.forall_fin_two.2 ⟨hM, sub_mem (one_mem M) hM⟩)
    (Fin.forall_fin_two.2 ⟨hN, sub_mem (one_mem _) hN⟩)
  simpa using h

end VonNeumannAlgebra

end
