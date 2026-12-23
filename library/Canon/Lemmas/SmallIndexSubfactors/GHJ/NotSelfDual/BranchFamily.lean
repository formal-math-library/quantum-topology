import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Branches

/-!
# The sum of the branches of a level

The branches of a level of the principal graph add up to a projection that kills the basic ideal,
and they are the only projections that kill the ideal and absorb the algebra up to scalars.

## Main results

* `SmallIndexSubfactors.IsBranchFamily.isStarProjection_sum`: the sum is a projection.
* `SmallIndexSubfactors.IsBranchFamily.exists_eq`: a projection of the new part that absorbs the
  algebra is a branch.
-/

open LambdaLattice

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {ι : Type*} [Fintype ι]

namespace IsBranchFamily

variable {L : LambdaLattice 𝔄} {k : ℕ} {p : ι → 𝔄}
  (h : IsBranchFamily (L.alg 0 k) (L.basicIdeal k) p)
include h

/-- A branch kills the ideal on the left. -/
theorem mul_ideal (i : ι) {j : 𝔄} (hj : j ∈ L.basicIdeal k) : p i * j = 0 := by
  have := congrArg star (h.ideal_mul i _ (L.star_mem_basicIdeal hj))
  rwa [star_mul, star_star, (h.minimal i).2.1.isSelfAdjoint.star_eq, star_zero] at this

/-- The sum of the branches is a projection. -/
theorem isStarProjection_sum : IsStarProjection (∑ i, p i) := by
  classical
  refine ⟨?_, ?_⟩
  · change (∑ i, p i) * ∑ i, p i = ∑ i, p i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun l _ hl => h.orth i l hl.symm) (by simp),
      (h.minimal i).2.1.isIdempotentElem.eq]
  · change star (∑ i, p i) = ∑ i, p i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (h.minimal i).2.1.isSelfAdjoint.star_eq

/-- The sum of the branches kills the ideal. -/
theorem sum_mul_eq_zero {j : 𝔄} (hj : j ∈ L.basicIdeal k) : (∑ i, p i) * j = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => h.mul_ideal i hj

/-- The sum of the branches fixes each branch. -/
theorem sum_mul (i : ι) : (∑ l, p l) * p i = p i := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single i (fun l _ hl => h.orth l i hl) (by simp),
    (h.minimal i).2.1.isIdempotentElem.eq]

/-- A nonzero projection of the new part is one of the branches when it absorbs `A 0 k` up to
scalars. -/
theorem exists_eq {t : 𝔄} (ht : t ∈ L.alg 0 k) (htp : IsStarProjection t) (ht0 : t ≠ 0)
    (htJ : ∀ j ∈ L.basicIdeal k, t * j = 0)
    (htc : ∀ x ∈ L.alg 0 k, ∃ c : ℂ, x * t = c • t) : ∃ i, t = p i := by
  have hsum : t = ∑ i, t * p i := by
    have := htJ _ h.one_sub_sum_mem
    rwa [mul_sub, mul_one, sub_eq_zero, Finset.mul_sum] at this
  obtain ⟨i, hi⟩ : ∃ i, t * p i ≠ 0 := by
    by_contra! hall
    exact ht0 (hsum.trans (Finset.sum_eq_zero fun i _ => hall i))
  refine ⟨i, ?_⟩
  obtain ⟨c, hc⟩ := h.absorb i t ht
  obtain ⟨c', hc'⟩ := htc (p i) (h.minimal i).1
  have h1 := congrArg star hc'
  rw [star_mul, htp.isSelfAdjoint.star_eq, (h.minimal i).2.1.isSelfAdjoint.star_eq, star_smul,
    htp.isSelfAdjoint.star_eq, hc] at h1
  have hc0 : c ≠ 0 := fun h0 => hi (by rw [hc, h0, zero_smul])
  have h2 : t * (c • p i) = c • p i := by
    rw [← hc, ← mul_assoc, htp.isIdempotentElem.eq]
  have h3 : c • p i * p i = c • p i := by rw [smul_mul_assoc, (h.minimal i).2.1.isIdempotentElem.eq]
  have hs : star c' ≠ 0 := fun h0 => hi (by rw [hc, h1, h0, zero_smul])
  -- `t` is a multiple of `p i`, so equal to it
  have ht' : t = ((star c')⁻¹ * c) • p i := by
    rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  set s : ℂ := (star c')⁻¹ * c with hs'
  have hss : s * s = s := by
    have := htp.isIdempotentElem.eq
    rw [ht', smul_mul_smul_comm, (h.minimal i).2.1.isIdempotentElem.eq] at this
    exact smul_left_injective ℂ (h.minimal i).2.2.1 this
  have hs1 : s = 1 := by
    rcases _root_.mul_eq_zero.1 (show s * (s - 1) = 0 by rw [mul_sub, hss, mul_one, sub_self])
      with h0 | h0
    · exact absurd (by rw [ht', h0, zero_smul]) ht0
    · exact sub_eq_zero.1 h0
  rw [ht', hs1, one_smul]

end IsBranchFamily

end SmallIndexSubfactors
