import Canon.Lemmas.Subfactor.Gap.ForkData

/-!
# The commuting square value at the end of the dual chain

For the triple point obstruction. Let `F` be the end of a chain of the dual lattice at level
`n - 1`, read in the ambient algebra: a projection of `A 1 n` whose complement lies in the dual
ideal, which it kills, while `A 1 n` is the sum of the scalars and of that ideal. For `p` in
`A 0 n` and `s` in `A 1 (n + 1)`, both below `F`, the commuting square of `A 0 n`, `A 1 (n + 1)`
and `A 1 n` gives `tr (p * s) = tr p * tr s / tr F`
(`LambdaLattice.IsDualChainTop.tr_mul`): the expectation of `s` onto `A 0 n` is its expectation
onto `A 1 n`, a multiple of `F`.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

variable (L : LambdaLattice 𝔄)

/-- The expectation onto `A 1 n` of an element `s` below the end `F` of the dual chain at level
`n - 1` is a multiple of `F`. -/
theorem IsDualChainTop.exists_cond_eq_smul {n : ℕ} (hn : 1 ≤ n) {F s : 𝔄}
    (hF : L.IsDualChainTop (n - 1) F) (hFs : F * s = s) (hsF : s * F = s) :
    ∃ c : ℂ, L.cond 1 n s = c • F := by
  have hn' : n - 1 + 1 = n := by omega
  have hFmem : F ∈ L.alg 1 n := hn' ▸ hF.mem
  obtain ⟨c, hc⟩ := hF.dec (L.cond 1 n s) (hn' ▸ L.cond_mem 1 n s)
  refine ⟨c, ?_⟩
  have h1 : L.cond 1 n s = F * L.cond 1 n s * F := by
    rw [← L.cond_mul_of_mem_left hFmem, ← L.cond_mul_of_mem_right _ hFmem, hFs, hsF]
  have h2 : L.cond 1 n s = (L.cond 1 n s - c • 1) + c • 1 := by abel
  rw [h1, h2, mul_add, add_mul, hF.mul_eq_zero _ hc, zero_mul, zero_add, mul_smul_comm, mul_one,
    smul_mul_assoc, hF.proj.isIdempotentElem.eq]

/-- **The commuting square value.** For `p` in `A 0 n` and `s` in `A 1 (n + 1)`, both below the
end `F` of the dual chain at level `n - 1`, the trace of `p * s` is `tr p * tr s / tr F`. -/
theorem IsDualChainTop.tr_mul {n : ℕ} (hn : 1 ≤ n) {F p s : 𝔄}
    (hF : L.IsDualChainTop (n - 1) F) (hp : p ∈ L.alg 0 n) (hs : s ∈ L.alg 1 (n + 1))
    (hpF : p * F = p) (hFs : F * s = s) (hsF : s * F = s) :
    L.tr (p * s) = L.tr p * L.tr s / L.tr F := by
  obtain ⟨c, hc⟩ := hF.exists_cond_eq_smul L hn hFs hsF
  have hcond : L.cond 0 n s = c • F := by
    have h' : L.cond 0 n s = L.cond 0 n (L.cond 1 (n + 1) s) := by rw [L.cond_of_mem hs]
    rw [h', L.cond_cond 0 n 1 (n + 1) (Nat.zero_le 1) hn (Nat.le_succ n), hc]
  have hts : L.tr s = c * L.tr F := by
    rw [← L.tr_cond 1 n s, hc, map_smul, smul_eq_mul]
  have hps : L.tr (p * s) = c * L.tr p := by
    rw [L.tr_mul_comm, ← L.tr_cond_mul 0 n s p hp, hcond, smul_mul_assoc, map_smul, smul_eq_mul,
      L.tr_mul_comm, hpF]
  by_cases hF0 : L.tr F = 0
  · have hFz : F = 0 := by
      apply L.eq_zero_of_tr_star_mul_self
      rw [hF.proj.isSelfAdjoint.star_eq, hF.proj.isIdempotentElem.eq, hF0]
    have hs0 : s = 0 := by rw [← hFs, hFz, zero_mul]
    rw [hs0, mul_zero, map_zero, mul_zero, zero_div]
  · rw [hps, hts]
    field_simp

end LambdaLattice
