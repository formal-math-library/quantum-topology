import Canon.Lemmas.Subfactor.Gap.ForkData
import Canon.Lemmas.Subfactor.Gap.DualGraph
import Canon.Lemmas.LambdaLattice.Shift

/-!
# The dual lattice read in the ambient algebra

The dual of a λ-lattice lives in the union of the algebras `A 1 n`. Its basic ideals, the end of
a chain and a fork of its principal graph are read here in the ambient algebra: the ideal of the
level `k` of the dual lattice is the subspace `LambdaLattice.dualIdeal k`, it lies in the ideal
of the level `k + 1` of the lattice, and the 2-shift carries the ideal of the level `k` of the
lattice into it at the level `k + 1`.

## Main results

* `LambdaLattice.coe_mem_dualIdeal_iff`, `LambdaLattice.dualIdeal_le_basicIdeal_succ`,
  `LambdaLattice.shift_mem_dualIdeal`: the ideals.
* `LambdaLattice.IsChainTop.isDualChainTop`, `LambdaLattice.IsForkData.isDualForkData`: the end of
  a chain and a fork of the dual lattice, in the ambient algebra.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

variable (L : LambdaLattice 𝔄)

/-- An element of the union of the algebras `A 1 n` lies in the ideal of the level `k` of the
dual lattice exactly when it does so as an element of the ambient algebra. -/
theorem coe_mem_dualIdeal_iff {k : ℕ} {x : L.dualCarrier} :
    (x : 𝔄) ∈ L.dualIdeal k ↔ x ∈ L.dual.basicIdeal k := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The ideal of the level `k` of the dual lattice lies in the ideal of the level `k + 1` of the
lattice. -/
theorem dualIdeal_le_basicIdeal_succ (k : ℕ) : L.dualIdeal k ≤ L.basicIdeal (k + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact L.coe_mem_basicIdeal_succ_of_mem_dual_basicIdeal hx

/-- The 2-shift carries the ideal of the level `k` of the lattice into the ideal of the level
`k + 1` of the dual lattice. -/
theorem shift_mem_dualIdeal {k : ℕ} {j : 𝔄} (hj : j ∈ L.basicIdeal k) :
    L.shift j ∈ L.dualIdeal (k + 1) := by
  refine Submodule.span_induction (p := fun y _ => L.shift y ∈ L.dualIdeal (k + 1))
    ?_ ?_ ?_ ?_ hj
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [shift_mul, shift_mul]
    by_cases hk : 1 ≤ k - 1
    · have hx' : L.shift x ∈ L.alg 1 (k + 2) :=
        L.alg_mono 2 (k + 2) 1 (k + 2) (by omega) le_rfl (shift_mem hx)
      have hy' : L.shift y ∈ L.alg 1 (k + 2) :=
        L.alg_mono 2 (k + 2) 1 (k + 2) (by omega) le_rfl (shift_mem hy)
      have he : L.shift (L.e (k - 1)) = ((L.dual.e (k + 1 - 1) : L.dualCarrier) : 𝔄) := by
        rw [shift_e hk, L.dual_e (by omega)]
        congr 1
        omega
      rw [he]
      exact (L.coe_mem_dualIdeal_iff
        (x := (⟨L.shift x, k + 2, hx'⟩ : L.dualCarrier) * L.dual.e (k + 1 - 1) *
          (⟨L.shift y, k + 2, hy'⟩ : L.dualCarrier))).2
        (Submodule.subset_span ⟨_, hx', _, hy', rfl⟩)
    · have he : L.e (k - 1) = 0 := by
        have : k - 1 = 0 := by omega
        rw [this]
        exact L.e_zero
      rw [he, shift_zero, mul_zero, zero_mul]
      exact zero_mem _
  · rw [shift_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [shift_add]
    exact add_mem hy hz
  · intro c y _ hy
    rw [shift_smul]
    exact Submodule.smul_mem _ c hy

/-- The end of a chain of the dual lattice, read in the ambient algebra. -/
theorem IsChainTop.isDualChainTop {k : ℕ} {ν : L.dualCarrier} (h : L.dual.IsChainTop k ν) :
    L.IsDualChainTop k (ν : 𝔄) where
  dec x hx := by
    obtain ⟨c, hc⟩ := h.dec ⟨x, k + 1, hx⟩ hx
    exact ⟨c, L.coe_mem_dualIdeal_iff.2 hc⟩
  mem := h.mem
  proj := L.isStarProjection_coe_dualCarrier_iff.2 h.proj
  one_sub_mem := L.coe_mem_dualIdeal_iff.2 h.one_sub_mem
  mul_eq_zero := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (h.mul_eq_zero j hj)

/-- A fork of the dual lattice, read in the ambient algebra. -/
theorem IsForkData.isDualForkData {n : ℕ} {ν p q : L.dualCarrier}
    (h : L.dual.IsForkData n ν p q) : L.IsDualForkData n (ν : 𝔄) (p : 𝔄) (q : 𝔄) where
  top := IsChainTop.isDualChainTop L h.top
  p_mem := h.p_mem
  q_mem := h.q_mem
  p_proj := L.isStarProjection_coe_dualCarrier_iff.2 h.p_proj
  q_proj := L.isStarProjection_coe_dualCarrier_iff.2 h.q_proj
  p_ne h0 := h.p_ne (Subtype.ext h0)
  q_ne h0 := h.q_ne (Subtype.ext h0)
  p_mul_q := congrArg Subtype.val h.p_mul_q
  mul_p x hx := by
    obtain ⟨c, hc⟩ := h.mul_p ⟨x, n + 1, hx⟩ hx
    exact ⟨c, congrArg Subtype.val hc⟩
  mul_q x hx := by
    obtain ⟨c, hc⟩ := h.mul_q ⟨x, n + 1, hx⟩ hx
    exact ⟨c, congrArg Subtype.val hc⟩
  p_mul := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (h.p_mul j hj)
  q_mul := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (h.q_mul j hj)
  mul_p' := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (h.mul_p' j hj)
  mul_q' := by
    rintro _ ⟨j, hj, rfl⟩
    exact congrArg Subtype.val (h.mul_q' j hj)
  one_sub_mem := L.coe_mem_dualIdeal_iff.2 h.one_sub_mem

end LambdaLattice
