import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.BranchFamily
import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Pairing

/-!
# The branch point of a self-dual λ-lattice

An isomorphism of a λ-lattice with its dual carries the branches at level four to those of the
dual, and its square permutes the shifts of the branches. So the pairing in this labelling is
symmetric up to that permutation.

## Main results

* `SmallIndexSubfactors.GHJ.IsSelfDualVia`: an isomorphism with the dual, in the ambient
  algebra.
* `SmallIndexSubfactors.GHJ.IsSelfDualVia.exists_map_map_eq_shift`: the permutation.
* `SmallIndexSubfactors.GHJ.IsSelfDualVia.pairing_map`: the symmetry of the pairing.
-/

open LambdaLattice

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- An isomorphism of a λ-lattice with its dual, read as an endomorphism of the union. -/
structure IsSelfDualVia (L : LambdaLattice 𝔄) (ψ : 𝔄 →⋆ₐ[ℂ] 𝔄) : Prop where
  /-- It is injective. -/
  injective : Function.Injective ψ
  /-- It carries `A i j` into `A (i + 1) (j + 1)`. -/
  mem : ∀ i j, ∀ x ∈ L.alg i j, ψ x ∈ L.alg (i + 1) (j + 1)
  /-- It carries `A i j` onto `A (i + 1) (j + 1)`. -/
  surj : ∀ i j, ∀ y ∈ L.alg (i + 1) (j + 1), ∃ x ∈ L.alg i j, ψ x = y
  /-- It moves each Jones projection one step. -/
  map_e : ∀ j, 1 ≤ j → ψ (L.e j) = L.e (j + 1)
  /-- It preserves the trace. -/
  tr_map : ∀ x, L.tr (ψ x) = L.tr x

/-- An isomorphism with the dual gives such an endomorphism. -/
theorem exists_isSelfDualVia {L : LambdaLattice 𝔄} (h : L.Isomorphic L.dual) :
    ∃ ψ : 𝔄 →⋆ₐ[ℂ] 𝔄, IsSelfDualVia L ψ := by
  obtain ⟨φ, hφ, he, htr⟩ := h
  refine ⟨L.dualCarrier.subtype.comp (φ : 𝔄 →⋆ₐ[ℂ] L.dualCarrier),
    fun x y hxy => φ.injective (Subtype.ext hxy), fun i j x hx => (hφ i j x).1 hx,
    fun i j y hy => ?_, fun j hj => ?_, htr⟩
  · obtain ⟨x, hx⟩ : ∃ x, φ x = ⟨y, L.alg_succ_le_dualCarrier i j hy⟩ :=
      ⟨φ.symm _, φ.apply_symm_apply _⟩
    exact ⟨x, (hφ i j x).2 (show (φ x : 𝔄) ∈ L.alg (i + 1) (j + 1) by rw [hx]; exact hy),
      congrArg Subtype.val hx⟩
  · change ((φ (L.e j) : L.dualCarrier) : 𝔄) = _
    rw [he, L.dual_e hj]

namespace IsSelfDualVia

variable {L : LambdaLattice 𝔄} {ψ : 𝔄 →⋆ₐ[ℂ] 𝔄} (h : IsSelfDualVia L ψ)
include h

/-- It carries the ideal of the lattice into that of the dual. -/
theorem map_mem_dualIdeal {k : ℕ} (hk : 2 ≤ k) {j : 𝔄} (hj : j ∈ L.basicIdeal k) :
    ψ j ∈ L.dualIdeal k := by
  refine Submodule.span_induction (p := fun y _ => ψ y ∈ L.dualIdeal k) ?_ ?_ ?_ ?_ hj
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := h.mem 0 k x hx
    have hy' := h.mem 0 k y hy
    rw [map_mul, map_mul, h.map_e (k - 1) (by omega), ← L.dual_e (by omega : 1 ≤ k - 1)]
    exact (L.coe_mem_dualIdeal_iff (x := (⟨ψ x, k + 1, hx'⟩ : L.dualCarrier) * L.dual.e (k - 1) *
      (⟨ψ y, k + 1, hy'⟩ : L.dualCarrier))).2 (Submodule.subset_span ⟨_, hx', _, hy', rfl⟩)
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ _ ha

/-- It carries the ideal of the lattice onto that of the dual. -/
theorem exists_map_eq_of_mem_dualIdeal {k : ℕ} (hk : 2 ≤ k) {j : 𝔄} (hj : j ∈ L.dualIdeal k) :
    ∃ t ∈ L.basicIdeal k, ψ t = j := by
  obtain ⟨y, hy, rfl⟩ := hj
  refine Submodule.span_induction
    (p := fun (y : L.dualCarrier) _ => ∃ t ∈ L.basicIdeal k, ψ t = (y : 𝔄)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, ha, hau⟩ := h.surj 0 k _ hu
    obtain ⟨b, hb, hbv⟩ := h.surj 0 k _ hv
    refine ⟨a * L.e (k - 1) * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
    change ψ (a * L.e (k - 1) * b) = (u : 𝔄) * ((L.dual.e (k - 1) : L.dualCarrier) : 𝔄) * v
    rw [L.dual_e (by omega : 1 ≤ k - 1), map_mul, map_mul, h.map_e (k - 1) (by omega), hau, hbv]
    rfl
  · exact ⟨0, zero_mem _, map_zero ψ⟩
  · rintro y z _ _ ⟨t, ht, hty⟩ ⟨t', ht', htz⟩
    exact ⟨t + t', add_mem ht ht', by rw [map_add, hty, htz]; rfl⟩
  · rintro c y _ ⟨t, ht, hty⟩
    exact ⟨c • t, Submodule.smul_mem _ _ ht, by rw [map_smul, hty]; rfl⟩

/-- It carries the end of a chain to the end of a chain of the dual. -/
theorem isDualChainTop_map {k : ℕ} (hk : 2 ≤ k) {ν : 𝔄} (hν : L.IsChainTop k ν) :
    L.IsDualChainTop k (ψ ν) where
  dec x hx := by
    obtain ⟨a, ha, rfl⟩ := h.surj 0 k x hx
    obtain ⟨c, hc⟩ := hν.dec a ha
    refine ⟨c, ?_⟩
    have := h.map_mem_dualIdeal hk hc
    rwa [map_sub, map_smul, map_one] at this
  mem := h.mem 0 k ν hν.mem
  proj := ⟨hν.proj.isIdempotentElem.map ψ, hν.proj.isSelfAdjoint.map ψ⟩
  one_sub_mem := by
    have := h.map_mem_dualIdeal hk hν.one_sub_mem
    rwa [map_sub, map_one] at this
  mul_eq_zero j hj := by
    obtain ⟨t, ht, rfl⟩ := h.exists_map_eq_of_mem_dualIdeal hk hj
    rw [← map_mul, hν.mul_eq_zero t ht, map_zero]

variable {ι : Type*} [Fintype ι] {p : ι → 𝔄}

/-- The images of the branches kill the ideal of the dual. -/
theorem map_mul_eq_zero (hp : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) p) (i : ι) :
    ∀ j ∈ L.dualIdeal 4, ψ (p i) * j = 0 := by
  intro j hj
  obtain ⟨t, ht, rfl⟩ := h.exists_map_eq_of_mem_dualIdeal (by omega) hj
  rw [← map_mul, hp.mul_ideal i ht, map_zero]

/-- The images of the branches absorb `A 1 5` up to scalars. -/
theorem map_absorb (hp : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) p) (i : ι) :
    ∀ x ∈ L.alg 1 5, ∃ c : ℂ, x * ψ (p i) = c • ψ (p i) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := h.surj 0 4 x hx
  obtain ⟨c, hc⟩ := hp.absorb i a ha
  exact ⟨c, by rw [← map_mul, hc, map_smul]⟩

/-- **The permutation.** The square of the isomorphism sends each branch to the shift of a
branch. -/
theorem exists_map_map_eq_shift (hp : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) p) (i : ι) :
    ∃ l, ψ (ψ (p i)) = L.shift (p l) := by
  obtain ⟨t, ht, hte⟩ := exists_shift_eq (h.mem 1 5 _ (h.mem 0 4 _ (hp.minimal i).1))
  have hsq : ∀ x ∈ L.alg 0 4, ∃ a ∈ L.alg 0 4, ψ (ψ a) = L.shift x := fun x hx => by
    obtain ⟨b, hb, hbe⟩ := h.surj 1 5 _ (shift_mem hx)
    obtain ⟨a, ha, rfl⟩ := h.surj 0 4 b hb
    exact ⟨a, ha, hbe⟩
  have htp : IsStarProjection t := by
    refine ⟨shift_injective (L := L) ?_, shift_injective (L := L) ?_⟩
    · rw [shift_mul, hte, ← map_mul, ← map_mul, (hp.minimal i).2.1.isIdempotentElem.eq]
    · rw [shift_star, hte, ← map_star, ← map_star, (hp.minimal i).2.1.isSelfAdjoint.star_eq]
  have ht0 : t ≠ 0 := fun h0 => (hp.minimal i).2.2.1 (h.injective (h.injective (by
    rw [← hte, h0, shift_zero, map_zero, map_zero])))
  have htc : ∀ x ∈ L.alg 0 4, ∃ c : ℂ, x * t = c • t := fun x hx => by
    obtain ⟨a, ha, hae⟩ := hsq x hx
    obtain ⟨c, hc⟩ := hp.absorb i a ha
    refine ⟨c, shift_injective (L := L) ?_⟩
    rw [shift_mul, ← hae, shift_smul, hte, ← map_mul, ← map_mul, hc, map_smul, map_smul]
  have htJ : ∀ j ∈ L.basicIdeal 4, t * j = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => t * y = 0) ?_ (mul_zero _) ?_ ?_ hj
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, ha, hae⟩ := hsq x hx
      obtain ⟨b, hb, hbe⟩ := hsq y hy
      apply shift_injective (L := L)
      show L.shift (t * (x * L.e (4 - 1) * y)) = L.shift 0
      rw [shift_zero, shift_mul, shift_mul, shift_mul, hte, ← hae, ← hbe, shift_e (by omega),
        ← h.map_e (4 - 1 + 1) (by omega), ← h.map_e (4 - 1) (by omega), ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        hp.mul_ideal i (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), map_zero, map_zero]
    · intro a b _ _ ha hb
      rw [mul_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [mul_smul_comm, ha, smul_zero]
  obtain ⟨l, rfl⟩ := hp.exists_eq ht htp ht0 htJ htc
  exact ⟨l, hte.symm⟩

/-- **The symmetry of the pairing.** If the square sends `p i` to the shift of `p l`, then the
pairing of `p v` with the image of `p i` is that of `p l` with the image of `p v`. -/
theorem pairing_map (hp : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) p) {i l : ι}
    (hl : ψ (ψ (p i)) = L.shift (p l)) (v : ι) :
    pairing L (p v) (ψ (p i)) = pairing L (p l) (ψ (p v)) := by
  rw [← pairing_shift (hp.minimal l).1 (hp.minimal l).2.1.isSelfAdjoint.star_eq
    (h.mem 0 4 _ (hp.minimal v).1) ((hp.minimal v).2.1.isSelfAdjoint.map ψ).star_eq, ← hl, pairing,
    ← h.tr_map, word, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ, h.map_e 4 (by omega),
    h.map_e 3 (by omega),
    h.map_e 2 (by omega), h.map_e 1 le_rfl]

end IsSelfDualVia

end SmallIndexSubfactors.GHJ
