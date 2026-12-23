/-
The product over the Jordan blocks of an operator.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Products over Jordan blocks

With `T = a - c`, the number of blocks of size at least `k + 1` at `c` is the dimension of
`ker T ⊓ range (T ^ k)`, so it decreases with `k`.  Hence the product over the blocks is
multiplicative on products of operators; it is invariant under equivalences and unchanged when a
scalar is added, and an operator shifting the vectors of a basis of length `k` is one block of
size `k`.

## Main results

* `SkeinStructure.PlaneCurve.blockProd_of_linearEquiv`.
* `SkeinStructure.PlaneCurve.blockProd_add_scalar`.
* `SkeinStructure.PlaneCurve.blockProd_prodMap`, `blockProd_restrict_prod`, `blockProd_mapQ_prod`.
* `SkeinStructure.PlaneCurve.blockProd_string`.
-/

open Set Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Type*} [CommMonoid A]

section Blocks

variable [FiniteDimensional ℂ V]

/-- The blocks of size at least `k + 1` at `c` are counted by `ker T ⊓ range (T ^ k)`,
`T = a - c`. -/
theorem blocksAtLeast_succ (a : End ℂ V) (c : ℂ) (k : ℕ) :
    blocksAtLeast a c (k + 1) = finrank ℂ
      (LinearMap.ker (a - c • 1) ⊓ LinearMap.range ((a - c • 1) ^ k) : Submodule ℂ V) := by
  rw [blocksAtLeast, Nat.add_sub_cancel]
  set T := a - c • (1 : End ℂ V)
  have h := ((T ^ k).domRestrict (LinearMap.ker (T ^ (k + 1)))).finrank_range_add_finrank_ker
  have hle : LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1)) := fun v hv => by
    rw [LinearMap.mem_ker, pow_succ', End.mul_apply, LinearMap.mem_ker.1 hv, map_zero]
  have hr : LinearMap.range ((T ^ k).domRestrict (LinearMap.ker (T ^ (k + 1)))) =
      LinearMap.ker T ⊓ LinearMap.range (T ^ k) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_inf, LinearMap.mem_ker, pow_succ', End.mul_apply]
    exact ⟨fun ⟨u, hu, huv⟩ => ⟨huv ▸ hu, u, huv⟩, fun ⟨hv, u, huv⟩ => ⟨u, huv ▸ hv, huv⟩⟩
  rw [hr, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  omega

/-- The numbers of blocks of size at least `k` decrease with `k`. -/
theorem blocksAtLeast_succ_le (a : End ℂ V) (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    blocksAtLeast a c (k + 1) ≤ blocksAtLeast a c k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [blocksAtLeast_succ, blocksAtLeast_succ]
  refine Submodule.finrank_mono (inf_le_inf_left _ ?_)
  rintro _ ⟨u, rfl⟩
  exact ⟨(a - c • 1) u, by rw [← End.mul_apply, ← pow_succ]⟩

/-- No block is longer than the dimension. -/
theorem blocksAtLeast_eq_zero_of_finrank_lt (a : End ℂ V) (c : ℂ) {k : ℕ}
    (hk : finrank ℂ V < k) : blocksAtLeast a c k = 0 := by
  rw [blocksAtLeast, End.ker_pow_eq_ker_pow_finrank_of_le hk.le,
    End.ker_pow_eq_ker_pow_finrank_of_le (show finrank ℂ V ≤ k - 1 by omega), Nat.sub_self]

/-- There is no block at a scalar that is not an eigenvalue. -/
theorem blocksAtLeast_eq_zero_of_not_hasEigenvalue (a : End ℂ V) {c : ℂ}
    (hc : ¬a.HasEigenvalue c) {k : ℕ} (hk : 1 ≤ k) : blocksAtLeast a c k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [blocksAtLeast_succ, show LinearMap.ker (a - c • 1) = ⊥ by
    rw [← End.eigenspace_def]
    exact not_ne_iff.1 fun h => hc (End.hasEigenvalue_iff.2 h)]
  simp

/-- The product may be taken over all sizes up to any bound above the dimension. -/
theorem blockProd_eq (g : ℕ → A) (a : End ℂ V) {N : ℕ} (hN : finrank ℂ V ≤ N) :
    blockProd g a =
      ∏ᶠ c : ℂ, ∏ k ∈ Finset.Icc 1 N, g k ^ (blocksAtLeast a c k - blocksAtLeast a c (k + 1)) := by
  refine finprod_congr fun c => Finset.prod_subset (Finset.Icc_subset_Icc_right hN)
    fun k hk hk' => ?_
  rw [Finset.mem_Icc] at hk hk'
  rw [blocksAtLeast_eq_zero_of_finrank_lt a c (show finrank ℂ V < k by omega), Nat.zero_sub,
    pow_zero]

/-- Only the eigenvalues contribute to the product. -/
theorem mulSupport_blockProd_finite (g : ℕ → A) (a : End ℂ V) (N : ℕ) :
    (Function.mulSupport fun c : ℂ =>
      ∏ k ∈ Finset.Icc 1 N, g k ^ (blocksAtLeast a c k - blocksAtLeast a c (k + 1))).Finite := by
  refine (End.finite_hasEigenvalue a).subset fun c hc => ?_
  by_contra h
  refine hc (Finset.prod_eq_one fun k hk => ?_)
  rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a h (Finset.mem_Icc.1 hk).1, Nat.zero_sub,
    pow_zero]

end Blocks

/-- An equivalence keeps the product over the blocks. -/
theorem blockProd_of_linearEquiv (g : ℕ → A) {a : End ℂ V} {a' : End ℂ W} (e : V ≃ₗ[ℂ] W)
    (h : ∀ v, e (a v) = a' (e v)) : blockProd g a' = blockProd g a := by
  have hker : ∀ (c : ℂ) (k : ℕ), finrank ℂ (LinearMap.ker ((a' - c • 1) ^ k)) =
      finrank ℂ (LinearMap.ker ((a - c • 1) ^ k)) := by
    intro c k
    have hpow : ∀ v, e (((a - c • 1) ^ k) v) = ((a' - c • 1) ^ k) (e v) := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro v
        simp only [pow_succ, End.mul_apply, ih]
        simp [h]
    have hmap : LinearMap.ker ((a' - c • 1) ^ k) =
        (LinearMap.ker ((a - c • 1) ^ k)).map e.toLinearMap := by
      ext w
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
        ← e.map_eq_zero_iff (x := ((a - c • 1) ^ k) (e.symm w)), hpow, e.apply_symm_apply]
    rw [hmap, e.finrank_map_eq]
  simp only [blockProd, blocksAtLeast, hker, e.finrank_eq]

/-- Adding a scalar keeps the product over the blocks. -/
theorem blockProd_add_scalar (g : ℕ → A) (a : End ℂ V) (c : ℂ) :
    blockProd g (a + c • 1) = blockProd g a := by
  rw [blockProd, blockProd, ← finprod_comp_equiv (Equiv.addRight c)]
  refine finprod_congr fun d => ?_
  have hsub : a + c • 1 - (d + c) • 1 = a - d • 1 := by
    rw [add_smul]
    abel
  have h : ∀ k, blocksAtLeast (a + c • 1) (d + c) k = blocksAtLeast a d k := fun k => by
    rw [blocksAtLeast, blocksAtLeast, hsub]
  simp only [Equiv.coe_addRight, h]

/-- On a space without vectors the product is empty. -/
theorem blockProd_of_subsingleton [Subsingleton V] (g : ℕ → A) (a : End ℂ V) :
    blockProd g a = 1 := by
  simp [blockProd, finrank_zero_of_subsingleton]

section Prod

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The blocks of a product of two operators are those of both. -/
theorem blockProd_prodMap (g : ℕ → A) (a : End ℂ V) (a' : End ℂ W) :
    blockProd g (LinearMap.prodMap a a') = blockProd g a * blockProd g a' := by
  have hdim : ∀ (c : ℂ) (k : ℕ),
      finrank ℂ (LinearMap.ker ((LinearMap.prodMap a a' - c • 1) ^ k)) =
        finrank ℂ (LinearMap.ker ((a - c • 1) ^ k)) +
          finrank ℂ (LinearMap.ker ((a' - c • 1) ^ k)) := by
    intro c k
    have hpow : (LinearMap.prodMap a a' - c • 1) ^ k =
        LinearMap.prodMap ((a - c • 1) ^ k) ((a' - c • 1) ^ k) := by
      induction k with
      | zero => exact (LinearMap.prodMap_one).symm
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, pow_succ, ← LinearMap.prodMap_mul]
        congr 1
    rw [hpow, LinearMap.ker_prodMap]
    let e : (LinearMap.ker ((a - c • 1) ^ k)).prod (LinearMap.ker ((a' - c • 1) ^ k)) ≃ₗ[ℂ]
        LinearMap.ker ((a - c • 1) ^ k) × LinearMap.ker ((a' - c • 1) ^ k) :=
      { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_prod]
  have hblocks : ∀ c k, 1 ≤ k → blocksAtLeast (LinearMap.prodMap a a') c k =
      blocksAtLeast a c k + blocksAtLeast a' c k := by
    intro c k hk
    simp only [blocksAtLeast, hdim]
    have h1 : finrank ℂ (LinearMap.ker ((a - c • 1) ^ (k - 1))) ≤
        finrank ℂ (LinearMap.ker ((a - c • 1) ^ k)) := Submodule.finrank_mono fun v hv => by
      rw [LinearMap.mem_ker, show k = k - 1 + 1 by omega, pow_succ', End.mul_apply,
        LinearMap.mem_ker.1 hv, map_zero]
    have h2 : finrank ℂ (LinearMap.ker ((a' - c • 1) ^ (k - 1))) ≤
        finrank ℂ (LinearMap.ker ((a' - c • 1) ^ k)) := Submodule.finrank_mono fun v hv => by
      rw [LinearMap.mem_ker, show k = k - 1 + 1 by omega, pow_succ', End.mul_apply,
        LinearMap.mem_ker.1 hv, map_zero]
    omega
  rw [blockProd_eq g a (N := finrank ℂ (V × W)) (by rw [Module.finrank_prod]; omega),
    blockProd_eq g a' (N := finrank ℂ (V × W)) (by rw [Module.finrank_prod]; omega),
    ← finprod_mul_distrib (mulSupport_blockProd_finite g a _) (mulSupport_blockProd_finite g a' _)]
  refine finprod_congr fun c => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [← pow_add]
  congr 1
  have hk1 := (Finset.mem_Icc.1 hk).1
  rw [hblocks c k hk1, hblocks c (k + 1) (by omega)]
  have := blocksAtLeast_succ_le a c hk1
  have := blocksAtLeast_succ_le a' c hk1
  omega

variable {a : End ℂ V} {a' : End ℂ W} {U : Submodule ℂ V} {U' : Submodule ℂ W}

/-- The blocks on a product of invariant subspaces. -/
theorem blockProd_restrict_prod (g : ℕ → A) (hU : U ≤ U.comap a) (hU' : U' ≤ U'.comap a')
    (h : U.prod U' ≤ (U.prod U').comap (LinearMap.prodMap a a')) :
    blockProd g ((LinearMap.prodMap a a').restrict h) =
      blockProd g (a.restrict hU) * blockProd g (a'.restrict hU') := by
  rw [← blockProd_prodMap]
  exact (blockProd_of_linearEquiv g (a := (LinearMap.prodMap a a').restrict h)
    { toFun := fun v : U.prod U' => ((⟨v.1.1, v.2.1⟩ : U), (⟨v.1.2, v.2.2⟩ : U'))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun _ => rfl).symm

/-- The blocks on a product of quotients by invariant subspaces. -/
theorem blockProd_mapQ_prod (g : ℕ → A) (hU : U ≤ U.comap a) (hU' : U' ≤ U'.comap a')
    (h : U.prod U' ≤ (U.prod U').comap (LinearMap.prodMap a a')) :
    blockProd g ((U.prod U').mapQ (U.prod U') (LinearMap.prodMap a a') h) =
      blockProd g (U.mapQ U a hU) * blockProd g (U'.mapQ U' a' hU') := by
  rw [← blockProd_prodMap]
  refine (blockProd_of_linearEquiv g
    (a := (U.prod U').mapQ (U.prod U') (LinearMap.prodMap a a') h) (LinearEquiv.ofLinearMap
      ((U.prod U').liftQ ((U.mkQ.comp (LinearMap.fst ℂ V W)).prod
        (U'.mkQ.comp (LinearMap.snd ℂ V W))) fun v hv => ?_)
      ((U.mapQ (U.prod U') (LinearMap.inl ℂ V W) fun v hv => ?_).coprod
        (U'.mapQ (U.prod U') (LinearMap.inr ℂ V W) fun v hv => ?_)) ?_ ?_) ?_).symm
  · exact Prod.ext ((Submodule.Quotient.mk_eq_zero U).2 hv.1)
      ((Submodule.Quotient.mk_eq_zero U').2 hv.2)
  · exact ⟨hv, U'.zero_mem⟩
  · exact ⟨U.zero_mem, hv⟩
  · refine LinearMap.prod_ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_) <;>
      induction v using Submodule.Quotient.induction_on <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        LinearMap.coprod_apply, map_zero, add_zero, zero_add, LinearMap.id_apply] <;> rfl
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    show Submodule.Quotient.mk ((v.1, (0 : W)) + ((0 : V), v.2)) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  · intro v
    induction v using Submodule.Quotient.induction_on
    rfl

end Prod

/-- An operator shifting the vectors of a basis of length `k` is one block of size `k`. -/
theorem blockProd_string (g : ℕ → A) {k : ℕ} {a : End ℂ V} (b : Basis (Fin k) ℂ V) (hk : 0 < k)
    (hb : ∀ i : Fin k, a (b i) = if h : (i : ℕ) + 1 < k then b ⟨i + 1, h⟩ else 0) :
    blockProd g a = g k := by
  have := Module.Finite.of_basis b
  have hfin : finrank ℂ V = k := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  let z : Fin k := ⟨0, hk⟩
  have hpow : ∀ j, (hj : j < k) → (a ^ j) (b z) = b ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', End.mul_apply, ih (by omega), hb, dif_pos (by simpa using hj)]
  have hzero : a ^ k = 0 := b.ext fun i => by
    rw [← hpow i i.2, ← End.mul_apply, ← pow_add, LinearMap.zero_apply,
      show k + (i : ℕ) = (i : ℕ) + 1 + (k - 1) by omega, pow_add, pow_succ', End.mul_apply,
      hpow (k - 1) (by omega)]
    have hlast : a (b ⟨k - 1, by omega⟩) = 0 := by rw [hb, dif_neg (by simp; omega)]
    rw [← pow_succ', pow_succ, End.mul_apply, hlast, map_zero]
  have hker : LinearMap.ker a = Submodule.span ℂ {b ⟨k - 1, by omega⟩} := by
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
      (LinearMap.mem_ker.2 (by rw [hb, dif_neg (by simp; omega)])))
    have hv0 : ∀ i : Fin k, (i : ℕ) + 1 < k → b.repr v i = 0 := fun i hi => by
      have h := congrArg (fun x => b.repr x ⟨i + 1, hi⟩)
        ((congrArg a (b.sum_repr v)).trans (LinearMap.mem_ker.1 hv))
      simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
      rw [Finset.sum_eq_single i ?_ (fun h' => absurd (Finset.mem_univ i) h')] at h
      · simpa [hb i, hi] using h
      · intro l _ hl
        rw [hb l]
        split
        · have : (i : ℕ) ≠ l := fun h' => hl (Fin.ext h'.symm)
          simp [b.repr_self, Fin.ext_iff, this.symm]
        · simp
    rw [← b.sum_repr v, Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)
      (fun i _ hi => by
        rw [hv0 i (by
          have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
          omega), zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hblocks : ∀ j, blocksAtLeast a 0 (j + 1) = if j < k then 1 else 0 := by
    intro j
    rw [blocksAtLeast_succ, zero_smul, sub_zero, hker]
    split
    · rw [inf_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2
        (LinearMap.mem_range.2 ⟨(a ^ (k - 1 - j)) (b z), by
          rw [← End.mul_apply, ← pow_add, show j + (k - 1 - j) = k - 1 by omega, hpow]⟩)),
        finrank_span_singleton (b.ne_zero _)]
    · rw [show a ^ j = 0 by rw [show j = k + (j - k) by omega, pow_add, hzero, zero_mul],
        LinearMap.range_zero, inf_bot_eq, finrank_bot]
  have hother : ∀ c : ℂ, c ≠ 0 → ¬a.HasEigenvalue c := by
    intro c hc h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h' := hv.pow_apply k
    rw [hzero, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h'
    exact h'.elim (pow_ne_zero k hc) hv.2
  rw [blockProd, finprod_eq_single _ (0 : ℂ) fun c hc => Finset.prod_eq_one fun j hj => by
      rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a (hother c hc) (Finset.mem_Icc.1 hj).1,
        Nat.zero_sub, pow_zero],
    Finset.prod_eq_single k ?_ (fun h => absurd (Finset.mem_Icc.2 ⟨hk, hfin.ge⟩) h)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [hblocks]
  · intro j hj hjk
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    have := (Finset.mem_Icc.1 hj).2
    rw [hblocks, hblocks, if_pos (by omega), if_pos (by omega), Nat.sub_self, pow_zero]

end SkeinStructure.PlaneCurve

end
