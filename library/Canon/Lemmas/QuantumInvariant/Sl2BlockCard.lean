/-
The dimension of the simple highest weight modules of quantum `sl₂`.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumInvariant.Modules

/-!
# The dimension of the simple modules of quantum `sl₂`

In a sum of highest weight modules of quantum `sl₂`, at a parameter that is not a root of unity,
the block of colour `μ` has `μ + 1` basis vectors: the simple module of highest weight `μ` has
the dimension `μ + 1`.

A singular vector `z ≠ 0` of weight `μ` has the string `z, F z, F^(2) z, …`, which ends exactly
after `F^(μ) z`; its members have distinct weights, so they are linearly independent, and their
span is stable under the generators, so it is the whole block, the block being irreducible.

## Main results

* `QuantumGroup.exists_fDiv_mulVec_ne_zero_and_eq_zero`: the string of a singular weight vector
  of weight `μ` along `i` has exactly `μ i + 1` members that are not zero.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.exists_string_sl2`: the block of colour `μ` of
  a sum of highest weight modules of quantum `sl₂` is spanned by a string of `μ + 1` linearly
  independent weight vectors, of the weights `μ, μ - 2, …, -μ`.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.card_sl2`: the block of colour `μ` of a sum of
  highest weight modules of quantum `sl₂` has `μ + 1` basis vectors.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- On a singular vector `z` of weight `μ`, at a parameter that is not a root of unity,
`E_i F_i^(n + 1) z = [μ i - n] F_i^(n) z`. -/
theorem E_mulVec_fDiv_succ_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {μ : I → ℤ}
    {z : ι → K} (hwt : IsWeightVector C s ρ μ z) (hsing : IsSingular C s ρ z) (i : I) (n : ℕ) :
    (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec
        ((fDiv C s ρ i (n + 1)).mulVec z) =
      qInt ((s ^ C.index) ^ C.d i) (μ i - n) • (fDiv C s ρ i n).mulVec z := by
  have hX : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i))).mulVec z =
      ((((s ^ C.index) ^ C.d i : Kˣ)) : K) ^ (μ i) • z := by
    have h := hwt i
    rwa [zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val] at h
  have hX' := mulVec_eq_inv_smul_of_mul_eq_one
    (by rw [← map_mul, Uq.K_neg_mul_K, map_one])
    (zpow_ne_zero _ (Units.ne_zero _)) hX
  rw [← zpow_neg] at hX'
  have hE : ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = eDiv C s ρ i 1 := by
    rw [eDiv, dividedPower_one]
  rw [hE, Matrix.mulVec_mulVec, eDiv, fDiv, ← map_mul,
    Uq.dividedPower_E_mul_dividedPower_F _ _ i (pow_d_pow_ne_one hq i), map_sum,
    Matrix.sum_mulVec]
  have hmin : min 1 (n + 1) + 1 = 2 := by omega
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
      (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) (n + 1 - 0) *
      kBinom ((s ^ C.index) ^ C.d i)
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))
        (2 * (0 : ℕ) - (1 : ℕ) - ((n + 1 : ℕ) : ℤ)) 0 *
      dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) (1 - 0))).mulVec z = 0 := by
    rw [map_mul, ← Matrix.mulVec_mulVec, Nat.sub_zero, dividedPower_one, hsing i,
      Matrix.mulVec_zero]
  have h1 : (ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
      (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) (n + 1 - 1) *
      kBinom ((s ^ C.index) ^ C.d i)
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
        (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))
        (2 * (1 : ℕ) - (1 : ℕ) - ((n + 1 : ℕ) : ℤ)) 1 *
      dividedPowerB ((s ^ C.index) ^ C.d i)
        (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) (1 - 1))).mulVec z =
      qInt ((s ^ C.index) ^ C.d i) (μ i - n) • (fDiv C s ρ i n).mulVec z := by
    rw [Nat.sub_self, dividedPower_zero, mul_one, map_mul, ← Matrix.mulVec_mulVec, map_kBinom,
      kBinom_mulVec_eq (pow_d_pow_ne_one hq i) _ hX hX', Matrix.mulVec_smul,
      Nat.add_sub_cancel, fDiv]
    congr 1
    simp only [Finset.prod_range_one, Nat.cast_zero, zero_add, qInt_one, inv_one, one_mul,
      sub_zero]
    congr 1
    push_cast
    ring
  rw [h0, h1, zero_add]

/-- On a vector `z`, at a parameter that is not a root of unity,
`F_i F_i^(n) z = [n + 1] F_i^(n + 1) z`. -/
theorem F_mulVec_fDiv_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (z : ι → K) (i : I)
    (n : ℕ) :
    (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec ((fDiv C s ρ i n).mulVec z) =
      qInt ((s ^ C.index) ^ C.d i) ((n : ℤ) + 1) • (fDiv C s ρ i (n + 1)).mulVec z := by
  rw [Matrix.mulVec_mulVec, fDiv, fDiv, ← map_mul,
    KBinomial.mul_dividedPower (pow_d_pow_ne_one hq i), map_smul, Matrix.smul_mulVec]

/-- The string of a singular weight vector.  In a module that is the sum of its weight spaces,
at a parameter that is not a root of unity, let `z ≠ 0` be a singular vector of weight `μ`.
Then `μ i` is a natural number `n`, the vectors `F_i^(k) z` with `k ≤ n` are not zero, and
`F_i^(n + 1) z = 0`. -/
theorem exists_fDiv_mulVec_ne_zero_and_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {z : ι → K} (hz : z ≠ 0)
    (hwt : IsWeightVector C s ρ μ z) (hsing : IsSingular C s ρ z) (i : I) :
    ∃ n : ℕ, μ i = n ∧ (∀ k ≤ n, (fDiv C s ρ i k).mulVec z ≠ 0) ∧
      (fDiv C s ρ i (n + 1)).mulVec z = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero hq hW
  have hex : ∃ t, (fDiv C s ρ i t).mulVec z = 0 :=
    ⟨N, by rw [fDiv, (hN i N le_rfl).2, Matrix.zero_mulVec]⟩
  have ht₀ : (fDiv C s ρ i (Nat.find hex)).mulVec z = 0 := Nat.find_spec hex
  have ht₀pos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, fDiv, dividedPower_zero, map_one, Matrix.one_mulVec] at ht₀
    exact hz ht₀
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero ht₀pos
  have hne : ∀ k ≤ n, (fDiv C s ρ i k).mulVec z ≠ 0 := fun k hk =>
    Nat.find_min hex (by omega)
  rw [hn] at ht₀
  refine ⟨n, ?_, hne, ht₀⟩
  have key := E_mulVec_fDiv_succ_mulVec hq hwt hsing i n
  rw [ht₀, Matrix.mulVec_zero] at key
  have hq0 : qInt ((s ^ C.index) ^ C.d i) (μ i - n) = 0 := by
    by_contra h
    exact hne n le_rfl ((smul_eq_zero.1 key.symm).resolve_left h)
  by_contra hneq
  refine qInt_ne_zero (v := (s ^ C.index) ^ C.d i) (fun m hm => ?_) (n := μ i - n) (by omega) hq0
  by_contra hm0
  rcases lt_or_gt_of_ne hm0 with hlt | hgt
  · refine pow_d_pow_ne_one hq i (-m).toNat (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hm, inv_one]
  · refine pow_d_pow_ne_one hq i m.toNat (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), hm]

end QuantumGroup

namespace QuantumInvariant

open QuantumGroup CartanDatum

/-- If the unit `s` is not a root of unity, neither is the parameter `s ^ D` of quantum `sl₂`,
where `D = 2` is the determinant of the Cartan matrix. -/
theorem pow_index_typeA_one_pow_ne_one {K : Type*} [Field K] {s : Kˣ} (hs : ¬ IsOfFinOrder s)
    (n : ℕ) (hn : n ≠ 0) : (s ^ (typeA 1).index) ^ n ≠ 1 := by
  intro h1
  rw [index_typeA_one] at h1
  exact hs (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, by rw [pow_mul]; exact h1⟩)

/-- The string basis of a block.  In a sum of highest weight modules of quantum `sl₂`, at a
parameter that is not a root of unity, the colour `μ` of a block is a natural number `n`, and the
block is spanned by `n + 1` linearly independent vectors `y 0, …, y n`, where `y k` is a weight
vector of the weight `μ - k α`: the vectors `F^(k) z` for a highest weight vector `z`. -/
theorem IsLinkValue.IsHighestWeightSum.exists_string_sl2 {K : Type*} [Field K] {s : Kˣ}
    (hs : ¬ IsOfFinOrder s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι ι K}
    {col : ι → Fin 1 → ℤ} (h : IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col) (a : ι) :
    ∃ (n : ℕ) (y : Fin (n + 1) → ι → K), col a 0 = n ∧
      (∀ k b, col b ≠ col a → y k b = 0) ∧
      (∀ k : Fin (n + 1), y k ∈ weightVectors (typeA 1) s ρ
        (col a - ((k : ℕ) : ℤ) • (typeA 1).simpleRoot 0)) ∧
      LinearIndependent K y ∧
      ∀ t : ι → K, (∀ b, col b ≠ col a → t b = 0) → t ∈ Submodule.span K (Set.range y) := by
  classical
  have hq := pow_index_typeA_one_pow_ne_one hs
  have hW := h.iSup_weightVectors_eq_top hq
  obtain ⟨⟨z, hz0, hzsupp, hzwt, hzsing⟩, hirr⟩ := h.2 a
  obtain ⟨n, hn, hne, hzero⟩ := exists_fDiv_mulVec_ne_zero_and_eq_zero hq hW hz0 hzwt hzsing 0
  -- the string of `z`
  set y : ℕ → ι → K := fun k => (fDiv (typeA 1) s ρ 0 k).mulVec z with hy
  have hy0 : y 0 = z := by
    rw [hy]
    show (fDiv (typeA 1) s ρ 0 0).mulVec z = z
    rw [fDiv, dividedPower_zero, map_one, Matrix.one_mulVec]
  have hysupp : ∀ k b, col b ≠ col a → y k b = 0 := fun k b hb =>
    mulVec_apply_eq_zero_of_block h.1 hzsupp _ b hb
  have hywt : ∀ k : ℕ, y k ∈ weightVectors (typeA 1) s ρ
      (col a - (k : ℤ) • (typeA 1).simpleRoot 0) := fun k =>
    dividedPower_F_mulVec_mem_weightVectors hzwt 0 k
  -- the vectors of the string are linearly independent
  have hinj : Function.Injective fun k : Fin (n + 1) =>
      col a - ((k : ℕ) : ℤ) • (typeA 1).simpleRoot 0 := by
    intro k k' hk
    have h0 := congrFun hk 0
    simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul,
      (typeA 1).cartan_diag] at h0
    exact Fin.ext (by omega)
  have hli : LinearIndependent K fun k : Fin (n + 1) => y k :=
    ((iSupIndep_weightVectors hq).comp hinj).linearIndependent _ (fun k => hywt k)
      fun k => hne k (by omega)
  -- the span of the string is stable under the quantum group
  set W : Submodule K (ι → K) := Submodule.span K (Set.range fun k : Fin (n + 1) => y k)
    with hWdef
  have hyW : ∀ k ≤ n + 1, y k ∈ W := by
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact Submodule.subset_span ⟨⟨k, hk'⟩, rfl⟩
    · obtain rfl : k = n + 1 := by omega
      rw [hy]
      show (fDiv (typeA 1) s ρ 0 (n + 1)).mulVec z ∈ W
      rw [hzero]
      exact W.zero_mem
  have hgen : ∀ T : Matrix ι ι K, (∀ k ≤ n, T.mulVec (y k) ∈ W) → ∀ x ∈ W, T.mulVec x ∈ W := by
    intro T hT x hx
    have hle : W ≤ W.comap T.mulVecLin :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hT k (by omega))
    exact hle hx
  have hstab : ∀ u, ∀ x ∈ W, (ρ u).mulVec x ∈ W := by
    intro u
    refine mulVec_mem_of_generators W (fun i => hgen _ fun k hk => ?_)
      (fun i => hgen _ fun k hk => ?_) (fun ν => hgen _ fun k hk => ?_) u
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rcases k with _ | k
      · rw [hy0, hzsing 0]
        exact W.zero_mem
      · have e := E_mulVec_fDiv_succ_mulVec hq hzwt hzsing 0 k
        rw [show y (k + 1) = (fDiv (typeA 1) s ρ 0 (k + 1)).mulVec z from rfl, e]
        exact W.smul_mem _ (hyW k (by omega))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have e := F_mulVec_fDiv_mulVec (ρ := ρ) hq z 0 k
      rw [show y k = (fDiv (typeA 1) s ρ 0 k).mulVec z from rfl, e]
      exact W.smul_mem _ (hyW (k + 1) (by omega))
    · rw [K_mulVec_of_mem_weightVectors (hywt k) ν]
      exact W.smul_mem _ (hyW k (by omega))
  -- the block of `a` is the span of the string, the block being irreducible
  refine ⟨n, fun k => y k, hn, fun k => hysupp k, fun k => hywt k, hli, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ := hirr z hz0 hzsupp t ht
  exact hstab u z (hy0 ▸ hyW 0 (by omega))

/-- In a sum of highest weight modules of quantum `sl₂`, at a parameter that is not a root of
unity, the block of the colour `μ` has exactly `μ + 1` basis vectors: the simple module `V_μ`
has the dimension `μ + 1`. -/
theorem IsLinkValue.IsHighestWeightSum.card_sl2 {K : Type*} [Field K] {s : Kˣ}
    (hs : ¬ IsOfFinOrder s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι ι K}
    {col : ι → Fin 1 → ℤ} (h : IsLinkValue.IsHighestWeightSum (typeA 1) s ρ col) (a : ι) :
    Fintype.card {b // col b = col a} = (col a 0).toNat + 1 := by
  classical
  obtain ⟨n, y, hn, hysupp, -, hli, hspan⟩ := h.exists_string_sl2 hs a
  rw [hn, Int.toNat_natCast]
  -- the vectors supported in the block are the image of the extension by zero
  set e : ({b // col b = col a} → K) →ₗ[K] ι → K :=
    Function.ExtendByZero.linearMap K Subtype.val with he
  have heval : ∀ (g : {b // col b = col a} → K) (b : {b // col b = col a}),
      e g (b : ι) = g b := fun g b =>
    Subtype.val_injective.extend_apply g 0 b
  have hezero : ∀ (g : {b // col b = col a} → K) (b : ι), col b ≠ col a → e g b = 0 :=
    fun g b hb => Function.extend_apply' (f := Subtype.val) g (0 : ι → K) b
      (by rintro ⟨c, hc⟩; exact hb (hc ▸ c.2))
  have heinj : Function.Injective e := by
    intro g g' hg
    funext b
    rw [← heval g b, ← heval g' b, hg]
  have hWe : Submodule.span K (Set.range y) = LinearMap.range e := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨k, rfl⟩
      refine ⟨fun b => y k b, ?_⟩
      funext b
      by_cases hb : col b = col a
      · exact heval _ ⟨b, hb⟩
      · rw [hezero _ b hb]
        exact (hysupp k b hb).symm
    · rintro _ ⟨g, rfl⟩
      exact hspan _ (hezero g)
  have h1 : Module.finrank K (Submodule.span K (Set.range y)) = n + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank K (LinearMap.range e) = Fintype.card {b // col b = col a} := by
    rw [LinearMap.finrank_range_of_inj heinj, Module.finrank_fintype_fun_eq_card]
  rw [← h2, ← hWe, h1]

end QuantumInvariant
