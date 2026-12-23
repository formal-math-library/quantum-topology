/-
The highest weights of a sum of highest weight modules of finite dimension are dominant.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Highest weights are dominant

Let `ρ` be a module of finite dimension with a basis over the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`, at a parameter that is not a root of unity.  If `ρ` is
the sum of its weight spaces, then the weight `μ` of a singular weight vector `z ≠ 0` is
dominant: for each `i` the vectors `F_i^(t) z` vanish for large `t`, and if `n` is the last `t`
with `F_i^(t) z ≠ 0`, then `0 = E_i F_i^(n + 1) z = [μ i - n] F_i^(n) z`, so `μ i = n`.

## Main results

* `QuantumGroup.nonneg_of_isWeightVector_of_isSingular`: the weight of a singular weight vector
  that is not zero has nonnegative coordinates.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.iSup_weightVectors_eq_top`: a sum of highest
  weight modules is the sum of its weight spaces.
* `QuantumInvariant.IsLinkValue.IsHighestWeightSum.nonneg`: the colours of a sum of highest weight
  modules have nonnegative coordinates.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the weight of a singular weight vector that is not zero has nonnegative coordinates. -/
theorem nonneg_of_isWeightVector_of_isSingular (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {μ : I → ℤ} {z : ι → K} (hz : z ≠ 0)
    (hwt : IsWeightVector C s ρ μ z) (hsing : IsSingular C s ρ z) (i : I) : 0 ≤ μ i := by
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
  have hn0 : (fDiv C s ρ i n).mulVec z ≠ 0 := Nat.find_min hex (by omega)
  rw [hn] at ht₀
  have hX : (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i))).mulVec z =
      ((((s ^ C.index) ^ C.d i : Kˣ)) : K) ^ (μ i) • z := by
    have h := hwt i
    rwa [zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val] at h
  have hX' := mulVec_eq_inv_smul_of_mul_eq_one
    (by rw [← map_mul, Uq.K_neg_mul_K, map_one])
    (zpow_ne_zero _ (Units.ne_zero _)) hX
  rw [← zpow_neg] at hX'
  have key : (eDiv C s ρ i 1 * fDiv C s ρ i (n + 1)).mulVec z =
      qInt ((s ^ C.index) ^ C.d i) (μ i - n) • (fDiv C s ρ i n).mulVec z := by
    rw [eDiv, fDiv, ← map_mul,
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
  rw [← Matrix.mulVec_mulVec, ht₀, Matrix.mulVec_zero] at key
  have hq0 : qInt ((s ^ C.index) ^ C.d i) (μ i - n) = 0 := by
    by_contra h
    exact hn0 ((smul_eq_zero.1 key.symm).resolve_left h)
  by_contra hneg
  refine qInt_ne_zero (v := (s ^ C.index) ^ C.d i) (fun m hm => ?_) (n := μ i - n) (by omega) hq0
  by_contra hm0
  rcases lt_or_gt_of_ne hm0 with hlt | hgt
  · refine pow_d_pow_ne_one hq i (-m).toNat (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hm, inv_one]
  · refine pow_d_pow_ne_one hq i m.toNat (by omega) ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), hm]

/-- A sum of highest weight modules, at a parameter that is not a root of unity, is the sum of
its weight spaces. -/
theorem _root_.QuantumInvariant.IsLinkValue.IsHighestWeightSum.iSup_weightVectors_eq_top
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (h : QuantumInvariant.IsLinkValue.IsHighestWeightSum C s ρ col) :
    ⨆ μ, weightVectors C s ρ μ = ⊤ := by
  classical
  obtain ⟨-, hsum⟩ := h
  choose z hz0 hzsupp hzwt hzsing using fun a => (hsum a).1
  set x : (I → ℤ) → ι → K := fun μ =>
    if h : ∃ a, col a = μ then z (Classical.choose h) else 0 with hxdef
  have hxpos : ∀ (μ : I → ℤ) (h : ∃ a, col a = μ), x μ = z (Classical.choose h) := fun μ h => by
    rw [hxdef]
    exact dif_pos h
  have hxneg : ∀ μ : I → ℤ, (¬ ∃ a, col a = μ) → x μ = 0 := fun μ h => by
    rw [hxdef]
    exact dif_neg h
  have hxsupp : ∀ μ b, col b ≠ μ → x μ b = 0 := by
    intro μ b hb
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsupp _ b (by rw [Classical.choose_spec h]; exact hb)
    · rw [hxneg μ h]
      rfl
  have hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      have h1 := hzwt (Classical.choose h)
      rwa [Classical.choose_spec h] at h1
    · rw [hxneg μ h]
      exact (weightVectors C s ρ μ).zero_mem
  have hxsing : ∀ μ, IsSingular C s ρ (x μ) := by
    intro μ
    by_cases h : ∃ a, col a = μ
    · rw [hxpos μ h]
      exact hzsing _
    · rw [hxneg μ h]
      exact fun i => Matrix.mulVec_zero _
  have hxne : ∀ a, x (col a) ≠ 0 := fun a => by
    rw [hxpos (col a) ⟨a, rfl⟩]
    exact hz0 _
  exact QuantumGroup.iSup_weightVectors_eq_top (A := K) hq (fun μ ν => ⟨_, rfl⟩) hxwt hxsing
    fun a y hy => (hsum a).2 (x (col a)) (hxne a) (hxsupp (col a)) y hy

/-- The colours of a sum of highest weight modules of finite dimension, at a parameter that is
not a root of unity, have nonnegative coordinates: the highest weights are dominant. -/
theorem _root_.QuantumInvariant.IsLinkValue.IsHighestWeightSum.nonneg
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (h : QuantumInvariant.IsLinkValue.IsHighestWeightSum C s ρ col) (a : ι) (i : I) :
    0 ≤ col a i := by
  obtain ⟨z, hz0, -, hzwt, hzsing⟩ := (h.2 a).1
  exact nonneg_of_isWeightVector_of_isSingular hq (h.iSup_weightVectors_eq_top hq) hz0 hzwt
    hzsing i

end QuantumGroup
