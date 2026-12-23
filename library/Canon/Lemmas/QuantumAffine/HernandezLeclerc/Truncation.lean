/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.TruncationValues
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Membership
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Span

/-!
# Truncated q-characters of `C_1`

The truncation keeps the monomials in the `2n` variables `Y_{i,q^(ξ i)}`, `Y_{i,q^(ξ i + 2)}` and
reads them in the field of the initial seed, at the values `Cluster.lowerValue`,
`Cluster.upperValue`.  A monomial `m ∏ A⁻¹`, `m` in these variables, is kept exactly when every
factor is an `A_{i,q^(ξ i + 1)}`; so the truncation is multiplicative on the q-characters of `C_1`
(Hernandez–Leclerc, Cluster algebras and quantum affine algebras, §6).

## Main definitions

* `QuantumGroup.QuantumAffine.truncatedValue`, `QuantumGroup.QuantumAffine.truncation`.

## Main statements

* `QuantumGroup.QuantumAffine.forall_sub_rootSum_mem_iff`: the kept monomials.
* `QuantumGroup.QuantumAffine.truncation_mul`, `QuantumGroup.QuantumAffine.truncation_eq_sum`.
-/

noncomputable section

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-! ### The kept monomials -/

/-- A sum of root exponents is a combination of the `A_{i,c}`. -/
theorem rootSum_eq_sum_aExponent (s : I × ℂˣ →₀ ℕ) :
    rootSum (fun i j => C.cartan i j) C.d q s = s.sum fun p k => k • aExponent C q p.1 p.2 :=
  rootSum_apply s

/-- **The kept monomials.** A monomial in the variables of `C_1` divided by factors `A` is a
monomial in these variables exactly when the factors are `A_{i, q^(ξ i + 1)}`. -/
theorem forall_sub_rootSum_mem_iff (hq : ¬ IsOfFinOrder q) (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) {ξ : I → ℤ} (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    (hadj : ∀ i j, C.cartan j i < 0 → ξ i ≠ ξ j) {m : I × ℂˣ →₀ ℤ}
    (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) (s : I × ℂˣ →₀ ℕ) :
    (∀ x, (m - rootSum (fun i j => C.cartan i j) C.d q s) x ≠ 0 →
        x ∈ categoryVariables q ξ 1) ↔
      ∃ β : I → ℕ, s = LoopAction.kept (fun k => q ^ (ξ k + 1)) β := by
  classical
  constructor
  · intro h
    have hkey := snd_eq_of_forall_extreme (q := q) hq hξ (s := s) fun {i c z} hc hz h0 => by
      refine (show (i, z) ∈ categoryVariables q ξ 1 from ?_)
      by_cases hmz : m (i, z) = 0
      swap
      · exact hm _ hmz
      refine h (i, z) ?_
      have h2 := le_sum_aExponent_apply (q := q) hd hlaced s (i := i) hz h0
      rw [Finsupp.sub_apply, hmz, rootSum_eq_sum_aExponent]
      have : (0 : ℤ) < s (i, c) := by exact_mod_cast Nat.pos_of_ne_zero hc
      omega
    refine ⟨fun i => s (i, q ^ (ξ i + 1)), Finsupp.ext fun p => ?_⟩
    rw [LoopAction.kept_apply]
    split_ifs with hp
    · rw [show p = (p.1, q ^ (ξ p.1 + 1)) from Prod.ext rfl hp]
    · exact Finsupp.notMem_support_iff.1 fun h' => hp (hkey p h')
  · rintro ⟨β, rfl⟩ x hx
    by_cases hmx : m x = 0
    swap
    · exact hm x hmx
    rw [Finsupp.sub_apply, hmx, zero_sub, neg_ne_zero, rootSum_eq_sum_aExponent, Finsupp.sum,
      Finsupp.finsetSum_apply] at hx
    obtain ⟨p, hp, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hp2 : p.2 = q ^ (ξ p.1 + 1) := by
      by_contra hne
      rw [Finsupp.mem_support_iff, LoopAction.kept_apply, if_neg hne] at hp
      exact hp rfl
    rw [Finsupp.smul_apply] at hpx
    refine mem_categoryVariables_of_aExponent_ne_zero hd hlaced hξ hadj p.1 fun h0 => hpx ?_
    rw [hp2, h0, smul_zero]

/-! ### The truncation -/

section Truncation

variable {n : ℕ}

open Cluster

/-- The value of a monomial in the variables of `C_1` in the field of the initial seed. -/
def truncatedValue (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))
    (e : Fin n × ℂˣ →₀ ℤ) : DoubledField n :=
  ∏ k, lowerValue C.cartan I₀ k ^ e (k, q ^ bipartiteHeight I₀ k) *
    upperValue C.cartan I₀ k ^ e (k, q ^ (bipartiteHeight I₀ k + 2))

open Classical in
/-- The truncation: the sum of the values of the monomials in the variables of `C_1`, with their
coefficients. -/
def truncation (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n)) :
    QCharacterRing (Fin n) →+ DoubledField n :=
  (Finsupp.liftAddHom fun e : Fin n × ℂˣ →₀ ℤ => zmultiplesHom (DoubledField n)
      (if ∀ x, e x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 then
        truncatedValue C q I₀ e else 0)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

variable {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

open Classical in
/-- The truncation of a multiple of a monomial. -/
theorem truncation_single (e : Fin n × ℂˣ →₀ ℤ) (c : ℤ) :
    truncation C q I₀ (single e c) = c •
      if ∀ x, e x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 then
        truncatedValue C q I₀ e else 0 := by
  simp [truncation]

/-- The values of the lower variables are not zero. -/
theorem lowerValue_ne_zero (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n)) (k : Fin n) :
    lowerValue A I₀ k ≠ 0 := by
  refine div_ne_zero (indeterminates_ne_zero _) ?_
  split_ifs
  · exact indeterminates_ne_zero _
  · simpa [neighbourHom] using
      (map_ne_zero_iff _ (injective_neighbourHom A)).2 (MvPolynomial.X_ne_zero (Sum.inr k))

/-- The values of the upper variables are not zero. -/
theorem upperValue_ne_zero (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n)) (k : Fin n) :
    upperValue A I₀ k ≠ 0 := by
  have h := lowerValue_ne_zero A I₀ k
  rw [lowerValue, div_ne_zero_iff] at h
  exact h.2

/-- The two variables at a vertex multiply to the frozen variable. -/
theorem lowerValue_mul_upperValue (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))
    (k : Fin n) : lowerValue A I₀ k * upperValue A I₀ k = indeterminates (Fin.natAdd n k) :=
  div_mul_cancel₀ _ (upperValue_ne_zero A I₀ k)

/-- The values of monomials multiply. -/
theorem truncatedValue_add (a b : Fin n × ℂˣ →₀ ℤ) :
    truncatedValue C q I₀ (a + b) = truncatedValue C q I₀ a * truncatedValue C q I₀ b := by
  rw [truncatedValue, truncatedValue, truncatedValue, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ (lowerValue_ne_zero _ _ _),
    zpow_add₀ (upperValue_ne_zero _ _ _), mul_mul_mul_comm]

/-- The value of the trivial monomial. -/
theorem truncatedValue_zero : truncatedValue C q I₀ 0 = 1 := by
  simp [truncatedValue]

/-- The value of a combination of monomials is a product of powers. -/
theorem truncatedValue_sum_smul {ι : Type*} (s : Finset ι) (β : ι → ℕ)
    (e : ι → (Fin n × ℂˣ →₀ ℤ)) :
    truncatedValue C q I₀ (∑ i ∈ s, β i • e i) = ∏ i ∈ s, truncatedValue C q I₀ (e i) ^ β i := by
  let φ : Multiplicative (Fin n × ℂˣ →₀ ℤ) →* DoubledField n :=
    { toFun := fun a => truncatedValue C q I₀ (Multiplicative.toAdd a)
      map_one' := truncatedValue_zero
      map_mul' := fun a b => truncatedValue_add _ _ }
  change φ (Multiplicative.ofAdd (∑ i ∈ s, β i • e i)) = _
  rw [ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [ofAdd_nsmul, map_pow]; rfl

/-- Neighbours have different heights. -/
theorem bipartiteHeight_ne (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i j : Fin n)
    (h : C.cartan j i < 0) : bipartiteHeight I₀ i ≠ bipartiteHeight I₀ j := by
  have := hI₀ j i h
  rw [bipartiteHeight, bipartiteHeight]
  by_cases hi : i ∈ I₀ <;> by_cases hj : j ∈ I₀ <;> simp_all

/-- The value of a single lower variable. -/
theorem truncatedValue_single_lower (hq : ¬ IsOfFinOrder q) (k : Fin n) :
    truncatedValue C q I₀ (Finsupp.single (k, q ^ bipartiteHeight I₀ k) 1) =
      lowerValue C.cartan I₀ k := by
  have hinj : Function.Injective fun e : ℤ => q ^ e := injective_zpow_iff_not_isOfFinOrder.mpr hq
  rw [truncatedValue, Finset.prod_eq_single k]
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne fun h => ?_, zpow_one, zpow_zero, mul_one]
    have := hinj (congrArg Prod.snd h)
    omega
  · intro l _ hl
    rw [Finsupp.single_eq_of_ne fun h => hl (congrArg Prod.fst h),
      Finsupp.single_eq_of_ne fun h => hl (congrArg Prod.fst h), zpow_zero, zpow_zero, one_mul]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The value of a single upper variable. -/
theorem truncatedValue_single_upper (hq : ¬ IsOfFinOrder q) (k : Fin n) :
    truncatedValue C q I₀ (Finsupp.single (k, q ^ (bipartiteHeight I₀ k + 2)) 1) =
      upperValue C.cartan I₀ k := by
  have hinj : Function.Injective fun e : ℤ => q ^ e := injective_zpow_iff_not_isOfFinOrder.mpr hq
  rw [truncatedValue, Finset.prod_eq_single k]
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne fun h => ?_, zpow_one, zpow_zero, one_mul]
    have := hinj (congrArg Prod.snd h)
    omega
  · intro l _ hl
    rw [Finsupp.single_eq_of_ne fun h => hl (congrArg Prod.fst h),
      Finsupp.single_eq_of_ne fun h => hl (congrArg Prod.fst h), zpow_zero, zpow_zero, one_mul]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- **The value of `A⁻¹`** at a kept point is the root value. -/
theorem truncatedValue_neg_aExponent (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) (k : Fin n) :
    truncatedValue C q I₀ (-aExponent C q k (q ^ (bipartiteHeight I₀ k + 1))) =
      rootValue C.cartan I₀ k := by
  classical
  set c : ℂˣ := q ^ (bipartiteHeight I₀ k + 1) with hc
  have hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j := fun i j h =>
    neg_one_le_cartan_of_isSymmetric hfin hd h
  have hset : (Finset.univ.erase k).filter (fun j => C.cartan j k = -1) =
      neighbourVertices C.cartan k := by
    ext j
    simp only [neighbourVertices, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    constructor
    · omega
    · intro h
      have hne : j ≠ k := by
        rintro rfl
        have := C.cartan_diag j
        omega
      exact ⟨hne, by have := hlaced j k hne; omega⟩
  have hk : -aExponent C q k c +
      (Finsupp.single (k, q ^ bipartiteHeight I₀ k) 1 +
        Finsupp.single (k, q ^ (bipartiteHeight I₀ k + 2)) 1) =
      ∑ j ∈ neighbourVertices C.cartan k, 1 • Finsupp.single (j, c) (1 : ℤ) := by
    rw [aExponent_eq_of_isSymmetric hd hlaced, ← hset, Finset.sum_filter, hc,
      show q ^ (bipartiteHeight I₀ k + 1) * q⁻¹ = q ^ bipartiteHeight I₀ k by
        rw [← zpow_sub_one, add_sub_cancel_right],
      show q ^ (bipartiteHeight I₀ k + 1) * q = q ^ (bipartiteHeight I₀ k + 2) by
        rw [← zpow_add_one, add_assoc]; norm_num]
    simp only [one_smul]
    abel
  have h := congrArg (truncatedValue C q I₀) hk
  rw [truncatedValue_add, truncatedValue_add, truncatedValue_single_lower hq,
    truncatedValue_single_upper hq, truncatedValue_sum_smul, lowerValue_mul_upperValue] at h
  rw [rootValue, eq_div_iff (indeterminates_ne_zero _), h]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [pow_one]
  have hjk : C.cartan j k < 0 := (Finset.mem_filter.1 hj).2
  have hiff := hI₀ j k hjk
  split_ifs with hk0
  · rw [← truncatedValue_single_lower (C := C) (I₀ := I₀) hq, hc]
    congr 4
    simp [bipartiteHeight, hk0, mt hiff.1 (not_not.2 hk0)]
  · rw [← truncatedValue_single_upper (C := C) (I₀ := I₀) hq, hc]
    congr 4
    simp [bipartiteHeight, hk0, hiff.2 hk0]

/-- The factors of a kept monomial are `A_{i, q^(ξ i + 1)}`. -/
theorem exists_eq_kept (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {m : Fin n × ℂˣ →₀ ℤ} (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1)
    {s : Fin n × ℂˣ →₀ ℕ}
    (hs : ∀ x, (m - rootSum (fun i j => C.cartan i j) C.d q s) x ≠ 0 →
      x ∈ categoryVariables q (bipartiteHeight I₀) 1) :
    ∃ β, s = LoopAction.kept (fun k => q ^ (bipartiteHeight I₀ k + 1)) β :=
  (forall_sub_rootSum_mem_iff hq hd (fun _ _ h => neg_one_le_cartan_of_isSymmetric hfin hd h)
    (fun i => by rw [bipartiteHeight]; split_ifs <;> simp) (bipartiteHeight_ne hI₀) hm s).1 hs

/-- **The truncation is multiplicative** on elements all whose monomials are monomials in the
variables of `C_1` times factors `A⁻¹`. -/
theorem truncation_mul (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {P P' : QCharacterRing (Fin n)}
    (hP : ∀ r, P.coeff r ≠ 0 → ∃ m, (∀ x, m x ≠ 0 →
      x ∈ categoryVariables q (bipartiteHeight I₀) 1) ∧ ∃ y ∈ lowerCone C q, r = m + y)
    (hP' : ∀ r, P'.coeff r ≠ 0 → ∃ m, (∀ x, m x ≠ 0 →
      x ∈ categoryVariables q (bipartiteHeight I₀) 1) ∧ ∃ y ∈ lowerCone C q, r = m + y) :
    truncation C q I₀ (P * P') = truncation C q I₀ P * truncation C q I₀ P' := by
  classical
  let S : (Fin n × ℂˣ →₀ ℤ) → Prop := fun m =>
    ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1
  have hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j := fun i j h =>
    neg_one_le_cartan_of_isSymmetric hfin hd h
  have hadd : ∀ a b, S a → S b → S (a + b) := fun a b ha hb x hx => by
    by_cases h : a x = 0
    · exact hb x fun h' => hx (by rw [Finsupp.add_apply, h, h', add_zero])
    · exact ha x h
  have hiff := fun {m : Fin n × ℂˣ →₀ ℤ} (hm : S m) (s : Fin n × ℂˣ →₀ ℕ) =>
    forall_sub_rootSum_mem_iff hq hd hlaced (fun i => by rw [bipartiteHeight]; split_ifs <;> simp)
      (bipartiteHeight_ne hI₀) hm s
  have hsplit : ∀ a b, P.coeff a ≠ 0 → P'.coeff b ≠ 0 → S (a + b) → S a ∧ S b := by
    intro a b ha hb hab
    obtain ⟨m, hm, y, hy, rfl⟩ := hP a ha
    obtain ⟨m', hm', y', hy', rfl⟩ := hP' b hb
    obtain ⟨s, rfl⟩ := exists_finsupp_of_mem_lowerCone hy
    obtain ⟨s', rfl⟩ := exists_finsupp_of_mem_lowerCone hy'
    rw [← rootSum_eq_sum_aExponent, ← rootSum_eq_sum_aExponent, add_add_add_comm, ← neg_add,
      ← map_add, ← sub_eq_add_neg] at hab
    obtain ⟨β, hβ⟩ := (hiff (hadd m m' hm hm') _).1 hab
    have hkept : ∀ t : Fin n × ℂˣ →₀ ℕ, (∀ p, t p ≤ (s + s') p) →
        ∃ γ : Fin n → ℕ,
          t = LoopAction.kept (fun k => q ^ (bipartiteHeight I₀ k + 1)) γ := fun t ht =>
      ⟨fun i => t (i, q ^ (bipartiteHeight I₀ i + 1)), Finsupp.ext fun p => by
        rw [LoopAction.kept_apply]
        split_ifs with hp
        · rw [show p = (p.1, q ^ (bipartiteHeight I₀ p.1 + 1)) from Prod.ext rfl hp]
        · have h := ht p
          rw [hβ, LoopAction.kept_apply, if_neg hp] at h
          exact Nat.le_zero.1 h⟩
    constructor
    · rw [← rootSum_eq_sum_aExponent, ← sub_eq_add_neg]
      exact (hiff hm _).2 (hkept s fun p => Nat.le_add_right _ _)
    · rw [← rootSum_eq_sum_aExponent, ← sub_eq_add_neg]
      exact (hiff hm' _).2 (hkept s' fun p => Nat.le_add_left _ _)
  conv_lhs => rw [← sum_coeff_single P, ← sum_coeff_single P', Finsupp.sum, Finsupp.sum,
    Finset.sum_mul_sum]
  conv_rhs => rw [← sum_coeff_single P, ← sum_coeff_single P', Finsupp.sum, Finsupp.sum]
  simp only [map_sum, single_mul_single, truncation_single]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [smul_mul_smul_comm]
  congr 1
  by_cases hab : S (a + b)
  · obtain ⟨hSa, hSb⟩ :=
      hsplit a b (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) hab
    rw [if_pos hab, if_pos hSa, if_pos hSb, truncatedValue_add]
  · rw [if_neg hab]
    by_cases hSa : S a
    · rw [if_neg (show ¬ S b from fun hSb => hab (hadd a b hSa hSb)), mul_zero]
    · rw [if_neg hSa, zero_mul]

/-- **The truncated character as a sum** over the multiplicities of the kept factors. -/
theorem truncation_eq_sum (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {P : QCharacterRing (Fin n)} {m : Fin n × ℂˣ →₀ ℤ}
    (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1)
    (hP : ∀ r, P.coeff r ≠ 0 → ∃ y ∈ lowerCone C q, r = m + y)
    (S : Finset (mutableLabels n → ℕ)) (h : (mutableLabels n → ℕ) → ℕ)
    (hcoeff : ∀ β : mutableLabels n → ℕ,
      P.coeff (m - rootSum (fun i j => C.cartan i j) C.d q
        (LoopAction.kept (fun k => q ^ (bipartiteHeight I₀ k + 1))
          fun k => β (mutableEquiv n k))) = h β)
    (hh : ∀ β ∉ S, h β = 0) :
    truncation C q I₀ P =
      (∏ k, lowerValue C.cartan I₀ k ^ m (k, q ^ bipartiteHeight I₀ k) *
          upperValue C.cartan I₀ k ^ m (k, q ^ (bipartiteHeight I₀ k + 2))) *
        ∑ β ∈ S, (h β : DoubledField n) *
          ∏ k, rootValue C.cartan I₀ (mutableVertex k) ^ β k := by
  classical
  let M : (mutableLabels n → ℕ) → (Fin n × ℂˣ →₀ ℤ) := fun β =>
    m - rootSum (fun i j => C.cartan i j) C.d q
      (LoopAction.kept (fun k => q ^ (bipartiteHeight I₀ k + 1)) fun k => β (mutableEquiv n k))
  have hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j := fun i j h =>
    neg_one_le_cartan_of_isSymmetric hfin hd h
  have hMinj : Function.Injective M := by
    intro β β' he
    have := LoopAction.kept_injective _
      (rootSum_injective hq C.d_pos hfin.shortStrings (sub_right_injective he))
    exact funext fun k => by
      have h := congrFun this ((mutableEquiv n).symm k)
      rwa [Equiv.apply_symm_apply] at h
  have hMmem : ∀ β x, M β x ≠ 0 → x ∈ categoryVariables q (bipartiteHeight I₀) 1 := fun β =>
    (forall_sub_rootSum_mem_iff hq hd hlaced (fun i => by rw [bipartiteHeight]; split_ifs <;> simp)
      (bipartiteHeight_ne hI₀) hm _).2 ⟨_, rfl⟩
  rw [← sum_coeff_single P, Finsupp.sum, map_sum]
  simp only [truncation_single, smul_ite, smul_zero]
  rw [← Finset.sum_filter, Finset.sum_subset (s₂ := S.image M), Finset.sum_image hMinj.injOn,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [hcoeff, zsmul_eq_mul, Int.cast_natCast, ← mul_assoc,
      mul_comm (∏ k, _ * _) (h β : DoubledField n), mul_assoc]
    congr 1
    change truncatedValue C q I₀ (M β) = truncatedValue C q I₀ m * _
    rw [show M β = m + ∑ k, β (mutableEquiv n k) •
        -aExponent C q k (q ^ (bipartiteHeight I₀ k + 1)) by
      simp only [M, LoopAction.kept, map_sum, rootSum_single, sub_eq_add_neg,
        Finset.sum_neg_distrib, smul_neg]
      rfl, truncatedValue_add, truncatedValue_sum_smul]
    congr 1
    simp only [truncatedValue_neg_aExponent hfin hd hI₀ hq]
    exact Fintype.prod_equiv (mutableEquiv n) _ _ fun k => by rw [mutableVertex_mutableEquiv]
  · intro r hr
    obtain ⟨hr, hrS⟩ := Finset.mem_filter.1 hr
    obtain ⟨y, hy, rfl⟩ := hP r (Finsupp.mem_support_iff.1 hr)
    obtain ⟨s, rfl⟩ := exists_finsupp_of_mem_lowerCone hy
    rw [← rootSum_eq_sum_aExponent, ← sub_eq_add_neg] at hrS hr ⊢
    obtain ⟨β, rfl⟩ := exists_eq_kept hfin hd hI₀ hq hm hrS
    have hβ : β = fun k => β (mutableVertex (mutableEquiv n k)) := by simp
    refine Finset.mem_image.2 ⟨fun k => β (mutableVertex k), ?_, by simp [M]⟩
    by_contra hS
    refine Finsupp.mem_support_iff.1 hr ?_
    rw [hβ, hcoeff fun k => β (mutableVertex k), hh _ hS, Nat.cast_zero]
  · intro r hr hnr
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hr
    rw [Finsupp.notMem_support_iff.1 fun hs => hnr (Finset.mem_filter.2 ⟨hs, hMmem β⟩), zero_smul]

end Truncation

end QuantumGroup.QuantumAffine
