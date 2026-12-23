/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Cone
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Monomials of the categories of Hernandez and Leclerc

The variables of the category `C_ℓ` are the `Y_{i,q^(2k + ξ_i)}`, `k ≤ ℓ`.  For a simply laced
datum, `ξ` equal to `0` and `1` on the two parts of a bipartition and `ℓ = 1`, a dominant monomial
obtained from a monomial in these variables by factors `A⁻¹` is again a monomial in them: the
factors can only be the `A_{i,q^(ξ_i + 1)}⁻¹`.

## Main definitions

* `QuantumGroup.QuantumAffine.categoryVariables`: the variables of `C_ℓ`.
* `QuantumGroup.QuantumAffine.HasTopMonomial`: an element is a monomial plus lower monomials.

## Main statements

* `QuantumGroup.QuantumAffine.snd_eq_of_forall_extreme`.
* `QuantumGroup.QuantumAffine.mem_categoryVariables_of_add_lowerCone`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*}

/-- The variables `Y_{i,q^(2k + ξ_i)}`, `k ≤ ℓ`. -/
def categoryVariables (q : ℂˣ) (ξ : I → ℤ) (ℓ : ℕ) : Set (I × ℂˣ) :=
  {x | ∃ k ≤ ℓ, x.2 = q ^ (2 * (k : ℤ) + ξ x.1)}

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An element of the cone is a negated sum of root exponents, with multiplicities. -/
theorem exists_finsupp_of_mem_lowerCone {y : I × ℂˣ →₀ ℤ} (hy : y ∈ lowerCone C q) :
    ∃ s : I × ℂˣ →₀ ℕ, y = -s.sum fun x n => n • aExponent C q x.1 x.2 := by
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact ⟨Finsupp.single x 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨s, rfl⟩ := hy
    obtain ⟨s', rfl⟩ := hy'
    exact ⟨s + s', by
      rw [Finsupp.sum_add_index' (by simp) (fun x a b => add_nsmul _ a b), neg_add]⟩

/-- Every element of the cone is a sum of negated root exponents of some length. -/
theorem exists_mem_rootSums_of_mem_lowerCone {y : I × ℂˣ →₀ ℤ} (hy : y ∈ lowerCone C q) :
    ∃ k, y ∈ LoopAction.rootSums (fun i j => C.cartan i j) C.d q k := by
  have hadd : ∀ {a : I × ℂˣ →₀ ℤ} {k : ℕ}, a ∈ LoopAction.rootSums (fun i j => C.cartan i j) C.d q k →
      ∀ {l : ℕ} {b : I × ℂˣ →₀ ℤ}, b ∈ LoopAction.rootSums (fun i j => C.cartan i j) C.d q l →
        a + b ∈ LoopAction.rootSums (fun i j => C.cartan i j) C.d q (k + l) := by
    intro a k ha l
    induction l with
    | zero => rintro b rfl; simpa using ha
    | succ l ih =>
      rintro _ ⟨b, hb, i, c, rfl⟩
      exact ⟨a + b, ih hb, i, c, add_sub_assoc' a b _⟩
  induction hy using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    exact ⟨1, 0, rfl, x.1, x.2, (zero_sub _).symm⟩
  | zero => exact ⟨0, rfl⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨k', hk'⟩ := hy'
    exact ⟨k + k', hadd hk hk'⟩

omit [DecidableEq I] in
/-- The off-diagonal entries of a symmetric datum of finite type are `0` or `-1`. -/
theorem neg_one_le_cartan_of_isSymmetric (hC : C.IsFiniteType) (hd : C.IsSymmetric) {i j : I}
    (hij : i ≠ j) : -1 ≤ C.cartan i j := by
  classical
  have h := hC.cartan_mul_cartan_lt_four hij
  have hsym := C.symm i j
  rw [hd i, hd j, Nat.cast_one, one_mul, one_mul] at hsym
  rw [← hsym] at h
  nlinarith [C.cartan_nonpos i j hij]

/-- A root exponent of a simply laced datum. -/
theorem aExponent_eq_of_isSymmetric (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) (i : I) (c : ℂˣ) :
    aExponent C q i c = Finsupp.single (i, c * q⁻¹) 1 + Finsupp.single (i, c * q) 1 -
      ∑ j ∈ Finset.univ.erase i, if C.cartan j i = -1 then Finsupp.single (j, c) 1 else 0 := by
  rw [aExponent, rootExponent, hd i, pow_one]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have h1 := hlaced j i (Finset.ne_of_mem_erase hj)
  have h2 := C.cartan_nonpos j i (Finset.ne_of_mem_erase hj)
  rw [hd j, pow_one]
  rcases (show C.cartan j i = -1 ∨ C.cartan j i = 0 by omega) with h | h
  · rw [h, if_pos rfl]
    simp
  · rw [h, if_neg (by omega)]
    simp

/-- At a point at which a monomial gains nothing from the neighbouring nodes, the root exponents
at `(i, c)` take away at least their multiplicity. -/
theorem le_sum_aExponent_apply (hd : C.IsSymmetric) (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j)
    (s : I × ℂˣ →₀ ℕ) {i : I} {c z : ℂˣ} (hz : z = c * q ∨ z = c * q⁻¹)
    (h0 : ∀ j, s (j, z) = 0) :
    (s (i, c) : ℤ) ≤ (s.sum fun x n => n • aExponent C q x.1 x.2) (i, z) := by
  classical
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  have hval : ∀ x ∈ s.support, (s x • aExponent C q x.1 x.2) (i, z) =
      (s x : ℤ) * ((if (x.1, x.2 * q⁻¹) = (i, z) then 1 else 0) +
        (if (x.1, x.2 * q) = (i, z) then 1 else 0)) := by
    intro x hx
    rw [Finsupp.smul_apply, nsmul_eq_mul, aExponent_eq_of_isSymmetric hd hlaced, Finsupp.sub_apply,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun j _ => ?_, sub_zero]
    split_ifs
    · refine Finsupp.single_eq_of_ne fun he => ?_
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      exact Finsupp.mem_support_iff.1 hx (h0 x.1)
    · rfl
  rw [Finset.sum_congr rfl hval]
  by_cases hc : (i, c) ∈ s.support
  · refine le_trans ?_ (Finset.single_le_sum (fun x _ => mul_nonneg (Int.natCast_nonneg _)
      (by split_ifs <;> norm_num)) hc)
    refine le_mul_of_one_le_right (Int.natCast_nonneg _) ?_
    rcases hz with rfl | rfl <;> simp <;> split_ifs <;> norm_num
  · rw [Finsupp.notMem_support_iff.1 hc, Nat.cast_zero]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (Int.natCast_nonneg _)
      (by split_ifs <;> norm_num)

omit [Fintype I] [DecidableEq I] in
/-- If the neighbour of an extreme factor is always a point of a variable of `C_1` at the same
node, the factors are the `A_{i, q^(ξ i + 1)}`. -/
theorem snd_eq_of_forall_extreme (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ}
    (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1) {s : I × ℂˣ →₀ ℕ}
    (hedge : ∀ {i : I} {c z : ℂˣ}, s (i, c) ≠ 0 → (z = c * q ∨ z = c * q⁻¹) →
      (∀ j, s (j, z) = 0) → ∃ k : ℕ, k ≤ 1 ∧ z = q ^ (2 * (k : ℤ) + ξ i)) :
    ∀ p ∈ s.support, p.2 = q ^ (ξ p.1 + 1) := by
  classical
  have hinj : Function.Injective fun e : ℤ => q ^ e := injective_zpow_iff_not_isOfFinOrder.mpr hq
  -- the points of the factors are powers of `q`
  have hpow : ∀ p ∈ s.support, ∃ e : ℤ, p.2 = q ^ e := by
    intro p hp
    have hnat : Function.Injective fun k : ℕ => p.2 * q ^ (k : ℤ) := fun a b h =>
      Int.natCast_inj.1 (hinj (mul_left_cancel h))
    have hfin : {k : ℕ | p.2 * q ^ (k : ℤ) ∈ s.support.image Prod.snd}.Finite :=
      (s.support.image Prod.snd).finite_toSet.preimage hnat.injOn
    obtain ⟨k, hk, hmax⟩ := Set.exists_max_image _ id hfin
      ⟨0, Finset.mem_image.2 ⟨p, hp, by simp⟩⟩
    obtain ⟨⟨i, c⟩, hic, hce⟩ := Finset.mem_image.1 hk
    obtain ⟨l, -, hl⟩ := hedge (Finsupp.mem_support_iff.1 hic) (Or.inl rfl) fun j => by
      by_contra hj
      have hmem : k + 1 ∈ {k : ℕ | p.2 * q ^ (k : ℤ) ∈ s.support.image Prod.snd} :=
        Finset.mem_image.2 ⟨(j, c * q), Finsupp.mem_support_iff.2 hj, by
          simp only at hce ⊢
          rw [hce, Nat.cast_add, Nat.cast_one, zpow_add, zpow_one, mul_assoc]⟩
      exact absurd (hmax _ hmem) (by simp)
    refine ⟨2 * (l : ℤ) + ξ i - 1 - k, ?_⟩
    simp only at hce
    rw [zpow_sub, zpow_sub, zpow_one, ← hl, hce, mul_inv_cancel_right, mul_inv_cancel_right]
  choose! e he using hpow
  -- the factors are the `A_{i, q^(ξ i + 1)}`
  intro p hp
  obtain ⟨p₁, hp₁, hmax⟩ := Finset.exists_max_image s.support e ⟨p, hp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image s.support e ⟨p, hp⟩
  have hhi : ∀ p₂ ∈ s.support, (∀ p' ∈ s.support, e p' ≤ e p₂) →
      e p₂ + 1 = ξ p₂.1 ∨ e p₂ + 1 = 2 + ξ p₂.1 := by
    intro p₂ hp₂ hmax
    obtain ⟨k, hk, hz⟩ := hedge (i := p₂.1) (c := p₂.2) (Finsupp.mem_support_iff.1 hp₂)
      (Or.inl rfl) fun j => by
        by_contra hj
        have hj' := Finsupp.mem_support_iff.2 hj
        have h := hinj ((he _ hj').symm.trans
          (show p₂.2 * q = q ^ (e p₂ + 1) by rw [zpow_add_one, ← he _ hp₂]))
        have := hmax _ hj'
        omega
    have h := hinj ((show q ^ (e p₂ + 1) = p₂.2 * q by rw [zpow_add_one, ← he _ hp₂]).trans hz)
    interval_cases k <;> simp at h <;> omega
  have hlo : ∀ p₂ ∈ s.support, (∀ p' ∈ s.support, e p₂ ≤ e p') →
      e p₂ - 1 = ξ p₂.1 ∨ e p₂ - 1 = 2 + ξ p₂.1 := by
    intro p₂ hp₂ hmin
    obtain ⟨k, hk, hz⟩ := hedge (i := p₂.1) (c := p₂.2) (Finsupp.mem_support_iff.1 hp₂)
      (Or.inr rfl) fun j => by
        by_contra hj
        have hj' := Finsupp.mem_support_iff.2 hj
        have h := hinj ((he _ hj').symm.trans
          (show p₂.2 * q⁻¹ = q ^ (e p₂ - 1) by rw [zpow_sub_one, ← he _ hp₂]))
        have := hmin _ hj'
        omega
    have h := hinj ((show q ^ (e p₂ - 1) = p₂.2 * q⁻¹ by rw [zpow_sub_one, ← he _ hp₂]).trans hz)
    interval_cases k <;> simp at h <;> omega
  have h1 := hhi p₁ hp₁ hmax
  have h0 := hlo p₀ hp₀ hmin
  have := hξ p₁.1
  have := hξ p₀.1
  have hle := hmax p hp
  have hge := hmin p hp
  rw [he p hp]
  congr 1
  rcases (show e p = 1 ∨ e p = 2 by omega) with h | h
  · have h2 := hlo p hp fun p' hp' => by have := hmin p' hp'; omega
    have := hξ p.1
    omega
  · have h2 := hhi p hp fun p' hp' => by have := hmax p' hp'; omega
    have := hξ p.1
    omega

/-- The root exponent at `(i, q^(ξ i + 1))` lives on the variables of `C_1`. -/
theorem mem_categoryVariables_of_aExponent_ne_zero (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) {ξ : I → ℤ} (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    (hadj : ∀ i j, C.cartan j i < 0 → ξ i ≠ ξ j) (i : I) {x : I × ℂˣ}
    (hA : aExponent C q i (q ^ (ξ i + 1)) x ≠ 0) : x ∈ categoryVariables q ξ 1 := by
  rw [aExponent_eq_of_isSymmetric hd hlaced] at hA
  by_cases h1 : x = (i, q ^ (ξ i + 1) * q⁻¹)
  · subst h1
    exact ⟨0, Nat.zero_le 1, by simp [zpow_add_one]⟩
  by_cases h2 : x = (i, q ^ (ξ i + 1) * q)
  · subst h2
    refine ⟨1, le_rfl, ?_⟩
    show q ^ (ξ i + 1) * q = q ^ (2 * ((1 : ℕ) : ℤ) + ξ i)
    rw [← zpow_add_one, Nat.cast_one]
    congr 1
    omega
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h1,
    Finsupp.single_eq_of_ne h2, zero_add, zero_sub, neg_ne_zero, Finsupp.finsetSum_apply] at hA
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  by_cases hji : C.cartan j i = -1
  swap
  · exact absurd (by rw [if_neg hji]; rfl) hj
  rw [if_pos hji] at hj
  obtain rfl : x = (j, q ^ (ξ i + 1)) := by_contra fun h => hj (Finsupp.single_eq_of_ne h)
  have hne' := hadj i j (by omega)
  rcases hξ i with h | h <;> rcases hξ j with h' | h'
  · exact absurd (h.trans h'.symm) hne'
  · exact ⟨0, Nat.zero_le 1, by simp [h, h']⟩
  · exact ⟨1, le_rfl, by simp [h, h']⟩
  · exact absurd (h.trans h'.symm) hne'

/-- **Dominant monomials of `C_1`.** In a simply laced datum, a dominant monomial which is a
monomial in the variables of `C_1` times factors `A⁻¹` is a monomial in these variables. -/
theorem mem_categoryVariables_of_add_lowerCone (hq : ¬ IsOfFinOrder q) (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) {ξ : I → ℤ} (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    (hadj : ∀ i j, C.cartan j i < 0 → ξ i ≠ ξ j) {m y : I × ℂˣ →₀ ℤ}
    (hm : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) (hy : y ∈ lowerCone C q)
    (hdom : ∀ x, 0 ≤ (m + y) x) {x : I × ℂˣ} (hx : (m + y) x ≠ 0) :
    x ∈ categoryVariables q ξ 1 := by
  classical
  obtain ⟨s, rfl⟩ := exists_finsupp_of_mem_lowerCone hy
  -- the point next to an extreme factor carries a variable of `m`
  have hedge : ∀ {i : I} {c z : ℂˣ}, s (i, c) ≠ 0 → (z = c * q ∨ z = c * q⁻¹) →
      (∀ j, s (j, z) = 0) → ∃ k : ℕ, k ≤ 1 ∧ z = q ^ (2 * (k : ℤ) + ξ i) := by
    intro i c z hc hz h0
    refine hm (i, z) fun h => ?_
    have h1 := hdom (i, z)
    have h2 := le_sum_aExponent_apply (q := q) hd hlaced s (i := i) hz h0
    rw [Finsupp.add_apply, Finsupp.neg_apply, h] at h1
    have : (0 : ℤ) < s (i, c) := by exact_mod_cast Nat.pos_of_ne_zero hc
    omega
  have hkey := snd_eq_of_forall_extreme (q := q) hq hξ (s := s) hedge
  by_cases hmx : m x = 0
  swap
  · exact hm x hmx
  have hne : (s.sum fun p n => n • aExponent C q p.1 p.2) x ≠ 0 := by
    rw [Finsupp.add_apply, Finsupp.neg_apply, hmx, zero_add, neg_ne_zero] at hx
    exact hx
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨p, hp, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply] at hpx
  have hA : aExponent C q p.1 p.2 x ≠ 0 := fun h => hpx (by rw [h, smul_zero])
  rw [hkey p hp] at hA
  exact mem_categoryVariables_of_aExponent_ne_zero hd hlaced hξ hadj p.1 hA

variable (C q) in
/-- `P` is the monomial `m` with coefficient one plus monomials below it. -/
def HasTopMonomial (P : QCharacterRing I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  P.coeff m = 1 ∧ ∀ r, P.coeff r ≠ 0 → ∃ y ∈ lowerCone C q, r = m + y

/-- The unit has the empty monomial on top. -/
theorem hasTopMonomial_one : HasTopMonomial C q (1 : QCharacterRing I) 0 := by
  classical
  refine ⟨by simp [one_def], fun r hr => ⟨0, zero_mem _, ?_⟩⟩
  rw [one_def, coeff_single] at hr
  rw [add_zero]
  exact by_contra fun h => hr (Finsupp.single_eq_of_ne h)

/-- Top monomials add on products. -/
theorem HasTopMonomial.mul (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {P P' : QCharacterRing I}
    {m m' : I × ℂˣ →₀ ℤ} (h : HasTopMonomial C q P m) (h' : HasTopMonomial C q P' m') :
    HasTopMonomial C q (P * P') (m + m') := by
  classical
  refine ⟨?_, fun r hr => ?_⟩
  · rw [coeff_mul_add_of_uniqueAdd (a0 := m) (b0 := m'), h.1, h'.1, mul_one]
    intro a b ha hb he
    obtain ⟨y, hy, rfl⟩ := h.2 a (Finsupp.mem_support_iff.1 ha)
    obtain ⟨y', hy', rfl⟩ := h'.2 b (Finsupp.mem_support_iff.1 hb)
    have h0 : y + y' = 0 :=
      add_left_cancel (a := m + m') (by rw [add_zero, add_add_add_comm]; exact he)
    have hy0 : y = 0 := by_contra fun hne => (rightNegative_of_mem_lowerCone hC hq hy).add_ne_zero
      (rightNegative_of_mem_lowerCone hC hq hy') hne h0
    rw [hy0, zero_add] at h0
    simp [hy0, h0]
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (support_coeff_mul_subset P P' (Finsupp.mem_support_iff.2 hr))
    obtain ⟨y, hy, rfl⟩ := h.2 a (Finsupp.mem_support_iff.1 ha)
    obtain ⟨y', hy', rfl⟩ := h'.2 b (Finsupp.mem_support_iff.1 hb)
    exact ⟨y + y', add_mem hy hy', add_add_add_comm m y m' y'⟩

/-- Top monomials multiply on powers. -/
theorem HasTopMonomial.pow (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {P : QCharacterRing I}
    {m : I × ℂˣ →₀ ℤ} (h : HasTopMonomial C q P m) :
    ∀ n : ℕ, HasTopMonomial C q (P ^ n) (n • m)
  | 0 => by simpa using hasTopMonomial_one
  | n + 1 => by rw [pow_succ, succ_nsmul]; exact (h.pow hC hq n).mul hC hq h

/-- Top monomials add on finite products. -/
theorem hasTopMonomial_prod (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ι : Type*}
    (s : Finset ι) {P : ι → QCharacterRing I} {m : ι → I × ℂˣ →₀ ℤ}
    (h : ∀ a ∈ s, HasTopMonomial C q (P a) (m a)) :
    HasTopMonomial C q (∏ a ∈ s, P a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTopMonomial_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hC hq
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end QuantumGroup.QuantumAffine
