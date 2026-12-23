import Canon.NumberTheory.LocalField.DivisionAlgebra
import Mathlib.Algebra.Central.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification

noncomputable section

open Module WithZero IsLocalRing

namespace DivisionAlgebraSanity

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

private lemma p_mem_nonunits : (p : ℤ_[p]) ∈ nonunits ℤ_[p] :=
  PadicInt.mem_nonunits.2 (by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

/-- The ring of integers of `ℚ_p` for its normalised valuation is `ℤ_p = {‖x‖ ≤ 1}`. -/
theorem padic_mem_valuationSubring_iff (x : ℚ_[p]) :
    x ∈ (Padic.mulValuation (p := p)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, Padic.norm_le_one_iff_val_nonneg]
  by_cases hx : x = 0
  · simp [hx]
  · have hv : Padic.mulValuation x = exp (-x.valuation) := by simp [hx]
    rw [hv, ← exp_zero, exp_le_exp, neg_nonpos]

/-- An unramified extension of discrete valuation rings has ramification index `1`. -/
theorem ramificationIdx_eq_one_of_unramified (A B : Type*) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Algebra A B] [Algebra.EssFiniteType A B] [Algebra.IsUnramifiedAt A (maximalIdeal B)] :
    (maximalIdeal B).ramificationIdx A = 1 :=
  Ideal.ramificationIdx_eq_one _ _

/-- `K` is a central division algebra over itself, of dimension `1`. -/
theorem self_isCentral_finiteDimensional (K : Type*) [Field K] :
    Algebra.IsCentral K K ∧ FiniteDimensional K K ∧ finrank K K = 1 :=
  ⟨inferInstance, inferInstance, finrank_self K⟩

/-- Characterisation: `x ∈ U^n` iff `x ≡ 1` modulo `𝔪^n`. -/
theorem mem_higherUnitGroup_iff (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) (x : Aˣ) :
    x ∈ higherUnitGroup A n ↔ (x : A) - 1 ∈ maximalIdeal A ^ n := by
  simp only [higherUnitGroup, MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← Ideal.Quotient.eq, map_one]

/-- Degenerate case: `U^0 = U = Aˣ`. -/
theorem higherUnitGroup_zero (A : Type*) [CommRing A] [IsLocalRing A] :
    higherUnitGroup A 0 = ⊤ := by
  have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
  ext x
  simp only [Subgroup.mem_top, iff_true, higherUnitGroup, MonoidHom.mem_ker]
  exact Units.ext (Subsingleton.elim _ _)

/-- `U^1` is Mathlib's principal unit group (the kernel of reduction to the
residue field), transported along `A.unitGroup ≃* Aˣ`. -/
theorem higherUnitGroup_one_iff {K : Type*} [Field K] (A : ValuationSubring K)
    (x : A.unitGroup) :
    A.unitGroupMulEquiv x ∈ higherUnitGroup A 1 ↔ (x : Kˣ) ∈ A.principalUnitGroup := by
  rw [mem_higherUnitGroup_iff, pow_one, ValuationSubring.valuation_lt_one_iff,
    ValuationSubring.mem_principalUnitGroup_iff]
  all_goals exact Iff.rfl

/-- Concrete: in `ℤ_p`, the unit `1 - p` lies in `U^1` but not in `U^2`. -/
theorem exists_mem_higherUnitGroup_one_not_two :
    ∃ u : ℤ_[p]ˣ, u ∈ higherUnitGroup ℤ_[p] 1 ∧ u ∉ higherUnitGroup ℤ_[p] 2 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_self_of_mem_nonunits _ (p_mem_nonunits (p := p))
  refine ⟨u, ?_, ?_⟩
  · rw [mem_higherUnitGroup_iff, hu, pow_one, sub_sub_cancel_left, Ideal.neg_mem_iff,
      IsLocalRing.mem_maximalIdeal]
    exact p_mem_nonunits
  · rw [mem_higherUnitGroup_iff, hu, sub_sub_cancel_left, Ideal.neg_mem_iff,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have h0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have h1 : (p : ℤ_[p]) ∣ 1 := by
      rw [pow_two] at h
      exact (mul_dvd_mul_iff_left h0).1 (by simpa using h)
    exact (mem_nonunits_iff.1 p_mem_nonunits) (isUnit_of_dvd_one h1)

/-- Characterisation: `v_D` extends the normalised additive valuation `-log ∘ v` of `K`. -/
theorem extendAddVal_algebraMap {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (D : Type*) [Ring D]
    [Algebra K D] [Nontrivial D] [FiniteDimensional K D] (c : Kˣ) :
    v.extendAddVal D (Units.map (algebraMap K D).toMonoidHom c) = -((log (v c) : ℤ) : ℚ) := by
  have hd : (finrank K D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hc : v c ≠ 0 := by simp
  rw [Valuation.extendAddVal, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Algebra.norm_algebraMap, map_pow,
    log_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp

/-- Concrete: on `ℚ_p × ℚ_p` (dimension `2`), `v_D(p) = 1`, not `2`. -/
theorem extendAddVal_prod_p :
    (Padic.mulValuation (p := p)).extendAddVal (ℚ_[p] × ℚ_[p])
      (Units.map (algebraMap ℚ_[p] (ℚ_[p] × ℚ_[p])).toMonoidHom (Units.mk0 _ p_ne_zero)) = 1 := by
  rw [extendAddVal_algebraMap]
  simp [hp.out.ne_zero]

/-- Sign: on `D = ℚ_p`, `v_D(p) = 1` (positive on the uniformiser). -/
theorem extendAddVal_self_p :
    (Padic.mulValuation (p := p)).extendAddVal ℚ_[p] (Units.mk0 _ p_ne_zero) = 1 := by
  simp [Valuation.extendAddVal, Algebra.norm_self, hp.out.ne_zero]

/-- For `D = K`, the maximal order is the ring of integers `v.integer`. -/
theorem maximalOrder_self {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : v.maximalOrder K = v.integer := by
  rw [Valuation.maximalOrder, Algebra.norm_self]
  exact Subring.closure_eq v.integer

/-- Non-instance: `p⁻¹` is not in the maximal order of `ℚ_p` over itself. -/
theorem inv_p_not_mem_maximalOrder :
    (p : ℚ_[p])⁻¹ ∉ (Padic.mulValuation (p := p)).maximalOrder ℚ_[p] := by
  have hv : Padic.mulValuation (p := p) (p : ℚ_[p])⁻¹ = exp 1 := by simp [hp.out.ne_zero]
  rw [maximalOrder_self, Valuation.mem_integer_iff, hv, ← exp_zero, exp_le_exp]
  norm_num

/-- Test (`D = K` direction): the invariant of `K` over itself is `0`. -/
theorem hasseInvariant_self {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) :
    v.hasseInvariant K = 0 := by
  unfold Valuation.hasseInvariant
  split_ifs with h
  · rw [QuotientAddGroup.eq_zero_iff, Valuation.extendAddVal, finrank_self, Nat.cast_one, div_one]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-log (v (Algebra.norm K (h.2.some.γ : K))), by simp⟩
  · rfl

/-- `[D : K] · inv(D) = 0`: the invariant lies in `[D : K]⁻¹ℤ/ℤ`. -/
theorem finrank_nsmul_hasseInvariant {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (D : Type*)
    [DivisionRing D] [Algebra K D] : finrank K D • v.hasseInvariant D = 0 := by
  unfold Valuation.hasseInvariant
  split_ifs with h
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Valuation.extendAddVal,
      nsmul_eq_mul]
    rcases eq_or_ne (finrank K D) 0 with hd | hd
    · simp [hd]
    · refine AddSubgroup.mem_zmultiples_iff.2
        ⟨-log (v (Algebra.norm K (h.2.some.γ : D))), ?_⟩
      have hd' : (finrank K D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      field_simp
  · simp

/-- Normalisation: the invariant is not taken for a non-surjective (non-normalised) `v`, such as
`v²`; its value is then `0`. -/
theorem hasseInvariant_of_not_surjective {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (D : Type*)
    [DivisionRing D] [Algebra K D] (hv : ¬ Function.Surjective v) : v.hasseInvariant D = 0 := by
  rw [Valuation.hasseInvariant, dif_neg fun h => hv h.1]

/-- Normalisation: the normalised valuation of `ℚ_p` passes the guard of `hasseInvariant`. -/
theorem padic_mulValuation_surjective : Function.Surjective (Padic.mulValuation (p := p)) := by
  intro y
  obtain ⟨q, rfl⟩ := Rat.surjective_padicValuation p y
  exact ⟨q, by rw [← Padic.comap_mulValuation_eq_padicValuation]; rfl⟩

/-- For the trivial valuation on a field `K`, the residue field of `v.valuationSubring` has the
cardinality of `K`. This is the `q` of the Frobenius condition in `Valuation.HasseDatum`. -/
theorem natCard_residueField_one (K : Type*) [Field K] [DecidableEq K] :
    Nat.card (ResidueField (1 : Valuation K ℤᵐ⁰).valuationSubring) = Nat.card K := by
  have hle : ∀ x : K, x ∈ (1 : Valuation K ℤᵐ⁰).valuationSubring := fun x =>
    (Valuation.mem_valuationSubring_iff _ _).2 (Valuation.one_apply_le_one x)
  have hinj : Function.Injective (residue (1 : Valuation K ℤᵐ⁰).valuationSubring) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff] at hx
    by_contra hne
    have hx0 : (x : K) ≠ 0 := fun h => hne (Subtype.ext h)
    exact hx (isUnit_iff_exists_inv.2 ⟨⟨(x : K)⁻¹, hle _⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, residue_surjective⟩)]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv hle)

/-- Inhabited: for `D = K = 𝔽_p` with the trivial valuation (residue field `𝔽_p`, `q = p`),
`L = K` and `γ = 1` form a Hasse datum; the Frobenius condition is Fermat's `x^p = x`. -/
theorem nonempty_hasseDatum_zmod :
    Nonempty (Valuation.HasseDatum (ZMod p) (1 : Valuation (ZMod p) ℤᵐ⁰)) := by
  have hq : Nat.card (ResidueField (1 : Valuation (ZMod p) ℤᵐ⁰).valuationSubring) = p := by
    rw [natCard_residueField_one, Nat.card_zmod]
  refine ⟨⟨⊥, 1, fun x _ y _ => mul_comm x y, ?_, fun x _ _ => ⟨x, ?_⟩, fun x _ => ?_,
    fun x _ _ => ?_⟩⟩
  · rw [Subalgebra.finrank_bot, finrank_self, one_pow]
  · simp [Algebra.norm_self]
  · simp
  · rw [hq, ZMod.pow_card]
    simp [Algebra.norm_self]

/-- Non-instance with an infinite residue field: over `ℚ` with the trivial valuation (`q = 0`)
no Hasse datum exists for `D = ℚ`, since `γ0γ⁻¹ - 0^0 = -1` is a unit. With the identity in
place of the Frobenius (`L = ℚ`, `γ = 1`) one would. -/
theorem isEmpty_hasseDatum_rat_trivial :
    IsEmpty (Valuation.HasseDatum ℚ (1 : Valuation ℚ ℤᵐ⁰)) := by
  refine ⟨fun d => ?_⟩
  have h := d.frobenius 0 d.L.zero_mem (by simp [Algebra.norm_self])
  rw [natCard_residueField_one, Nat.card_eq_zero_of_infinite] at h
  simp [Algebra.norm_self] at h

/-- Non-instance with a finite residue field: over `𝔽_p` with the trivial valuation (`q = p`)
no Hasse datum exists for `D = 𝔽_{p⁴}`. A subfield `L` with `[L : 𝔽_p]² = 4` has `p²` elements,
and they cannot all satisfy `x^p = x`. With the identity in place of the Frobenius the subfield
`𝔽_{p²}` and `γ = 1` would form one. -/
theorem isEmpty_hasseDatum_galoisField :
    IsEmpty (Valuation.HasseDatum (GaloisField p 4) (1 : Valuation (ZMod p) ℤᵐ⁰)) := by
  refine ⟨fun d => ?_⟩
  have hq : Nat.card (ResidueField (1 : Valuation (ZMod p) ℤᵐ⁰).valuationSubring) = p := by
    rw [natCard_residueField_one, Nat.card_zmod]
  have hL : finrank (ZMod p) d.L = 2 := by
    have h := d.finrank_sq
    rw [GaloisField.finrank p (by norm_num)] at h
    exact Nat.pow_left_injective (n := 2) (by norm_num) (h.trans (by norm_num))
  have hfix : ∀ x ∈ d.L, x ^ p = x := by
    intro x hx
    have h := d.frobenius x hx (Valuation.one_apply_le_one _)
    rw [hq, Valuation.one_apply_lt_one_iff, Algebra.norm_eq_zero_iff, sub_eq_zero,
      mul_comm (d.γ : GaloisField p 4) x, mul_assoc, Units.mul_inv, mul_one] at h
    exact h.symm
  have hfin : (d.L : Set (GaloisField p 4)).Finite := Set.toFinite _
  have hsub : hfin.toFinset.val ⊆
      (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 4)).roots := by
    intro x hx
    rw [Finset.mem_val, Set.Finite.mem_toFinset] at hx
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hp.out.one_lt)]
    simp [hfix x hx]
  have h1 := Polynomial.card_le_degree_of_subset_roots hsub
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt, ← Nat.card_eq_card_finite_toFinset,
    SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hL] at h1
  have h2 := hp.out.two_le
  nlinarith

section MaximalOrderSelf

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Characterisation (`D = K`): `x ∈ A_K ↔ v x ≤ 1`. -/
theorem mem_maximalOrder_self_iff (x : K) : x ∈ v.maximalOrder K ↔ v x ≤ 1 := by
  rw [maximalOrder_self]
  exact Valuation.mem_integer_iff v x

/-- For `D = K`, the maximal order `v.maximalOrder K` as `v.valuationSubring` (they have the same
carrier `v.integer`, by `maximalOrder_self`). -/
def maximalOrderSelfHom : v.maximalOrder K →+* v.valuationSubring :=
  (v.maximalOrder K).subtype.codRestrict v.valuationSubring fun x =>
    (Valuation.mem_valuationSubring_iff _ _).2 ((mem_maximalOrder_self_iff v _).1 x.2)

/-- `maximalOrderSelfHom` is onto: every element of `v.valuationSubring` lies in `A_K`. -/
theorem maximalOrderSelfHom_surjective : Function.Surjective (maximalOrderSelfHom v) := by
  intro y
  have hy : (y : K) ∈ v.maximalOrder K := by
    exact (mem_maximalOrder_self_iff v _).2 ((Valuation.mem_valuationSubring_iff _ _).1 y.2)
  exact ⟨⟨y, hy⟩, rfl⟩

/-- Characterisation (`D = K`): `m_K = {x ∈ v.integer | v x < 1}`. -/
theorem mem_maximalOrderIdeal_self_iff (x : v.maximalOrder K) :
    x ∈ v.maximalOrderIdeal K ↔ v (x : K) < 1 := by
  have hle : ∀ y : v.maximalOrder K, v (y : K) ≤ 1 := fun y =>
    (mem_maximalOrder_self_iff v _).1 y.2
  let I : TwoSidedIdeal (v.maximalOrder K) := TwoSidedIdeal.mk' {y | v (y : K) < 1}
    (by simp) (fun hx hy => by simpa using Valuation.map_add_lt v hx hy)
    (fun hx => by simpa using hx)
    (fun {a b} hb => by
      simp only [Set.mem_ofPred_eq, Subring.coe_mul, map_mul] at hb ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle a)) hb)
    (fun {a b} ha => by
      simp only [Set.mem_ofPred_eq, Subring.coe_mul, map_mul] at ha ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle b)) ha)
  constructor
  · intro hx
    have hle' : v.maximalOrderIdeal K ≤ I := by
      rw [Valuation.maximalOrderIdeal, TwoSidedIdeal.span_le]
      intro y hy
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      simpa [Algebra.norm_self] using hy
    have h := hle' hx
    rwa [TwoSidedIdeal.mem_mk'] at h
  · intro hx
    exact TwoSidedIdeal.subset_span (by simpa [Algebra.norm_self] using hx)

/-- For `D = K`: under `maximalOrderSelfHom`, `m_D` corresponds to the maximal ideal of
`v.valuationSubring`. -/
theorem mem_maximalOrderIdeal_self_iff_mem_maximalIdeal (x : v.maximalOrder K) :
    x ∈ v.maximalOrderIdeal K ↔ maximalOrderSelfHom v x ∈ maximalIdeal v.valuationSubring := by
  rw [mem_maximalOrderIdeal_self_iff, ValuationSubring.valuation_lt_one_iff,
    (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]
  rfl

/-- For `D = K`: `k_D` is isomorphic, as a ring, to the residue field of `v.valuationSubring`. -/
theorem nonempty_maximalOrderResidue_self_ringEquiv :
    Nonempty (v.maximalOrderResidue K ≃+* ResidueField v.valuationSubring) := by
  let f := (residue v.valuationSubring).comp (maximalOrderSelfHom v)
  have hf : Function.Surjective f := residue_surjective.comp (maximalOrderSelfHom_surjective v)
  have hker : RingCon.ker f = (v.maximalOrderIdeal K).ringCon := by
    ext x y
    rw [RingCon.ker_apply, TwoSidedIdeal.rel_iff, mem_maximalOrderIdeal_self_iff_mem_maximalIdeal,
      ← residue_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
    exact Iff.rfl
  show Nonempty ((v.maximalOrderIdeal K).ringCon.Quotient ≃+* _)
  rw [← hker]
  exact ⟨RingCon.quotientKerEquivOfSurjective f hf⟩

end MaximalOrderSelf

/-- Concrete: in the maximal order `ℤ_p` of `ℚ_p`, `p ∈ m_D` and `1 ∉ m_D`. -/
theorem p_mem_maximalOrderIdeal_padic :
    (p : (Padic.mulValuation (p := p)).maximalOrder ℚ_[p]) ∈
        (Padic.mulValuation (p := p)).maximalOrderIdeal ℚ_[p] ∧
      (1 : (Padic.mulValuation (p := p)).maximalOrder ℚ_[p]) ∉
        (Padic.mulValuation (p := p)).maximalOrderIdeal ℚ_[p] := by
  rw [mem_maximalOrderIdeal_self_iff, mem_maximalOrderIdeal_self_iff]
  have hv : Padic.mulValuation (p := p) (p : ℚ_[p]) = exp (-1) := by simp [hp.out.ne_zero]
  refine ⟨?_, by simp⟩
  rw [Subring.coe_natCast, hv, ← exp_zero, exp_lt_exp]
  norm_num

/-- Concrete: for `𝔽_p` with the trivial valuation, `k_D = 𝔽_p` has `p` elements. -/
theorem natCard_maximalOrderResidue_zmod :
    Nat.card ((1 : Valuation (ZMod p) ℤᵐ⁰).maximalOrderResidue (ZMod p)) = p := by
  obtain ⟨e⟩ := nonempty_maximalOrderResidue_self_ringEquiv (1 : Valuation (ZMod p) ℤᵐ⁰)
  rw [Nat.card_congr e.toEquiv, natCard_residueField_one, Nat.card_zmod]

/-- Test (`D = K`): the ramification index of `K` over itself is `1`, for every `v`. -/
theorem maximalOrderRamificationIdx_self {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) :
    v.maximalOrderRamificationIdx K = 1 := by
  rw [Valuation.maximalOrderRamificationIdx, AddSubgroup.relIndex_eq_one,
    AddSubgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-log (v (Algebra.norm K (x : K))), ?_⟩
  simp [Valuation.extendAddVal]

/-- Characterisation: `v_D(Dˣ) ⊆ e⁻¹ℤ`, i.e. `e · v_D(x) ∈ ℤ` for every `x ∈ Dˣ`. -/
theorem maximalOrderRamificationIdx_mul_extendAddVal_mem {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) (D : Type*) [Ring D] [Algebra K D] (x : Dˣ) :
    (v.maximalOrderRamificationIdx D : ℚ) * v.extendAddVal D x ∈
      AddSubgroup.zmultiples (1 : ℚ) := by
  have h := AddSubgroup.nsmul_relIndex_mem (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.subset_closure (Set.mem_range_self (f := v.extendAddVal D) x))
  rwa [nsmul_eq_mul] at h

end DivisionAlgebraSanity
