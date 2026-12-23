/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.WeylDenominator

/-!
# From Freudenthal's recursion to Weyl's character formula

Let `C` be a Cartan datum of finite type, `x` a dominant weight and `m z` an invariant function
on the weights, supported below `x` with `m x = 1`.  Suppose that for every positive root `β`
there is a function `T_β` (the trace of `e_β f_β` on the weight space of `x - ν`) with
`T_β ν - T_β (ν - β) = (β, x - ν) m (x - ν)`, such that `2 ∑ T_β ν` is the value of the Casimir
element.  In the group ring of the root lattice the product of `∏ (1 - e^β)` and `∑ m (x - ν) e^ν`
is then killed by the operator `e^ν ↦ -defect (x + ρ) ν e^ν`.  So the product of the alternant of
`ρ` and the character is skew, supported on weights of defect zero against `x + ρ` and has
coefficient one there: it is the alternant of `x + ρ`.

## Main results

* `QuantumGroup.CartanDatum.IsFiniteType.weylCharacter_eq_of_freudenthal`: an invariant character
  with Freudenthal's recursion is the Weyl character.
-/

noncomputable section

open AddMonoidAlgebra Finset

namespace QuantumGroup

namespace CartanDatum

namespace Freudenthal

variable {R P : Type*} [CommRing R] [AddCommGroup P]

/-- The multiplication of the coefficients by a function of the exponent. -/
def weighted (φ : P → R) : AddMonoidAlgebra R P →ₗ[R] AddMonoidAlgebra R P where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun d => φ d * f.coeff d)
    (f.coeff.support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.2
      (right_ne_zero_of_mul h)))
  map_add' f g := AddMonoidAlgebra.ext (Finsupp.ext fun d => by
    simp [Finsupp.ofSupportFinite_coe, mul_add])
  map_smul' r f := AddMonoidAlgebra.ext (Finsupp.ext fun d => by
    simp [Finsupp.ofSupportFinite_coe, mul_left_comm])

omit [AddCommGroup P] in
/-- The coefficients of the weighted element. -/
theorem coeff_weighted (φ : P → R) (f : AddMonoidAlgebra R P) (d : P) :
    (weighted φ f).coeff d = φ d * f.coeff d := rfl

omit [AddCommGroup P] in
/-- The weighted exponential. -/
theorem weighted_single (φ : P → R) (d : P) (r : R) :
    weighted φ (single d r) = single d (φ d * r) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [coeff_weighted, coeff_single, coeff_single]
  rcases eq_or_ne d e with rfl | h <;> simp [*]

/-- The product rule for a weight that is bilinear in the two exponents. -/
theorem weighted_mul {ι : Type*} [Fintype ι] {φ φ₁ φ₂ : P → R} {u v : ι → P → R}
    (h : ∀ a b, φ (a + b) = φ₁ a + φ₂ b + ∑ i, u i a * v i b) (f g : AddMonoidAlgebra R P) :
    weighted φ (f * g) =
      weighted φ₁ f * g + f * weighted φ₂ g + ∑ i, weighted (u i) f * weighted (v i) g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, sum_add_distrib]; ring
  | single d r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, sum_add_distrib]; ring
    | single e s =>
      simp only [weighted_single, single_mul_single, h]
      simp only [← singleAddHom_apply, ← map_sum, ← map_add]
      congr 1
      simp only [add_mul, sum_mul, mul_assoc, mul_left_comm r]

/-- An additive weight of a product of factors `1 - e^p`. -/
theorem weighted_prod_one_sub [DecidableEq P] (φ : P →+ R) (s : Finset P) :
    weighted φ (∏ p ∈ s, (1 - single p (1 : R))) =
      -∑ p ∈ s, φ p • (single p 1 * ∏ q ∈ s.erase p, (1 - single q (1 : R))) := by
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def, weighted_single]
  | insert p s hp ih =>
    have h := weighted_mul (φ := ⇑φ) (φ₁ := ⇑φ) (φ₂ := ⇑φ) (ι := Empty)
      (u := fun i => i.elim) (v := fun i => i.elim) (fun a b => by simp)
      (1 - single p (1 : R)) (∏ q ∈ s, (1 - single q (1 : R)))
    have hone : weighted (⇑φ) (1 - single p (1 : R)) = -(φ p • single p (1 : R)) := by
      rw [map_sub, AddMonoidAlgebra.one_def, weighted_single, weighted_single, smul_single]
      simp
    rw [prod_insert hp, h, hone, ih, sum_insert hp, erase_insert hp]
    have hs : ∀ q ∈ s, single q (1 : R) * ∏ t ∈ (insert p s).erase q, (1 - single t (1 : R)) =
        (1 - single p 1) * (single q 1 * ∏ t ∈ s.erase q, (1 - single t (1 : R))) := fun q hq => by
      rw [erase_insert_of_ne fun e : p = q => hp (e ▸ hq),
        prod_insert fun h' => hp (mem_of_mem_erase h'), mul_left_comm]
    rw [sum_congr rfl fun q hq => congrArg (φ q • ·) (hs q hq)]
    simp only [← mul_smul_comm, ← mul_sum, Fintype.sum_empty, add_zero, neg_mul, mul_neg,
      smul_mul_assoc, neg_add_rev]
    abel

end Freudenthal

open Freudenthal

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The weight of the negative of an element of the root lattice. -/
def negRootWeight (C : CartanDatum I) : (I → ℤ) →+ (I → ℤ) :=
  -AddMonoidHom.mk' C.toWeight C.toWeight_add

/-- The weight of the negative of an element of the root lattice. -/
@[simp]
theorem negWeight_apply (ν : I → ℤ) : C.negRootWeight ν = -C.toWeight ν := rfl

/-- **Freudenthal's recursion gives Weyl's character.**  An invariant element of the group ring
of the weights, supported below a dominant weight `x` with coefficient one there, for which the
traces `T β` satisfy the recursion along the strings of the positive roots and add up to the
value of the Casimir element, is the Weyl character of `x`. -/
theorem IsFiniteType.weylCharacter_eq_of_freudenthal {R : Type*} [CommRing R] [CharZero R]
    (hC : C.IsFiniteType) {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hinv : ∀ i, mapDomain (C.simpleReflection i) χ = χ)
    (hsupp : ∀ z, χ.coeff z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν)
    (hx1 : χ.coeff x = 1) (T : (I → ℤ) → (I → ℤ) → R)
    (hTfin : ∀ β ∈ C.positiveRoots, (Function.support (T β)).Finite)
    (hT : ∀ β ∈ C.positiveRoots, ∀ ν, T β ν - T β (ν - β) =
      (C.form β (x - C.toWeight ν) : R) * (χ.coeff (x - C.toWeight ν) : R))
    (hcas : ∀ ν, ∑ β ∈ hC.finite_positiveRoots.toFinset, 2 * T β ν =
      ((C.defect x ν +
        ∑ β ∈ hC.finite_positiveRoots.toFinset, C.form β (x + (x - C.toWeight ν)) : ℤ) : R) *
          (χ.coeff (x - C.toWeight ν) : R)) :
    C.weylCharacter x = χ := by
  classical
  set S := hC.finite_positiveRoots.toFinset with hS
  have hSpos : ∀ β ∈ S, β ∈ C.positiveRoots := fun β hβ => (Set.Finite.mem_toFinset _).1 hβ
  have hinj : Function.Injective C.negRootWeight := fun a b h =>
    hC.toWeight_injective (neg_injective h)
  have hshift : Function.Injective fun ν : I → ℤ => x + C.negRootWeight ν :=
    (add_right_injective x).comp hinj
  -- the two factors in the group ring of the root lattice
  set χ' : AddMonoidAlgebra ℤ (I → ℤ) :=
    ofCoeff (χ.coeff.comapDomain _ hshift.injOn) with hχ'def
  have hχ'coeff : ∀ ν, χ'.coeff ν = χ.coeff (x - C.toWeight ν) := fun ν => by
    simp [hχ'def, sub_eq_add_neg]
  set D : AddMonoidAlgebra ℤ (I → ℤ) := ∏ β ∈ S, (1 - single β (1 : ℤ)) with hD
  set ψ := mapDomainRingHom ℤ C.negRootWeight with hψ
  have hψcoeff : ∀ (f : AddMonoidAlgebra ℤ (I → ℤ)) y,
      (ψ f).coeff (-C.toWeight y) = f.coeff y := fun f y =>
    Finsupp.mapDomain_apply hinj f.coeff y
  have hψrange : ∀ (f : AddMonoidAlgebra ℤ (I → ℤ)) z, (ψ f).coeff z ≠ 0 →
      ∃ y, z = -C.toWeight y := fun f z hz => by
    by_contra hcon
    exact hz (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hcon ⟨y, hy.symm⟩)
  have hDψ : C.weylAlternant C.rho = single C.rho 1 * ψ D := by
    rw [hC.weylAlternant_rho_eq_prod, hD, map_prod]
    refine congrArg _ (prod_congr rfl fun β _ => ?_)
    rw [hψ, map_sub, map_one]
    simp
  have hDsupp : ∀ ν, D.coeff ν ≠ 0 → C.defect C.rho ν = 0 := by
    intro ν hν
    have := hC.finite_weylGroup
    have : Fintype C.weylGroup := Fintype.ofFinite _
    have h1 : (C.weylAlternant C.rho).coeff (C.rho - C.toWeight ν) = D.coeff ν := by
      rw [hDψ, coeff_single_mul_apply, one_mul, ← hψcoeff D ν]
      congr 1
      abel
    rw [← h1, C.weylAlternant_eq_sum, coeff_sum, Finsupp.finsetSum_apply] at hν
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hν
    rw [coeff_single, Finsupp.single_apply] at hw
    obtain ⟨ν', h2, h3⟩ := C.exists_apply_sub_toWeight w.2 C.rho 0
    rw [toWeight_zero, sub_zero] at h2
    have h4 : ν' = ν := hC.toWeight_injective (sub_right_injective
      (h2.symm.trans (by_contra fun hne => hw (if_neg hne))))
    rw [← h4, h3, defect_zero]
  -- nonnegative exponents
  have hnn : ∀ ν, χ'.coeff ν ≠ 0 → 0 ≤ ν := fun ν hν => by
    rw [hχ'coeff] at hν
    obtain ⟨ν', h0, h1⟩ := hsupp _ hν
    rwa [hC.toWeight_injective (sub_right_injective h1)]
  have hDnn : ∀ ν, D.coeff ν ≠ 0 → 0 ≤ ν ∧ (ν = 0 → D.coeff ν = 1) := by
    intro ν hν
    rw [hD, prod_sub, coeff_sum, Finsupp.finsetSum_apply] at hν ⊢
    have hterm : ∀ t ∈ S.powerset, ((-1) ^ t.card * (∏ _β ∈ S \ t, (1 : AddMonoidAlgebra ℤ (I → ℤ)))
        * ∏ β ∈ t, single β (1 : ℤ)).coeff ν = if ∑ β ∈ t, β = ν then (-1) ^ t.card else 0 := by
      intro t _
      rw [prod_const_one, mul_one, AddMonoidAlgebra.prod_single, prod_const_one,
        show ((-1) ^ t.card : AddMonoidAlgebra ℤ (I → ℤ)) = single 0 ((-1) ^ t.card) by
          rw [← map_one (singleZeroRingHom : ℤ →+* AddMonoidAlgebra ℤ (I → ℤ)), ← map_neg,
            ← map_pow]; rfl,
        single_mul_single, zero_add, mul_one, coeff_single, Finsupp.single_apply]
    rw [sum_congr rfl hterm] at hν ⊢
    obtain ⟨t, ht, htν⟩ := exists_ne_zero_of_sum_ne_zero hν
    have htS : ∀ β ∈ t, (0 : I → ℤ) ≤ β := fun β hβ => (hSpos β (mem_powerset.1 ht hβ)).2
    have htsum : ∑ β ∈ t, β = ν := by_contra fun hne => htν (if_neg hne)
    refine ⟨htsum ▸ sum_nonneg htS, fun h0 => ?_⟩
    subst h0
    rw [sum_eq_single (∅ : Finset (I → ℤ))]
    · simp
    · intro t' ht' hne
      refine if_neg fun hsum => hne (eq_empty_of_forall_notMem fun β hβ => ?_)
      exact ne_zero_of_mem_roots (hSpos β (mem_powerset.1 ht' hβ)).1
        ((sum_eq_zero_iff_of_nonneg fun γ hγ => (hSpos γ (mem_powerset.1 ht' hγ)).2).1 hsum β hβ)
    · simp
  -- the product is killed by the norm operator
  set u : (I → ℤ) → ℤ := fun ν => C.rootNorm ν - 2 * C.form ν (x + C.rho) with hu
  set DR : AddMonoidAlgebra R (I → ℤ) := mapRingHom _ (Int.castRingHom R) D with hDR
  set χR : AddMonoidAlgebra R (I → ℤ) := mapRingHom _ (Int.castRingHom R) χ' with hχR
  have hχRcoeff : ∀ ν, χR.coeff ν = (χ.coeff (x - C.toWeight ν) : R) := fun ν => by
    rw [hχR, coeff_mapRingHom, hχ'coeff]
    rfl
  set Dβ : (I → ℤ) → AddMonoidAlgebra R (I → ℤ) :=
    fun β => ∏ q ∈ S.erase β, (1 - single q (1 : R)) with hDβ
  have hDRprod : DR = ∏ β ∈ S, (1 - single β (1 : R)) := by
    rw [hDR, hD, map_prod]
    exact prod_congr rfl fun β _ => by simp
  have hDsplit : ∀ β ∈ S, (1 - single β (1 : R)) * Dβ β = DR := fun β hβ => by
    rw [hDRprod, hDβ]
    exact mul_prod_erase S (fun q => 1 - single q (1 : R)) hβ
  have hex : ∀ β, ∃ f : AddMonoidAlgebra R (I → ℤ), β ∈ S → ∀ ν, f.coeff ν = T β ν := fun β => by
    by_cases hβ : β ∈ S
    · exact ⟨ofCoeff (Finsupp.ofSupportFinite (T β) (hTfin β (hSpos β hβ))), fun _ ν => rfl⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose Tser hTser using hex
  have hstring : ∀ β ∈ S, (1 - single β (1 : R)) * Tser β =
      weighted (fun ν => (C.form β (x - C.toWeight ν) : R)) χR := fun β hβ => by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul,
      hTser β hβ, hTser β hβ, coeff_weighted, hχRcoeff, ← hT β (hSpos β hβ), neg_add_eq_sub]
  have hrec : weighted (fun ν => ((C.rootNorm ν - 2 * C.form ν x : ℤ) : R)) χR =
      weighted (fun ν => ((∑ β ∈ S, C.form β (x + (x - C.toWeight ν)) : ℤ) : R)) χR -
        2 * ∑ β ∈ S, Tser β := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    have h1 : (2 * ∑ β ∈ S, Tser β).coeff ν = ∑ β ∈ S, 2 * T β ν := by
      rw [two_mul, coeff_add, Finsupp.add_apply, coeff_sum, Finsupp.finsetSum_apply,
        ← sum_add_distrib]
      exact sum_congr rfl fun β hβ => by rw [hTser β hβ, two_mul]
    rw [coeff_weighted, coeff_sub, Finsupp.sub_apply, coeff_weighted, h1, hcas ν, hχRcoeff,
      defect]
    push_cast
    ring
  have hρcoord : weighted (fun ν => ((C.rootNorm ν - 2 * C.form ν C.rho : ℤ) : R)) DR = 0 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [coeff_weighted, hDR, coeff_mapRingHom]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hν : D.coeff ν = 0
    · simp [hν]
    · have h := hDsupp ν hν
      rw [defect] at h
      rw [show C.rootNorm ν - 2 * C.form ν C.rho = 0 by linarith, Int.cast_zero, zero_mul]
  have hgrad : ∑ i, weighted (fun ν => -2 * ((C.d i * ν i : ℤ) : R)) DR *
      weighted (fun ν => (((x - C.toWeight ν) i : ℤ) : R)) χR =
        2 * ∑ β ∈ S, single β (1 : R) * Dβ β *
          weighted (fun ν => (C.form β (x - C.toWeight ν) : R)) χR := by
    have hcoord : ∀ i, weighted (fun ν => -2 * ((C.d i * ν i : ℤ) : R)) DR =
        -∑ β ∈ S, (-2 * ((C.d i * β i : ℤ) : R)) • (single β (1 : R) * Dβ β) := fun i => by
      let φ : (I → ℤ) →+ R :=
        { toFun := fun ν => -2 * ((C.d i * ν i : ℤ) : R)
          map_zero' := by simp
          map_add' := fun a b => by simp [mul_add] }
      rw [hDRprod, hDβ]
      exact weighted_prod_one_sub φ S
    simp_rw [hcoord]
    simp only [neg_mul, sum_mul, smul_mul_assoc, mul_sum, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    simp only [neg_smul, neg_neg, mul_neg, ← mul_smul_comm]
    rw [← mul_sum, mul_left_comm, two_mul (weighted _ χR)]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, coeff_weighted, coeff_add,
      Finsupp.add_apply, smul_eq_mul, form, Int.cast_sum, Int.cast_mul, sum_mul,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hlin : ∀ ν, 2 * C.form ν C.rho = ∑ β ∈ S, C.form β (C.toWeight ν) := fun ν => by
    have h := hC.toWeight_finsum_positiveRoots
    rw [finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots, ← hS,
      show C.toWeight (∑ β ∈ S, β) = ∑ β ∈ S, C.toWeight β from
        map_sum (AddMonoidHom.mk' C.toWeight C.toWeight_add) _ _] at h
    have h2 : C.form ν (2 • C.rho) = 2 * C.form ν C.rho := by
      rw [two_nsmul, form_add_right, two_mul]
    rw [← h2, ← h, show C.form ν (∑ β ∈ S, C.toWeight β) = ∑ β ∈ S, C.form ν (C.toWeight β) from
      map_sum (AddMonoidHom.mk' (C.form ν) (C.form_add_right ν)) _ _]
    exact sum_congr rfl fun β _ => C.form_toWeight_comm ν β
  have hkill : weighted (fun ν => (u ν : R)) (DR * χR) = 0 := by
    have hsplitρ : weighted (fun ν => ((C.rootNorm ν - 2 * C.form ν x : ℤ) : R) -
        2 * (C.form ν C.rho : R)) χR =
          weighted (fun ν => ((C.rootNorm ν - 2 * C.form ν x : ℤ) : R)) χR -
            weighted (fun ν => 2 * (C.form ν C.rho : R)) χR :=
      AddMonoidAlgebra.ext (Finsupp.ext fun ν => by simp [coeff_weighted, sub_mul])
    rw [weighted_mul (φ₁ := fun ν => ((C.rootNorm ν - 2 * C.form ν C.rho : ℤ) : R))
      (φ₂ := fun ν => ((C.rootNorm ν - 2 * C.form ν x : ℤ) : R) - 2 * (C.form ν C.rho : R))
      (u := fun i ν => -2 * ((C.d i * ν i : ℤ) : R))
      (v := fun i ν => (((x - C.toWeight ν) i : ℤ) : R)) (fun a b => ?_), hρcoord, zero_mul,
      zero_add, hsplitρ, hrec, hgrad]
    · have hfinal : ∑ β ∈ S, weighted (fun ν => (C.form β (x - C.toWeight ν) : R)) χR * 2 =
          weighted (fun ν => ((∑ β ∈ S, C.form β (x + (x - C.toWeight ν)) : ℤ) : R)) χR -
            weighted (fun ν => 2 * (C.form ν C.rho : R)) χR := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
        simp only [mul_two, coeff_sum, Finsupp.finsetSum_apply, coeff_add, Finsupp.add_apply,
          coeff_sub, Finsupp.sub_apply, coeff_weighted]
        have h : ((2 * C.form ν C.rho : ℤ) : R) = ((∑ β ∈ S, C.form β (C.toWeight ν) : ℤ) : R) :=
          congrArg _ (hlin ν)
        push_cast at h ⊢
        rw [h, sum_mul, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun β _ => ?_
        rw [form_add_right, form_sub_right]
        push_cast
        ring
      have hpieces : DR * (2 * ∑ β ∈ S, Tser β) =
          DR * ∑ β ∈ S, weighted (fun ν => (C.form β (x - C.toWeight ν) : R)) χR * 2 +
            2 * ∑ β ∈ S, single β (1 : R) * Dβ β *
              weighted (fun ν => (C.form β (x - C.toWeight ν) : R)) χR := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun β hβ => ?_
        rw [← hstring β hβ, ← hDsplit β hβ]
        ring
      rw [hfinal] at hpieces
      linear_combination -hpieces
    · simp only [hu, rootNorm_add, form_add_left, form_add_right]
      have h : (-2 : R) * (C.form a (x - C.toWeight b) : R) =
          ∑ i, -2 * ((C.d i * a i : ℤ) : R) * (((x - C.toWeight b) i : ℤ) : R) := by
        simp only [form, Int.cast_sum, mul_sum]
        exact sum_congr rfl fun i _ => by push_cast; ring
      rw [← h, form_sub_right]
      push_cast
      ring
  have hzero : ∀ ν, (D * χ').coeff ν ≠ 0 → 0 ≤ ν ∧ C.defect (x + C.rho) ν = 0 := by
    intro ν hν
    constructor
    · obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.1
        (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hν))
      exact add_nonneg (hDnn a (Finsupp.mem_support_iff.1 ha)).1
        (hnn c (Finsupp.mem_support_iff.1 hc))
    · have h := congrArg (fun f : AddMonoidAlgebra R (I → ℤ) => f.coeff ν) hkill
      simp only [coeff_weighted, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, hDR, hχR, ← map_mul, coeff_mapRingHom, eq_intCast] at h
      rw [← Int.cast_mul, Int.cast_eq_zero, mul_eq_zero, or_iff_left hν, hu] at h
      rw [defect]
      linarith
  have hlead : (D * χ').coeff 0 = 1 := by
    have hD0 : D.coeff 0 = 1 := by
      by_cases h : D.coeff 0 = 0
      · exfalso
        have h1 : (C.weylAlternant C.rho).coeff C.rho = D.coeff 0 := by
          rw [hDψ, coeff_single_mul_apply, one_mul, ← hψcoeff D 0, toWeight_zero]
          simp
        rw [h, coeff_weylAlternant_self hC hC.weylLowers (z := C.rho) fun _ => Int.one_pos] at h1
        exact one_ne_zero h1
      · exact (hDnn 0 h).2 rfl
    have hχ0 : χ'.coeff 0 = 1 := by rw [hχ'coeff, toWeight_zero, sub_zero, hx1]
    rw [coeff_mul, Finsupp.sum, sum_eq_single 0]
    · rw [Finsupp.sum, sum_eq_single 0]
      · simp [hD0, hχ0]
      · intro b hb hne
        simp [hne]
      · intro hb
        simp [Finsupp.notMem_support_iff.1 hb]
    · intro a ha hne
      rw [Finsupp.sum]
      refine sum_eq_zero fun b hb => ?_
      rw [if_neg fun h => hne ?_]
      exact le_antisymm ((le_add_iff_nonneg_right a).2 (hnn b (Finsupp.mem_support_iff.1 hb))
        |>.trans_eq h) (hDnn a (Finsupp.mem_support_iff.1 ha)).1
    · intro ha
      simp [Finsupp.notMem_support_iff.1 ha]
  -- back to the weights
  have hχψ : single x 1 * ψ χ' = χ := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun z => ?_)
    rw [coeff_single_mul_apply, one_mul]
    by_cases hz : ∃ ν, -x + z = -C.toWeight ν
    · obtain ⟨ν, hν⟩ := hz
      rw [hν, hψcoeff, hχ'coeff, sub_eq_add_neg, ← hν, add_neg_cancel_left]
    · rw [not_exists] at hz
      rw [not_ne_iff.1 fun h => (hψrange χ' _ h).elim fun y hy => hz y hy]
      by_contra h
      obtain ⟨ν, -, rfl⟩ := hsupp z (Ne.symm h)
      exact hz ν (by abel)
  have hprod : C.weylAlternant C.rho * χ = single (x + C.rho) 1 * ψ (D * χ') := by
    rw [hDψ, ← hχψ, map_mul, mul_mul_mul_comm, single_mul_single, mul_one, add_comm C.rho x]
  refine weylCharacter_eq_of_weylAlternant_mul_eq C hC.weylAlternant_rho_ne_zero
    (eq_weylAlternant hC hC.weylLowers hx _ (fun i => ?_) (fun z hz => ?_) ?_)
  · obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← hφ, map_mul, hφ, hφ, hinv i, hC.weylAlternant_rho_eq_weylDenominator,
      hC.mapDomain_simpleReflection_weylDenominator i, neg_mul]
  · rw [Finsupp.mem_support_iff, hprod, coeff_single_mul_apply, one_mul] at hz
    obtain ⟨ν, hν⟩ := hψrange _ _ hz
    rw [hν, hψcoeff] at hz
    refine ⟨ν, (hzero ν hz).1, ?_, (hzero ν hz).2⟩
    rw [sub_eq_add_neg, ← hν, add_neg_cancel_left]
  · rw [hprod, coeff_single_mul_apply, one_mul, neg_add_cancel, ← neg_zero, ← C.toWeight_zero,
      hψcoeff, hlead]

end CartanDatum

end QuantumGroup

end
