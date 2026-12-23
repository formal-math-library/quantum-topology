/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Lemmas.QuantumAffine.ScreeningConverse
import Canon.QuantumGroup.HernandezLeclerc.Category

/-!
# Membership of `C_ℓ` by the q-character

A module is in `C_ℓ` exactly when the dominant monomials of its q-character are monomials in the
variables of `C_ℓ`, provided that these monomials have no other dominant monomial below them, as
for `C_1` in simply laced type.  So `C_ℓ` is closed under subobjects, quotients and extensions.

## Main statements

* `QuantumGroup.QuantumAffine.isInCategoryC_iff_dominant`.
* `QuantumGroup.QuantumAffine.isInCategoryC_iff_of_exact`.
-/

open Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- A polynomial with constant term one is a product of factors `1 - b u`. -/
theorem exists_multiset_eq_prod_one_sub {K : Type*} [Field K] [IsAlgClosed K] {P : K[X]}
    (h : P.coeff 0 = 1) :
    ∃ μ : Multiset Kˣ, P = (μ.map fun b : Kˣ => 1 - Polynomial.C (b : K) * X).prod := by
  have h0 : P ≠ 0 := fun h' => by simp [h'] at h
  obtain ⟨M, hM⟩ := exists_roots_of_monic (Polynomial.monic_mul_leadingCoeff_inv h0)
    (by rw [coeff_mul_C, h, one_mul]; exact inv_ne_zero (leadingCoeff_ne_zero.2 h0))
  refine ⟨M.map (·⁻¹), ?_⟩
  have key : (M.map fun z : Kˣ => X - Polynomial.C (z : K)).prod =
      Polynomial.C (M.map fun z : Kˣ => -(z : K)).prod *
        ((M.map (·⁻¹)).map fun b : Kˣ => 1 - Polynomial.C (b : K) * X).prod := by
    clear hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons z M ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ih]
      rw [show (X - Polynomial.C (z : K)) =
          Polynomial.C (-(z : K)) * (1 - Polynomial.C ((z⁻¹ : Kˣ) : K) * X) by
        rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, Units.mul_inv, map_neg,
          map_neg, Polynomial.C_1]
        ring]
      ring
  have hP : P = Polynomial.C P.leadingCoeff * (P * Polynomial.C P.leadingCoeff⁻¹) := by
    rw [mul_left_comm, ← Polynomial.C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 h0),
      Polynomial.C_1, mul_one]
  rw [hM, key, ← mul_assoc, ← Polynomial.C_mul] at hP
  have h1 : (((M.map (·⁻¹)).map fun b : Kˣ => 1 - Polynomial.C (b : K) * X).prod).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ht
    simp
  have hc := congrArg (Polynomial.coeff · 0) hP
  simp only [h, coeff_C_mul, h1, mul_one] at hc
  rwa [← hc, Polynomial.C_1, one_mul] at hP

/-- The exponent of a variable in a product of variables. -/
theorem sum_variablesAt_apply {I : Type*} [Fintype I] [DecidableEq I] (μ : I → Multiset ℂˣ)
    (i : I) (b : ℂˣ) :
    (∑ j, variablesAt j (μ j)) (i, b) = ((μ i).count b : ℤ) := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · induction μ i using Multiset.induction_on with
    | empty => simp [variablesAt]
    | cons a s ih =>
      simp only [variablesAt, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply] at ih ⊢
      rw [ih, Finsupp.single_apply, Multiset.count_cons, Nat.cast_add, add_comm]
      congr 1
      by_cases hab : b = a
      · simp [hab]
      · rw [if_neg hab, if_neg fun he => hab (congrArg Prod.snd he).symm, Nat.cast_zero]
  · intro j _ hj
    induction μ j using Multiset.induction_on with
    | empty => simp [variablesAt]
    | cons a s ih =>
      simp only [variablesAt, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply] at ih ⊢
      rw [ih, Finsupp.single_eq_of_ne fun he => hj (congrArg Prod.fst he).symm, add_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- The q-character has nonnegative coefficients. -/
theorem coeff_qCharacter_nonneg (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (m : I × ℂˣ →₀ ℤ) : 0 ≤ (qCharacter C q V).coeff m := by
  rw [coeff_qCharacter V.typeOne hq]
  exact Int.natCast_nonneg _

omit [Fintype I] [DecidableEq I] in
/-- A module is the sum of a submodule and the quotient by it. -/
theorem coeff_qCharacter_eq_add (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (W : Submodule (QuantumAffine C q) V) (m : I × ℂˣ →₀ ℤ) :
    (qCharacter C q V).coeff m = (qCharacter C q (V.ofSubmodule hq W)).coeff m +
      (qCharacter C q (V.ofQuotient W)).coeff m := by
  rw [qCharacter_add_of_exact hq (N := V.ofSubmodule hq W) (P := V.ofQuotient W) W.subtype W.mkQ
    W.subtype_injective W.mkQ_surjective (LinearMap.exact_subtype_mkQ W),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [Fintype I] [DecidableEq I] in
/-- A monomial of a subquotient is a monomial of the module. -/
theorem coeff_qCharacter_ne_zero_of_subquotient (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (N : Submodule (QuantumAffine C q) V) (S : Submodule (QuantumAffine C q) (V.ofQuotient N))
    {m : I × ℂˣ →₀ ℤ}
    (h : (qCharacter C q ((V.ofQuotient N).ofSubmodule hq S)).coeff m ≠ 0) :
    (qCharacter C q V).coeff m ≠ 0 := by
  have h1 := coeff_qCharacter_eq_add hq V N m
  have h2 := coeff_qCharacter_eq_add hq (V.ofQuotient N) S m
  have h3 := coeff_qCharacter_nonneg hq (V.ofSubmodule hq N) m
  have h4 := coeff_qCharacter_nonneg hq ((V.ofQuotient N).ofQuotient S) m
  have h5 := coeff_qCharacter_nonneg hq ((V.ofQuotient N).ofSubmodule hq S) m
  omega

omit [Fintype I] [DecidableEq I] in
/-- A monomial of a module is a monomial of one of its composition factors. -/
theorem exists_simple_subquotient_of_coeff_ne_zero (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) {m : I × ℂˣ →₀ ℤ} (h : (qCharacter C q V).coeff m ≠ 0) :
    ∃ (N : Submodule (QuantumAffine C q) V) (S : Submodule (QuantumAffine C q) (V.ofQuotient N)),
      IsSimpleModule (QuantumAffine C q) S ∧
        (qCharacter C q ((V.ofQuotient N).ofSubmodule hq S)).coeff m ≠ 0 := by
  have : IsNoetherian (QuantumAffine C q) V := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨N, hN, hmax⟩ := wellFounded_gt.has_min
    {N : Submodule (QuantumAffine C q) V | (qCharacter C q (V.ofQuotient N)).coeff m ≠ 0}
    ⟨⊥, by
      have h1 := coeff_qCharacter_eq_add hq V ⊥ m
      have h2 : (qCharacter C q (V.ofSubmodule hq ⊥)).coeff m = 0 := by
        rw [coeff_qCharacter (V.ofSubmodule hq ⊥).typeOne hq, Nat.cast_eq_zero,
          Submodule.finrank_eq_zero]
        have : Subsingleton (V.ofSubmodule hq ⊥) :=
          inferInstanceAs (Subsingleton (⊥ : Submodule (QuantumAffine C q) V))
        exact Submodule.eq_bot_of_subsingleton
      show _ ≠ _
      omega⟩
  have : IsArtinian (QuantumAffine C q) (V.ofQuotient N) := isArtinian_of_tower ℂ inferInstance
  have : Nontrivial (V.ofQuotient N) := by
    by_contra hnt
    have := not_nontrivial_iff_subsingleton.1 hnt
    refine hN ?_
    rw [coeff_qCharacter (V.ofQuotient N).typeOne hq, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
    exact Submodule.eq_bot_of_subsingleton
  obtain ⟨S, hS⟩ : ∃ S : Submodule (QuantumAffine C q) (V.ofQuotient N), IsAtom S := by
    obtain ⟨a, ha, -⟩ := IsAtomic.eq_bot_or_exists_atom_le
      (⊤ : Submodule (QuantumAffine C q) (V.ofQuotient N)) |>.resolve_left top_ne_bot
    exact ⟨a, ha⟩
  refine ⟨N, S, isSimpleModule_iff_isAtom.2 hS, ?_⟩
  intro h0
  have h1 := coeff_qCharacter_eq_add hq (V.ofQuotient N) S m
  rw [h0, zero_add] at h1
  set N' : Submodule (QuantumAffine C q) V := S.comap N.mkQ with hN'
  have hlt : N < N' := by
    refine lt_of_le_of_ne (fun v hv => ?_) fun he => hS.1 ?_
    · show N.mkQ v ∈ S
      rw [(Submodule.Quotient.mk_eq_zero N).2 hv |> (fun h => show N.mkQ v = 0 from h)]
      exact zero_mem _
    · rw [eq_bot_iff]
      intro z hz
      obtain ⟨v, rfl⟩ := N.mkQ_surjective z
      have hv : v ∈ N' := hz
      rw [← he] at hv
      exact (Submodule.mem_bot _).2 ((Submodule.Quotient.mk_eq_zero N).2 hv)
  refine hmax N' ?_ hlt
  have he : RepGroup.of C q (V.ofQuotient N') =
      RepGroup.of C q ((V.ofQuotient N).ofQuotient S) := by
    refine RepGroup.of_congr ?_
    refine LinearEquiv.symm ?_
    refine (Submodule.quotEquivOfEq S (N'.map N.mkQ) ?_).trans
      (Submodule.quotientQuotientEquivQuotient N N' hlt.le)
    exact (Submodule.map_comap_eq_of_surjective N.mkQ_surjective S).symm
  obtain ⟨φ, hφ, -⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  show (qCharacter C q (V.ofQuotient N')).coeff m ≠ 0
  rw [← hφ, he, hφ, ← h1]
  exact hN

/-- The monomial of the polynomials of a highest vector of a simple module is on top of its
q-character. -/
theorem exists_hasTopMonomial_of_isHighestLWeightVector (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S]
    {π : I → ℂ[X]} {v : S} (hv : IsHighestLWeightVector C q S π v) :
    ∃ μ : I → Multiset ℂˣ,
      (∀ i, π i = ((μ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * X).prod) ∧
      HasTopMonomial C q (qCharacter C q S) (∑ i, variablesAt i (μ i)) := by
  choose μ hμ using fun i => exists_multiset_eq_prod_one_sub (hv.2.2.2 i).1
  refine ⟨μ, hμ, ?_⟩
  have hcart := cartan_eq_of_isHighestLWeightVector S.typeOne.1 (qPow_sub_inv_ne_zero hq) hμ hv
  obtain ⟨h1, h2⟩ := LoopAction.lSpace_highest
    (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)) C.cartan_diag C.cartan_nonpos C.d_pos
    hq hC.shortStrings hcart (LoopAction.iSup_layer_eq_top _
      (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hcart hv.2.2.1 hv.1
      (isSimple_loopAction S.typeOne.1 (qPow_sub_inv_ne_zero hq)))
  refine ⟨(coeff_qCharacter_highest hC hq S hv.1 hcart hv.2.2.1).1, fun r hr => ?_⟩
  obtain ⟨k, s, hs, he⟩ := h2 _ ((coeff_qCharacter_ne_zero_iff S.typeOne hq r).mp hr)
  exact ⟨s, rootSums_subset_lowerCone C q k s hs, monomialEigen_injective C.d_pos hq he⟩

/-- A module is in `C_ℓ` exactly when the dominant monomials of its q-character are monomials in
the variables of `C_ℓ`, provided that no other dominant monomial lies below one of those. -/
theorem isInCategoryC_iff_dominant (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ}
    {ℓ : ℕ}
    (hkey : ∀ m y : I × ℂˣ →₀ ℤ, (∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ ℓ) →
      y ∈ lowerCone C q → (∀ x, 0 ≤ (m + y) x) →
        ∀ x, (m + y) x ≠ 0 → x ∈ categoryVariables q ξ ℓ)
    (V : TypeOneModule C q) :
    IsInCategoryC C q ξ ℓ V ↔ ∀ m, (qCharacter C q V).coeff m ≠ 0 → IsDominant m →
      ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ ℓ := by
  constructor
  · intro hV m hm hdom
    obtain ⟨N, S, hS, hmS⟩ := exists_simple_subquotient_of_coeff_ne_zero hq V hm
    obtain ⟨π, v, hv, hroot⟩ := hV N S hS
    have : IsSimpleModule (QuantumAffine C q) ((V.ofQuotient N).ofSubmodule hq S) := hS
    obtain ⟨μ, hμ, -, htop⟩ := exists_hasTopMonomial_of_isHighestLWeightVector hC hq
      ((V.ofQuotient N).ofSubmodule hq S) (π := π) (v := v) hv
    obtain ⟨y, hy, rfl⟩ := htop m hmS
    refine hkey _ y (fun x hx => ?_) hy hdom
    obtain ⟨i, b⟩ := x
    rw [sum_variablesAt_apply] at hx
    have hb : b ∈ μ i := Multiset.count_ne_zero.1 (by exact_mod_cast hx)
    obtain ⟨k, hk, hz⟩ := hroot i ((b⁻¹ : ℂˣ) : ℂ) (by
      rw [Polynomial.IsRoot, hμ i, eval_multiset_prod]
      refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨b, hb, rfl⟩, ?_⟩)
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, Units.mul_inv, sub_self])
    refine ⟨k, hk, inv_injective ((Units.ext hz).trans ?_)⟩
    rw [zpow_neg]
  · intro hdom N S hS
    have : IsSimpleModule (QuantumAffine C q) ((V.ofQuotient N).ofSubmodule hq S) := hS
    obtain ⟨R, hR, -, v, hv, -⟩ := exists_hasDrinfeldTuple
      (V := ((V.ofQuotient N).ofSubmodule hq S : Type)) hC hq
      ((V.ofQuotient N).ofSubmodule hq S).typeOne
    obtain ⟨μ, hμ, htop, -⟩ := exists_hasTopMonomial_of_isHighestLWeightVector hC hq
      ((V.ofQuotient N).ofSubmodule hq S) hv
    refine ⟨_, v, hv, fun i z hz => ?_⟩
    rw [Polynomial.IsRoot, hμ i, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
      at hz
    obtain ⟨b, hb, hbz⟩ := Multiset.mem_map.1 hz
    obtain ⟨k, hk, hbk⟩ := hdom _
      (coeff_qCharacter_ne_zero_of_subquotient hq V N S (by rw [htop]; exact one_ne_zero))
      (fun x => Finset.sum_nonneg (s := Finset.univ) (fun j _ => variablesAt_nonneg j (μ j)) x)
      (i, b) (by rw [sum_variablesAt_apply]; exact_mod_cast Multiset.count_ne_zero.2 hb)
    refine ⟨k, hk, ?_⟩
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      sub_eq_zero] at hbz
    rw [zpow_neg, ← hbk]
    exact (Units.inv_eq_of_mul_eq_one_right hbz.symm).symm

omit [Fintype I] [DecidableEq I] in
/-- A category with this criterion is closed under subobjects, quotients and extensions. -/
theorem isInCategoryC_iff_of_exact (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ} {ℓ : ℕ}
    (hiff : ∀ V : TypeOneModule C q, IsInCategoryC C q ξ ℓ V ↔
      ∀ m, (qCharacter C q V).coeff m ≠ 0 → IsDominant m →
        ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ ℓ)
    {N M P : TypeOneModule C q} (f : N →ₗ[QuantumAffine C q] M) (g : M →ₗ[QuantumAffine C q] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    IsInCategoryC C q ξ ℓ M ↔ IsInCategoryC C q ξ ℓ N ∧ IsInCategoryC C q ξ ℓ P := by
  rw [hiff, hiff, hiff]
  have hsum : ∀ m, (qCharacter C q M).coeff m =
      (qCharacter C q N).coeff m + (qCharacter C q P).coeff m := fun m => by
    rw [qCharacter_add_of_exact hq f g hf hg hex, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  refine ⟨fun h => ⟨fun m hm => h m ?_, fun m hm => h m ?_⟩, fun h m hm => ?_⟩
  · have := hsum m
    have := coeff_qCharacter_nonneg hq N m
    have := coeff_qCharacter_nonneg hq P m
    omega
  · have := hsum m
    have := coeff_qCharacter_nonneg hq N m
    have := coeff_qCharacter_nonneg hq P m
    omega
  · rw [hsum] at hm
    by_cases hN : (qCharacter C q N).coeff m = 0
    · exact h.2 m (by omega)
    · exact h.1 m hN

end QuantumGroup.QuantumAffine
