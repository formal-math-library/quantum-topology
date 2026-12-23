/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.FundamentalRing
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumAffine.TrivialModule

/-!
# Modules with the q-character of a simple module

A module with the q-character of a simple module is isomorphic to it, and one with q-character
`1` is trivial.  The tensor factors of a module of `C_ℓ` are in `C_ℓ`.

## Main statements

* `QuantumGroup.QuantumAffine.nonempty_equiv_of_qCharacter_eq`.
* `QuantumGroup.QuantumAffine.isTrivialModule_of_qCharacter_eq_one`.
* `QuantumGroup.QuantumAffine.isInCategoryC_of_isTensorProduct`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A simple module has a highest vector whose monomial is dominant and on top of the
q-character. -/
theorem exists_highest_hasTopMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S] :
    ∃ (m : I × ℂˣ →₀ ℤ) (v : S), IsDominant m ∧ v ≠ 0 ∧
      (∀ y, (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y v =
        monomialEigen C.d q m y • v) ∧
      (∀ i n, x C q 1 i n • v = 0) ∧ HasTopMonomial C q (qCharacter C q S) m := by
  obtain ⟨m, v, hm, hv0, hv, hvp⟩ := exists_highest_monomial hC hq S
  obtain ⟨-, h2⟩ := LoopAction.lSpace_highest
    (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)) C.cartan_diag C.cartan_nonpos C.d_pos
    hq hC.shortStrings hv (LoopAction.iSup_layer_eq_top _
      (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hv hvp hv0
      (isSimple_loopAction S.typeOne.1 (qPow_sub_inv_ne_zero hq)))
  refine ⟨m, v, fun x => hm x, hv0, hv, hvp,
    (coeff_qCharacter_highest hC hq S hv0 hv hvp).1, fun r hr => ?_⟩
  obtain ⟨k, s, hs, he⟩ := h2 _ ((coeff_qCharacter_ne_zero_iff S.typeOne hq r).mp hr)
  exact ⟨s, rootSums_subset_lowerCone C q k s hs, monomialEigen_injective C.d_pos hq he⟩

/-- Two top monomials, each in the support of the other element, are equal. -/
theorem HasTopMonomial.eq_of_coeff_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {P Q : QCharacterRing I} {m m' : I × ℂˣ →₀ ℤ} (hP : HasTopMonomial C q P m)
    (hQ : HasTopMonomial C q Q m') (h : P.coeff m' ≠ 0) (h' : Q.coeff m ≠ 0) : m = m' := by
  obtain ⟨y, hy, rfl⟩ := hP.2 m' h
  obtain ⟨y', hy', he⟩ := hQ.2 m h'
  have h0 : y + y' = 0 := by
    rw [add_assoc] at he
    exact add_left_cancel (he.symm.trans (add_zero m).symm)
  have hy0 : y = 0 := by_contra fun hne => (rightNegative_of_mem_lowerCone hC hq hy).add_ne_zero
    (rightNegative_of_mem_lowerCone hC hq hy') hne h0
  rw [hy0, add_zero]

/-- Simple modules with the same top monomial are isomorphic. -/
theorem nonempty_equiv_of_hasTopMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (S T : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S]
    [IsSimpleModule (QuantumAffine C q) T] {m : I × ℂˣ →₀ ℤ}
    (hS : HasTopMonomial C q (qCharacter C q S) m)
    (hT : HasTopMonomial C q (qCharacter C q T) m) :
    Nonempty (S ≃ₗ[QuantumAffine C q] T) := by
  obtain ⟨a, v, -, hv0, hv, hvp, ha⟩ := exists_highest_hasTopMonomial hC hq S
  obtain ⟨b, w, -, hw0, hw, hwp, hb⟩ := exists_highest_hasTopMonomial hC hq T
  obtain rfl : m = a := hS.eq_of_coeff_ne_zero hC hq ha (by rw [ha.1]; exact one_ne_zero)
    (by rw [hS.1]; exact one_ne_zero)
  obtain rfl : m = b := hT.eq_of_coeff_ne_zero hC hq hb (by rw [hb.1]; exact one_ne_zero)
    (by rw [hT.1]; exact one_ne_zero)
  exact nonempty_equiv_of_highest hC.shortStrings hq S T hv0 hw0 hv hw hvp hwp

omit [Fintype I] [DecidableEq I] in
/-- Isomorphic modules have the same q-character. -/
theorem qCharacter_congr (hq : ¬ IsOfFinOrder q) {N M : TypeOneModule C q}
    (e : N ≃ₗ[QuantumAffine C q] M) : qCharacter C q N = qCharacter C q M := by
  obtain ⟨φ, hφ, -⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  rw [← hφ, ← hφ, RepGroup.of_congr e]

/-- A module with q-character zero is zero. -/
theorem subsingleton_of_qCharacter_eq_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) (h : qCharacter C q V = 0) : Subsingleton V := by
  by_contra hne
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 hne
  have : IsArtinian (QuantumAffine C q) V := isArtinian_of_tower ℂ inferInstance
  obtain ⟨S, hS, -⟩ := IsAtomic.eq_bot_or_exists_atom_le
    (⊤ : Submodule (QuantumAffine C q) V) |>.resolve_left top_ne_bot
  have : IsSimpleModule (QuantumAffine C q) (V.ofSubmodule hq S) := isSimpleModule_iff_isAtom.2 hS
  obtain ⟨m, -, -, -, -, -, hm⟩ := exists_highest_hasTopMonomial hC hq (V.ofSubmodule hq S)
  have h1 := coeff_qCharacter_eq_add hq V S m
  have h2 := coeff_qCharacter_nonneg hq (V.ofQuotient S) m
  rw [h, hm.1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  omega

/-- A module with the q-character of a simple module is isomorphic to it. -/
theorem nonempty_equiv_of_qCharacter_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (V S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S]
    (h : qCharacter C q V = qCharacter C q S) : Nonempty (V ≃ₗ[QuantumAffine C q] S) := by
  obtain ⟨m, -, -, -, -, -, hm⟩ := exists_highest_hasTopMonomial hC hq S
  obtain ⟨N, R, hR, hRm⟩ := exists_simple_subquotient_of_coeff_ne_zero hq V (m := m)
    (by rw [h, hm.1]; exact one_ne_zero)
  have : IsSimpleModule (QuantumAffine C q) ((V.ofQuotient N).ofSubmodule hq R) := hR
  obtain ⟨m', -, -, -, -, -, hm'⟩ :=
    exists_highest_hasTopMonomial hC hq ((V.ofQuotient N).ofSubmodule hq R)
  obtain rfl : m = m' := hm.eq_of_coeff_ne_zero hC hq hm'
    (h ▸ coeff_qCharacter_ne_zero_of_subquotient hq V N R (by rw [hm'.1]; exact one_ne_zero)) hRm
  obtain ⟨e⟩ := nonempty_equiv_of_hasTopMonomial hC hq _ S hm' hm
  have hzero : qCharacter C q (V.ofSubmodule hq N) = 0 ∧
      qCharacter C q ((V.ofQuotient N).ofQuotient R) = 0 := by
    constructor <;> refine AddMonoidAlgebra.ext (Finsupp.ext fun r => ?_) <;>
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    all_goals
      have h1 := coeff_qCharacter_eq_add hq V N r
      have h2 := coeff_qCharacter_eq_add hq (V.ofQuotient N) R r
      have h3 := coeff_qCharacter_nonneg hq (V.ofSubmodule hq N) r
      have h4 := coeff_qCharacter_nonneg hq ((V.ofQuotient N).ofQuotient R) r
      rw [h] at h1
      rw [qCharacter_congr hq e] at h2
      omega
  have hN : N = ⊥ := by
    have : Subsingleton N := subsingleton_of_qCharacter_eq_zero hC hq _ hzero.1
    exact Submodule.eq_bot_of_subsingleton
  have htop : R = ⊤ := Submodule.Quotient.subsingleton_iff.1
    (subsingleton_of_qCharacter_eq_zero hC hq _ hzero.2)
  exact ⟨((Submodule.quotEquivOfEqBot N hN).symm.trans (LinearEquiv.ofTop R htop).symm).trans e⟩

omit [Fintype I] [DecidableEq I] in
/-- A trivial module is simple. -/
theorem isSimpleModule_of_isTrivialModule {V : TypeOneModule C q} (hV : IsTrivialModule C q V) :
    IsSimpleModule (QuantumAffine C q) V := by
  have h0 : Module.finrank ℂ V = 1 := hV.1
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h0
  refine (isSimpleModule_iff _ _).2 ⟨fun W => ?_⟩
  have h := Submodule.finrank_le (W.restrictScalars ℂ)
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ (W.restrictScalars ℂ)) with h1 | h1
  · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 (Submodule.finrank_eq_zero.1 h1))
  · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ℂ _ _).1
      (Submodule.eq_top_of_finrank_eq (by omega)))

/-- A module with q-character `1` is trivial. -/
theorem isTrivialModule_of_qCharacter_eq_one (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) (h : qCharacter C q V = 1) : IsTrivialModule C q V := by
  obtain ⟨U, hU⟩ := exists_isTrivialModule (C := C) (q := q)
  have := isSimpleModule_of_isTrivialModule hU
  obtain ⟨e⟩ := nonempty_equiv_of_qCharacter_eq hC hq V U
    (h.trans (qCharacter_of_isTrivialModule hq U hU).symm)
  refine ⟨(e.restrictScalars ℂ).finrank_eq.trans hU.1, fun v i => ⟨e.injective ?_, fun s r =>
    e.injective ?_⟩⟩
  · rw [map_smul, (hU.2 (e v) i).1]
  · rw [map_smul, map_zero, (hU.2 (e v) i).2]

/-- A tensor product can be moved along an isomorphism. -/
theorem IsTensorProduct.congr {V W T T' : TypeOneModule C q} (h : IsTensorProduct C q V W T)
    (e : T ≃ₗ[QuantumAffine C q] T') : IsTensorProduct C q V W T' := by
  obtain ⟨l, j, hp, φ, hφ⟩ := h
  refine ⟨l, j, hp, φ.trans (e.restrictScalars ℂ), fun v w => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hφ v w
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  exact ⟨fun i => by rw [← map_smul, h1], fun i => by rw [← map_smul, h2],
    fun s i => by rw [← map_smul, h3], by rw [← map_smul, h4], by rw [← map_smul, h5]⟩

omit [DecidableEq I] in
/-- A factor of a nonzero tensor product is not zero. -/
theorem nontrivial_of_isTensorProduct [DecidableEq I] {V W T : TypeOneModule C q}
    (h : IsTensorProduct C q V W T) [Nontrivial T] : Nontrivial V ∧ Nontrivial W := by
  obtain ⟨l, j, -, φ, -⟩ := h
  have hpos : 0 < Module.finrank ℂ V * Module.finrank ℂ W := by
    rw [← Module.finrank_tensorProduct, φ.finrank_eq]
    exact Module.finrank_pos
  exact ⟨Module.nontrivial_of_finrank_pos (Nat.pos_of_mul_pos_right hpos),
    Module.nontrivial_of_finrank_pos (Nat.pos_of_mul_pos_left hpos)⟩

/-- A nonzero module has a dominant monomial. -/
theorem exists_dominant_coeff_ne_zero (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (V : TypeOneModule C q) [Nontrivial V] :
    ∃ m, IsDominant m ∧ (qCharacter C q V).coeff m ≠ 0 := by
  have : IsArtinian (QuantumAffine C q) V := isArtinian_of_tower ℂ inferInstance
  obtain ⟨S, hS, -⟩ := IsAtomic.eq_bot_or_exists_atom_le
    (⊤ : Submodule (QuantumAffine C q) V) |>.resolve_left top_ne_bot
  have : IsSimpleModule (QuantumAffine C q) (V.ofSubmodule hq S) := isSimpleModule_iff_isAtom.2 hS
  obtain ⟨m, -, hdom, -, -, -, hm⟩ := exists_highest_hasTopMonomial hC hq (V.ofSubmodule hq S)
  refine ⟨m, hdom, ?_⟩
  have h1 := coeff_qCharacter_eq_add hq V S m
  have h2 := coeff_qCharacter_nonneg hq (V.ofQuotient S) m
  rw [hm.1] at h1
  omega

omit [Fintype I] [DecidableEq I] in
/-- For nonnegative coefficients a product has every sum of two monomials. -/
theorem coeff_mul_add_pos {P Q : QCharacterRing I} (hP : ∀ m, 0 ≤ P.coeff m)
    (hQ : ∀ m, 0 ≤ Q.coeff m) {a b : I × ℂˣ →₀ ℤ} (ha : P.coeff a ≠ 0) (hb : Q.coeff b ≠ 0) :
    0 < (P * Q).coeff (a + b) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hnn : ∀ a₁ ∈ P.coeff.support, ∀ a₂ ∈ Q.coeff.support,
      0 ≤ if a₁ + a₂ = a + b then P.coeff a₁ * Q.coeff a₂ else 0 := fun a₁ _ a₂ _ => by
    split_ifs
    · exact mul_nonneg (hP _) (hQ _)
    · exact le_rfl
  refine Finset.sum_pos' (fun a₁ h₁ => Finset.sum_nonneg (hnn a₁ h₁))
    ⟨a, Finsupp.mem_support_iff.2 ha, Finset.sum_pos' (hnn a (Finsupp.mem_support_iff.2 ha))
      ⟨b, Finsupp.mem_support_iff.2 hb, ?_⟩⟩
  rw [if_pos rfl]
  exact mul_pos (lt_of_le_of_ne (hP a) (Ne.symm ha)) (lt_of_le_of_ne (hQ b) (Ne.symm hb))

/-- The tensor factors of a nonzero module of `C_ℓ` are in `C_ℓ`, when membership is read off
the dominant monomials. -/
theorem isInCategoryC_of_isTensorProduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ} {ℓ : ℕ}
    (hiff : ∀ V : TypeOneModule C q, IsInCategoryC C q ξ ℓ V ↔
      ∀ m, (qCharacter C q V).coeff m ≠ 0 → IsDominant m →
        ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ ℓ)
    {V W T : TypeOneModule C q} [Nontrivial T] (h : IsTensorProduct C q V W T)
    (hT : IsInCategoryC C q ξ ℓ T) : IsInCategoryC C q ξ ℓ V ∧ IsInCategoryC C q ξ ℓ W := by
  obtain ⟨_, _⟩ := nontrivial_of_isTensorProduct h
  rw [hiff] at hT
  have key : ∀ {a b}, (qCharacter C q V).coeff a ≠ 0 → IsDominant a →
      (qCharacter C q W).coeff b ≠ 0 → IsDominant b →
        ∀ x, (a + b) x ≠ 0 → x ∈ categoryVariables q ξ ℓ := fun ha hda hb hdb =>
    hT _ (by
      rw [qCharacter_of_isTensorProduct hC hind hq V W T h]
      exact (coeff_mul_add_pos (coeff_qCharacter_nonneg hq V) (coeff_qCharacter_nonneg hq W)
        ha hb).ne') fun x => add_nonneg (hda x) (hdb x)
  refine ⟨(hiff V).2 fun a ha hda x hx => ?_, (hiff W).2 fun b hb hdb x hx => ?_⟩
  · obtain ⟨b, hdb, hb⟩ := exists_dominant_coeff_ne_zero hC hq W
    refine key ha hda hb hdb x ?_
    rw [Finsupp.add_apply]
    have := hda x; have := hdb x; omega
  · obtain ⟨a, hda, ha⟩ := exists_dominant_coeff_ne_zero hC hq V
    refine key ha hda hb hdb x ?_
    rw [Finsupp.add_apply]
    have := hda x; have := hdb x; omega

end QuantumGroup.QuantumAffine
