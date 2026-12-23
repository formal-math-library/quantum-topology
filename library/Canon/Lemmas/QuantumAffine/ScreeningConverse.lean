import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.ScreeningImage
import Canon.Lemmas.QuantumAffine.ScreeningRange

/-!
# The image of the q-character

The q-character of a simple module is its highest monomial plus monomials of lower weight, so
when every dominant monomial is the highest monomial of a simple type 1 module the image of the
q-character is the common kernel of the screening operators.

## Main statements

* `QuantumGroup.QuantumAffine.coeff_qCharacter_highest`.
* `QuantumGroup.QuantumAffine.range_eq_ker_of_exists_simple`.
-/

open Module AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A sum of `k` negated root exponents lowers the weight by `k` simple roots. -/
theorem exists_toWeight_of_mem_rootSums :
    ∀ {k : ℕ} {r : I × ℂˣ →₀ ℤ}, r ∈ LoopAction.rootSums C.cartan C.d q k →
      ∃ β : I → ℤ, 0 ≤ β ∧ ∑ j, β j = k ∧ monomialWeight r + C.toWeight β = 0
  | 0, r, hr => by
    obtain rfl : r = 0 := hr
    exact ⟨0, le_rfl, by simp, by simp [C.toWeight_zero]⟩
  | k + 1, r, hr => by
    obtain ⟨r', hr', i, c, rfl⟩ := hr
    obtain ⟨β, hβ, hk, hw⟩ := exists_toWeight_of_mem_rootSums hr'
    refine ⟨β + Pi.single i 1, add_nonneg hβ (Pi.single_nonneg.2 zero_le_one), ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hk]
    · rw [map_sub, C.toWeight_add, C.toWeight_single, show C.simpleRoot i =
        monomialWeight (aExponent C q i c) from (monomialWeight_aExponent C q i c).symm, ← hw]
      change monomialWeight r' - monomialWeight (aExponent C q i c) + _ = _
      abel

/-- The q-character of a simple module is its highest monomial plus monomials of lower weight. -/
theorem coeff_qCharacter_highest (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S] {m : I × ℂˣ →₀ ℤ} {v : S}
    (hv0 : v ≠ 0) (hv : ∀ y, (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y v =
      monomialEigen C.d q m y • v) (hvp : ∀ i n, x C q 1 i n • v = 0) :
    (qCharacter C q S).coeff m = 1 ∧ ∀ r ≠ m, (qCharacter C q S).coeff r ≠ 0 →
      ∃ β, 0 ≤ β ∧ β ≠ 0 ∧ monomialWeight r + C.toWeight β = monomialWeight m := by
  obtain ⟨h1, h2⟩ := LoopAction.lSpace_highest
    (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)) C.cartan_diag C.cartan_nonpos C.d_pos
    hq hfin.shortStrings hv (LoopAction.iSup_layer_eq_top _
      (fun i => sub_inv_pow_ne_zero hq (C.d_pos i)) hv hvp hv0
      (isSimple_loopAction S.typeOne.1 (qPow_sub_inv_ne_zero hq)))
  refine ⟨by rw [coeff_qCharacter S.typeOne hq, h1, finrank_span_singleton hv0, Nat.cast_one],
    fun r hrm hr => ?_⟩
  obtain ⟨k, s, hs, he⟩ := h2 _ ((coeff_qCharacter_ne_zero_iff S.typeOne hq r).mp hr)
  obtain rfl := monomialEigen_injective C.d_pos hq he
  obtain ⟨β, hβ, hk, hw⟩ := exists_toWeight_of_mem_rootSums hs
  refine ⟨β, hβ, fun h0 => hrm ?_, by rw [map_add, add_assoc, hw, add_zero]⟩
  have hk0 : k = 0 := by simpa [h0] using hk.symm
  subst hk0
  obtain rfl : s = 0 := hs
  rw [add_zero]

/-- **The image of the q-character**, given a simple module for each dominant monomial. -/
theorem range_eq_ker_of_exists_simple (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hex : ∀ m : I × ℂˣ →₀ ℤ, IsDominant m → ∃ S : TypeOneModule C q,
      IsSimpleModule (QuantumAffine C q) S ∧ ∃ v : S, v ≠ 0 ∧
        (∀ y, (loopAction C q S S.typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y v =
          monomialEigen C.d q m y • v) ∧ ∀ i n, x C q 1 i n • v = 0) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      ∀ P : QCharacterRing I, (∃ x, φ x = P) ↔ ∀ i, screeningOperator C q i P = 0 := by
  obtain ⟨φ, hφ, hrange⟩ := exists_addMonoidHom_qCharacter (C := C) hq
  have hker : ∀ Q ∈ φ.range, ∀ i, screeningOperator C q i Q = 0 := fun Q hQ i => by
    rw [hrange] at hQ
    induction hQ using AddSubgroup.closure_induction with
    | mem Q hQ =>
      obtain ⟨V, rfl⟩ := hQ
      exact screeningOperator_qCharacter C hfin hq V.typeOne i
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
  refine ⟨φ, hφ, fun P => ⟨fun ⟨x, hx⟩ i => hker P ⟨x, hx⟩ i, fun hP => ?_⟩⟩
  refine mem_of_screeningOperator_eq_zero hfin hq hker (fun m hm => ?_) hP
  obtain ⟨S, hS, v, hv0, hv, hvp⟩ := hex m hm
  exact ⟨_, ⟨RepGroup.of C q S, hφ S⟩, coeff_qCharacter_highest hfin hq S hv0 hv hvp⟩

end QuantumGroup.QuantumAffine
