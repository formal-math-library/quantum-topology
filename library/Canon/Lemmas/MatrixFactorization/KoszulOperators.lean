/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.KoszulForms
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Generators and contractions in the basis of monomials

The anticommutation rules of the multiplications by odd generators and the derivations removing
them, in the signs of `Forms.shuffle`, and the agreement of these signs with those of
`KoszulForms`.  They give the commutator of a Koszul differential with a linear change of the
generators, `contract_extInt`.

## Main definitions

* `MatrixFactorization.Forms.contract`: the Koszul differential of a family of functions.
-/

noncomputable section

namespace MatrixFactorization.Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sign of moving one generator to its place. -/
theorem shuffle_singleton_left (a : I) (B : Finset I) :
    shuffle {a} B = (KoszulForms.insertSign a B : ℂ) := by
  have h : (({a} : Finset I) ×ˢ B).filter (fun p => p.2 < p.1) =
      (B.filter (· < a)).image (fun b => (a, b)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hy⟩, hlt⟩
      exact ⟨y, ⟨hy, hlt⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩
      exact ⟨⟨rfl, hb⟩, hlt⟩
  rw [shuffle, h, Finset.card_image_of_injective _ fun b c e => congrArg Prod.snd e,
    KoszulForms.insertSign]
  push_cast
  rfl

/-- Two contractions anticommute. -/
theorem int_int (a b : I) (m : Finset I → Z → V) : int a (int b m) = -int b (int a m) := by
  funext S z
  simp only [int, Pi.neg_apply]
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S <;> simp [ha, hb]
  by_cases hb : b ∈ S
  · simp [ha, hb]
  rcases eq_or_ne a b with rfl | hab
  · simp
  rw [if_neg ha, if_neg hb, if_neg (by simp [hab.symm, hb]), if_neg (by simp [hab, ha]),
    smul_smul, smul_smul, ← neg_smul, Finset.insert_comm a b]
  congr 1
  simp only [shuffle_singleton_left]
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_neg]
  congr 1
  have e := KoszulForms.insertSign_swap (B := S) hab ha hb
  linear_combination KoszulForms.insertSign a S * KoszulForms.insertSign a (insert b S) * e -
    KoszulForms.insertSign a S * KoszulForms.insertSign b (insert a S) *
      KoszulForms.insertSign_mul_self a (insert b S) -
    KoszulForms.insertSign b S * KoszulForms.insertSign a (insert b S) *
      KoszulForms.insertSign_mul_self a S

variable [Fintype I]

/-- A contraction after a generator. -/
theorem int_ext (a c : I) (m : Finset I → Z → ℂ) :
    int a (ext c m) = (if a = c then m else 0) - ext c (int a m) := by
  have h : totalSign (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (single {c} fun _ : Z => (1 : ℂ)) =
      -single {c} fun _ : Z => (1 : ℂ) := by
    rw [totalSign_single]
    funext S z
    by_cases hS : S = {c}
    · subst hS
      simp [single_apply_self]
    · simp [single_apply_ne hS]
  rw [ext, int_mul, h, neg_mul, sub_eq_add_neg, int_single]
  congr 1
  by_cases hac : a = c
  · subst hac
    rw [if_pos (Finset.mem_singleton_self a), if_pos rfl, Finset.erase_singleton,
      shuffle_empty_right, one_smul, single_empty_mul]
    funext S z
    simp
  · rw [if_neg (by simpa using hac), if_neg hac, zero_mul]

/-- The Koszul differential of a family of functions. -/
def contract (row : I → Z → ℂ) (m : Finset I → Z → ℂ) : Finset I → Z → ℂ :=
  ∑ a, fun S z => row a z * int a m S z

theorem contract_apply (row : I → Z → ℂ) (m : Finset I → Z → ℂ) (S : Finset I) (z : Z) :
    contract row m S z = ∑ a, row a z * int a m S z := by
  simp [contract, Finset.sum_apply]

/-- The Koszul differential is the contraction of `KoszulForms`, point by point. -/
theorem contract_eq_contraction (row : I → Z → ℂ) (m : Finset I → Z → ℂ) (S : Finset I) (z : Z) :
    contract row m S z =
      KoszulForms.contraction (fun a => row a z) Finset.univ (fun B => m B z) S := by
  rw [contract_apply, KoszulForms.contraction_apply,
    ← Finset.sum_subset (Finset.sdiff_subset (s := Finset.univ) (t := S))
      fun a _ ha => by simp [int, show a ∈ S by simpa using ha]]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [int, if_neg (Finset.mem_sdiff.1 ha).2, shuffle_singleton_left, zsmul_eq_mul,
    smul_eq_mul]
  ring

/-- The square of the Koszul differential is zero. -/
theorem contract_contract (row : I → Z → ℂ) (m : Finset I → Z → ℂ) :
    contract row (contract row m) = 0 := by
  funext S z
  have e : ∀ a, int a (contract row m) S z = ∑ b, row b z * int a (int b m) S z := fun a => by
    by_cases ha : a ∈ S
    · simp [int, ha]
    · simp only [int, if_neg ha, contract_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  have h : contract row (contract row m) S z = -contract row (contract row m) S z := by
    simp only [contract_apply row (contract row m), e, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [int_int a b]
    simp only [Pi.neg_apply]
    ring
  show contract row (contract row m) S z = 0
  linear_combination (1 / 2 : ℂ) * h

/-- A linear change of the generators, as a derivation of degree zero. -/
def extInt (C : I → I → Z → ℂ) (m : Finset I → Z → ℂ) : Finset I → Z → ℂ :=
  ∑ b, ∑ c, fun S z => C b c z * ext c (int b m) S z

theorem extInt_apply (C : I → I → Z → ℂ) (m : Finset I → Z → ℂ) (S : Finset I) (z : Z) :
    extInt C m S z = ∑ b, ∑ c, C b c z * ext c (int b m) S z := by
  simp [extInt, Finset.sum_apply]

/-- The commutator of the Koszul differential with a linear change of the generators contracts
with the transformed functions. -/
theorem contract_extInt (row : I → Z → ℂ) (C : I → I → Z → ℂ) (m : Finset I → Z → ℂ)
    (S : Finset I) (z : Z) :
    contract row (extInt C m) S z - extInt C (contract row m) S z =
      ∑ b, (∑ c, C b c z * row c z) * int b m S z := by
  have e₁ : ∀ a, int a (extInt C m) S z = ∑ b, ∑ c, C b c z * int a (ext c (int b m)) S z :=
    fun a => by
      by_cases ha : a ∈ S
      · simp [int, ha]
      · simp only [int, if_neg ha, extInt_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have e₂ : ∀ b c, ext c (int b (contract row m)) S z =
      ∑ a, row a z * ext c (int b (int a m)) S z := fun b c => by
    rw [ext_apply]
    split_ifs with hc
    · by_cases hb : b ∈ S.erase c
      · refine (Eq.trans ?_ (Finset.sum_eq_zero fun a _ => ?_).symm)
        · simp [int, hb]
        · simp [ext_apply, hc, int, hb]
      · simp only [int, if_neg hb, contract_apply, smul_eq_mul, Finset.mul_sum, ext_apply, hc,
          if_true]
        exact Finset.sum_congr rfl fun a _ => by ring
    · exact (Finset.sum_eq_zero fun a _ => by simp [ext_apply, hc]).symm
  simp only [contract_apply row (extInt C m), extInt_apply C (contract row m), e₁, e₂,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c]
  · rw [int_ext, if_pos rfl, int_int c b]
    have h0 : ext c (-int b (int c m)) S z = -ext c (int b (int c m)) S z := by
      rw [show ext c (-int b (int c m)) = -ext c (int b (int c m)) from mul_neg _ _ _ _]
      rfl
    simp only [Pi.sub_apply, h0]
    ring
  · intro a _ hac
    rw [int_ext, if_neg hac, int_int a b]
    have h0 : ext c (-int b (int a m)) S z = -ext c (int b (int a m)) S z := by
      rw [show ext c (-int b (int a m)) = -ext c (int b (int a m)) from mul_neg _ _ _ _]
      rfl
    simp only [zero_sub, Pi.neg_apply, h0]
    ring
  · exact fun h => absurd (Finset.mem_univ c) h

end MatrixFactorization.Forms
