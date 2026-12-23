import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Merge and split on the quantum exterior algebra

Over a commutative ring `R` with a unit `v`, for a finite set `I` of ordered letters, the free
module on the subsets of `I` carries the merge `mul v` and, for each `k`, the split `split v k`
of quantum skew Howe duality: a subset `S` stands for the wedge of its letters in decreasing
order, and moving a larger letter past a smaller one costs a factor `-v`.

## Main definitions

* `QuantumGroup.ExteriorWebs.cross S T`: the number of pairs `i ∈ S`, `j ∈ T` with `i < j`;
* `QuantumGroup.ExteriorWebs.mul`: the merge;
* `QuantumGroup.ExteriorWebs.split`: the split with first output of size `k`;
* `QuantumGroup.ExteriorWebs.coord`: the coordinate functionals on the tensor square.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R]

/-- The number of pairs `(i, j)` with `i ∈ S`, `j ∈ T` and `i < j`. -/
def cross (S T : Finset I) : ℕ := ({p ∈ S ×ˢ T | p.1 < p.2} : Finset _).card

/-- Nothing crosses from the empty set. -/
@[simp] theorem cross_empty_left (T : Finset I) : cross ∅ T = 0 := by simp [cross]

/-- Nothing crosses to the empty set. -/
@[simp] theorem cross_empty_right (S : Finset I) : cross S ∅ = 0 := by simp [cross]

/-- Crossings are additive in the first set. -/
theorem cross_union_left {S S' : Finset I} (h : Disjoint S S') (T : Finset I) :
    cross (S ∪ S') T = cross S T + cross S' T := by
  rw [cross, union_product, filter_union, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter_filter (disjoint_product.2 (Or.inl h))

/-- Crossings are additive in the second set. -/
theorem cross_union_right (S : Finset I) {T T' : Finset I} (h : Disjoint T T') :
    cross S (T ∪ T') = cross S T + cross S T' := by
  rw [cross, product_union, filter_union, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter_filter (disjoint_product.2 (Or.inr h))

/-- Two letters cross at most once. -/
theorem cross_singleton (i j : I) : cross {i} {j} = if i < j then 1 else 0 := by
  rw [cross, singleton_product_singleton, filter_singleton]
  split_ifs <;> simp

/-- The crossings of a single letter, counted by a filter. -/
theorem cross_singleton_left (x : I) (T : Finset I) : cross {x} T = ({j ∈ T | x < j} : Finset _).card := by
  rw [cross, singleton_product, filter_map, card_map]; rfl

/-- The crossings into a single letter, counted by a filter. -/
theorem cross_singleton_right (S : Finset I) (y : I) : cross S {y} = ({i ∈ S | i < y} : Finset _).card := by
  rw [cross, product_singleton, filter_map, card_map]; rfl

/-- A letter added to the first set. -/
theorem cross_insert_left {x : I} {S : Finset I} (hx : x ∉ S) (T : Finset I) :
    cross (insert x S) T = cross {x} T + cross S T := by
  rw [insert_eq, cross_union_left (disjoint_singleton_left.2 hx)]

/-- A letter added to the second set. -/
theorem cross_insert_right (S : Finset I) {y : I} {T : Finset I} (hy : y ∉ T) :
    cross S (insert y T) = cross S {y} + cross S T := by
  rw [insert_eq, cross_union_right S (disjoint_singleton_left.2 hy)]

/-- For disjoint sets every pair crosses in exactly one of the two directions. -/
theorem cross_add_cross {S T : Finset I} (h : Disjoint S T) :
    cross S T + cross T S = S.card * T.card := by
  have hT : cross T S = ({p ∈ S ×ˢ T | p.2 < p.1} : Finset _).card := by
    refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ p' _ hpp
      exact Prod.swap_injective hpp
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp [hp.1.1, hp.1.2, hp.2]
  rw [hT, cross, ← card_product, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_filter, mem_product]
    constructor
    · rintro (h' | h') <;> exact h'.1
    · intro hp
      have hne : p.1 ≠ p.2 := fun he => disjoint_left.1 h hp.1 (he ▸ hp.2)
      exact hne.lt_or_gt.imp (⟨hp, ·⟩) (⟨hp, ·⟩)
  · exact disjoint_filter.2 fun p _ h₁ h₂ => lt_asymm h₁ h₂

variable (v : Rˣ)

/-- The integer power `(-v) ^ a`, as an element of the ring. -/
noncomputable def signPow (a : ℤ) : R := ((-v) ^ a : Rˣ)

/-- The zeroth signed power is one. -/
@[simp] theorem signPow_zero : signPow v 0 = 1 := by simp [signPow]

/-- The first signed power is `-v`. -/
@[simp] theorem signPow_one : signPow v 1 = -(v : R) := by simp [signPow]

/-- Signed powers multiply by adding exponents. -/
theorem signPow_add (a b : ℤ) : signPow v (a + b) = signPow v a * signPow v b := by
  simp [signPow, zpow_add]

/-- Opposite signed powers cancel. -/
@[simp] theorem signPow_neg_mul (a : ℤ) : signPow v (-a) * signPow v a = 1 := by
  rw [← signPow_add, neg_add_cancel, signPow_zero]

/-- Signed powers of the inverse unit. -/
theorem signPow_inv (a : ℤ) : signPow v⁻¹ a = signPow v (-a) := by
  rw [signPow, signPow, zpow_neg, ← inv_zpow, inv_neg]

/-- The wedge of the letters of `S`: a basis vector of the free module on subsets. -/
noncomputable def bas (S : Finset I) : Finset I →₀ R := Finsupp.single S 1

/-- The coordinates of a basis vector. -/
theorem bas_apply (S A : Finset I) : (bas S : Finset I →₀ R) A = if S = A then 1 else 0 :=
  Finsupp.single_apply

omit [LinearOrder I] in
/-- Linear maps which agree on all wedges are equal. -/
theorem hom_ext {M : Type*} [AddCommMonoid M] [Module R M] {f g : (Finset I →₀ R) →ₗ[R] M}
    (h : ∀ S, f (bas S) = g (bas S)) : f = g := by
  refine Finsupp.lhom_ext fun S c => ?_
  have hs : Finsupp.single S c = c • (bas S : Finset I →₀ R) := by
    rw [bas, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h]

omit [LinearOrder I] in
/-- Linear maps on the tensor square which agree on pairs of wedges are equal. -/
theorem tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] M}
    (h : ∀ S T, f (bas S ⊗ₜ bas T) = g (bas S ⊗ₜ bas T)) : f = g :=
  TensorProduct.ext (hom_ext fun S => hom_ext fun T => h S T)

/-- The merge of two wedges: the signed union of disjoint sets, zero otherwise. -/
noncomputable def mulBas (S T : Finset I) : Finset I →₀ R :=
  if Disjoint S T then signPow v (cross S T) • bas (S ∪ T) else 0

/-- The merge `x_S ⊗ x_T ↦ (-v) ^ cross S T • x_(S ∪ T)` of disjoint wedges. -/
noncomputable def mul : (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) :=
  TensorProduct.lift
    (Finsupp.linearCombination R fun S => Finsupp.linearCombination R (mulBas v S))

/-- The merge on a pair of wedges. -/
@[simp] theorem mul_bas (S T : Finset I) : mul v (bas S ⊗ₜ[R] bas T) = mulBas v S T := by
  simp [mul, bas]

/-- The coefficient of a merge. -/
theorem mulBas_apply (S T A : Finset I) :
    mulBas v S T A = if Disjoint S T ∧ S ∪ T = A then signPow v (cross S T) else 0 := by
  unfold mulBas
  by_cases h : Disjoint S T <;> simp [h, bas_apply]

/-- The split of a wedge, with first output of size `k`. -/
noncomputable def splitBas (k : ℕ) (S : Finset I) : (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  (-1 : R) ^ (k * (S.card - k)) •
    ∑ T ∈ S.powersetCard k, signPow v (-(cross (S \ T) T : ℤ)) • bas T ⊗ₜ[R] bas (S \ T)

/-- The split `x_S ↦ (-1) ^ (k l) • ∑ (-v) ^ (-cross (S \ T) T) • x_T ⊗ x_(S \ T)`, the sum
over the subsets `T` of size `k`. -/
noncomputable def split (k : ℕ) :
    (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  Finsupp.linearCombination R (splitBas v k)

/-- The split of a wedge. -/
@[simp] theorem split_bas (k : ℕ) (S : Finset I) : split v k (bas S) = splitBas v k S := by
  simp [split, bas]

/-- The coefficient functional of `x_A ⊗ x_B` on the tensor square. -/
noncomputable def coord (A B : Finset I) :
    (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (Finsupp.lapply A) (Finsupp.lapply B))

omit [LinearOrder I] in
/-- The coefficient functional on a pure tensor. -/
@[simp] theorem coord_tmul (A B : Finset I) (x y : Finset I →₀ R) :
    coord A B (x ⊗ₜ y) = x A * y B := by
  simp [coord]

omit [LinearOrder I] in
/-- A tensor is determined by its coefficients. -/
theorem coord_ext {x y : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)}
    (h : ∀ A B, coord A B x = coord A B y) : x = y := by
  apply (finsuppTensorFinsupp' R (Finset I) (Finset I)).injective
  have key : ∀ A B, ∀ z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R),
      finsuppTensorFinsupp' R (Finset I) (Finset I) z (A, B) = coord A B z := by
    intro A B z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [finsuppTensorFinsupp'_apply_apply]
    | add a b ha hb => simp [ha, hb]
  ext ⟨A, B⟩
  rw [key, key, h]

/-- The coefficients of a split, read from the merge of the inverse parameter. -/
theorem coord_split (k : ℕ) (A B S : Finset I) :
    coord A B (split v k (bas S)) =
      if A.card = k then (-1 : R) ^ (A.card * B.card) * mulBas v⁻¹ B A S else 0 := by
  rw [split_bas, splitBas, map_smul, map_sum]
  simp only [map_smul, coord_tmul, bas_apply, smul_eq_mul, mulBas_apply, signPow_inv]
  by_cases hA : A.card = k
  swap
  · rw [if_neg hA, Finset.sum_eq_zero, mul_zero]
    intro T hT
    rw [if_neg fun (h : T = A) => hA (h ▸ (mem_powersetCard.1 hT).2), zero_mul, mul_zero]
  rw [if_pos hA]
  by_cases hS : Disjoint B A ∧ B ∪ A = S
  · obtain ⟨hd, rfl⟩ := hS
    have hBA : (B ∪ A) \ A = B := by rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]
    have hc : (B ∪ A).card - k = B.card := by rw [card_union_of_disjoint hd]; omega
    rw [Finset.sum_eq_single A, if_pos rfl, hBA, if_pos rfl, if_pos ⟨hd, rfl⟩, hc, hA]
    · ring
    · intro T _ hT
      rw [if_neg hT, zero_mul, mul_zero]
    · intro h
      exact absurd (mem_powersetCard.2 ⟨subset_union_right, hA⟩) h
  · rw [if_neg hS, mul_zero, Finset.sum_eq_zero, mul_zero]
    intro T hT
    by_cases h : T = A
    · subst h
      rw [if_neg (fun h' : S \ T = B => hS ?_), mul_zero, mul_zero]
      subst h'
      exact ⟨sdiff_disjoint, sdiff_union_of_subset (mem_powersetCard.1 hT).1⟩
    · rw [if_neg h, zero_mul, mul_zero]

/-- Merges are associative. -/
theorem mul_assoc_bas (S T U : Finset I) :
    mul v (mulBas v S T ⊗ₜ[R] bas U) = mul v (bas S ⊗ₜ[R] mulBas v T U) := by
  by_cases h₁ : Disjoint S T <;> by_cases h₂ : Disjoint S U <;> by_cases h₃ : Disjoint T U <;>
    simp [mulBas, h₁, h₂, h₃, tmul_smul, ← TensorProduct.smul_tmul', smul_smul, union_assoc,
      cross_union_left, cross_union_right, ← signPow_add, add_assoc, add_comm]

/-- Associativity of the merge. -/
theorem mul_comp_rTensor :
    mul v ∘ₗ (mul (I := I) v).rTensor (Finset I →₀ R) =
      mul v ∘ₗ (mul v).lTensor (Finset I →₀ R) ∘ₗ
        (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)).toLinearMap := by
  refine TensorProduct.ext (tensor_hom_ext fun S T => hom_ext fun U => ?_)
  simpa using mul_assoc_bas v S T U

end QuantumGroup.ExteriorWebs
