/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Homology.MatrixFactorization.ExteriorKoszul
import Canon.OblomkovRozansky.Generators
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Koszul differentials on the monomials of an exterior algebra

The monomials `θ^A` of an exterior algebra are a basis.  On them the differential
`v ↦ (∑ a_k θ_k) ∧ v + (∑ b_k θ_k*) ⌋ v` is given by signs, and so it is after exchanging the
columns `a` and `b` of some rows, when `θ^A` becomes the monomial of the symmetric difference of
`A` with these rows.

## Main results

* `FurtherTheory.ExteriorMonomial.koszul_basis`: the differential on monomials.
* `FurtherTheory.ExteriorMonomial.flip_koszul`: the differential after exchanging columns.
* `FurtherTheory.ExteriorMonomial.repr_koszul`: its coefficients.
-/

noncomputable section

namespace FurtherTheory

open MatrixFactorization OblomkovRozansky

open scoped symmDiff

namespace ExteriorMonomial

section Basis

variable {R M I : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M] [Module R M]
  (b : Module.Basis I R M)

theorem basis_eq_prod (A : Finset I) :
    b.ExteriorAlgebra A = ((A.sort).map fun k => ExteriorAlgebra.ι R (b k)).prod := by
  have h : (List.ofFn fun i : Fin A.card => ExteriorAlgebra.ι R (b (A.orderEmbOfFin rfl i))) =
      (A.sort).map fun k => ExteriorAlgebra.ι R (b k) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [Finset.orderEmbOfFin_apply]
  rw [ExteriorAlgebra.basis_apply, ← h]
  exact ExteriorAlgebra.ιMulti_apply _

theorem basis_empty : b.ExteriorAlgebra ∅ = 1 := by
  simp [basis_eq_prod]

theorem basis_insert_min {a : I} {A : Finset I} (h : ∀ x ∈ A, a < x) :
    b.ExteriorAlgebra (insert a A) = ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra A := by
  rw [basis_eq_prod, basis_eq_prod, Finset.sort_insert _ (fun x hx => (h x hx).le)
    fun ha => lt_irrefl _ (h a ha), List.map_cons, List.prod_cons]

end Basis

variable {M I : Type*} [LinearOrder I] [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M)

theorem shuffle_insert_min {a k : I} {A : Finset I} (h : ∀ x ∈ A, a < x) :
    Forms.shuffle {k} (insert a A) = (if a < k then -1 else 1) * Forms.shuffle {k} A := by
  rw [Finset.insert_eq, Forms.shuffle_union_right _
    (Finset.disjoint_singleton_left.2 fun ha => lt_irrefl _ (h a ha))]
  congr 1
  simp only [Forms.shuffle, Finset.singleton_product_singleton, Finset.filter_singleton]
  split_ifs <;> simp

theorem shuffle_min {a : I} {A : Finset I} (h : ∀ x ∈ A, a < x) :
    Forms.shuffle {a} A = 1 := by
  rw [Forms.shuffle, Finset.filter_eq_empty_iff.2, Finset.card_empty, pow_zero]
  rintro ⟨x, y⟩ hxy hlt
  rw [Finset.mem_product, Finset.mem_singleton] at hxy
  exact lt_asymm hlt (hxy.1 ▸ h y hxy.2)

/-- The product of a generator and a monomial. -/
theorem ι_mul_basis (k : I) (A : Finset I) :
    ExteriorAlgebra.ι ℂ (b k) * b.ExteriorAlgebra A =
      if k ∈ A then 0 else Forms.shuffle {k} A • b.ExteriorAlgebra (insert k A) := by
  induction A using Finset.induction_on_min with
  | empty => simpa using (basis_insert_min b (a := k) (A := ∅) (by simp)).symm
  | insert a A ha ih =>
    rcases lt_trichotomy k a with h | rfl | h
    · have hk : ∀ x ∈ insert a A, k < x := fun x hx =>
        (Finset.mem_insert.1 hx).elim (fun e => e ▸ h) fun hx => h.trans (ha x hx)
      rw [if_neg fun hk' => lt_irrefl _ (hk k hk'), shuffle_min hk, one_smul,
        basis_insert_min b hk]
    · rw [if_pos (Finset.mem_insert_self _ _), basis_insert_min b ha, ← mul_assoc,
        ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hmul : ExteriorAlgebra.ι ℂ (b k) * ExteriorAlgebra.ι ℂ (b a) =
          -(ExteriorAlgebra.ι ℂ (b a) * ExteriorAlgebra.ι ℂ (b k)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      have hak : ∀ x ∈ insert k A, a < x := fun x hx =>
        (Finset.mem_insert.1 hx).elim (fun e => e ▸ h) (ha x)
      rw [basis_insert_min b ha, ← mul_assoc, hmul, neg_mul, mul_assoc, ih]
      by_cases hk : k ∈ A
      · simp [hk]
      · rw [if_neg hk, if_neg (by simp [hk, h.ne']), Finset.insert_comm, basis_insert_min b hak,
          shuffle_insert_min ha, if_pos h, mul_smul_comm, neg_one_mul, neg_smul]

/-- The contraction of a monomial with a coordinate. -/
theorem contractLeft_basis (k : I) (A : Finset I) :
    CliffordAlgebra.contractLeft (b.coord k) (b.ExteriorAlgebra A) =
      if k ∈ A then Forms.shuffle {k} A • b.ExteriorAlgebra (A.erase k) else 0 := by
  induction A using Finset.induction_on_min with
  | empty => rw [basis_empty]; simp
  | insert a A ha ih =>
    have hd : CliffordAlgebra.contractLeft (b.coord k)
        (ExteriorAlgebra.ι ℂ (b a) * b.ExteriorAlgebra A) =
        b.coord k (b a) • b.ExteriorAlgebra A - ExteriorAlgebra.ι ℂ (b a) *
          CliffordAlgebra.contractLeft (b.coord k) (b.ExteriorAlgebra A) :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    rw [basis_insert_min b ha, hd, ih, b.coord_apply, b.repr_self, Finsupp.single_apply]
    have hn : a ∉ A := fun h => lt_irrefl _ (ha a h)
    by_cases h : a = k
    · subst h
      rw [if_pos rfl, if_neg hn, if_pos (Finset.mem_insert_self _ _), mul_zero, sub_zero,
        Finset.erase_insert hn, shuffle_insert_min ha, if_neg (lt_irrefl _), shuffle_min ha]
      simp
    · rw [if_neg h, zero_smul, zero_sub]
      by_cases hk : k ∈ A
      · have hak : ∀ x ∈ A.erase k, a < x := fun x hx => ha x (Finset.mem_of_mem_erase hx)
        rw [if_pos hk, if_pos (Finset.mem_insert_of_mem hk), Finset.erase_insert_of_ne h,
          basis_insert_min b hak, shuffle_insert_min ha, if_pos (ha k hk), mul_smul_comm,
          neg_one_mul, neg_smul]
      · rw [if_neg hk, if_neg (by simp [hk, Ne.symm h]), mul_zero, neg_zero]

/-- A diagonal linear map multiplies a monomial by the product of its entries. -/
theorem map_basis {f : M →ₗ[ℂ] M} {c : I → ℂ} (hf : ∀ k, f (b k) = c k • b k) (A : Finset I) :
    ExteriorAlgebra.map f (b.ExteriorAlgebra A) = (∏ k ∈ A, c k) • b.ExteriorAlgebra A := by
  induction A using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a A ha ih =>
    rw [basis_insert_min b ha, map_mul, ih, ExteriorAlgebra.map_apply_ι, hf, map_smul,
      smul_mul_smul_comm, Finset.prod_insert fun h => lt_irrefl _ (ha a h)]

/-- The parity of a monomial. -/
theorem involute_basis (A : Finset I) :
    CliffordAlgebra.involute (b.ExteriorAlgebra A) = (-1 : ℂ) ^ A.card • b.ExteriorAlgebra A := by
  induction A using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a A ha ih =>
    rw [basis_insert_min b ha, map_mul, ih,
      show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (b a)) = -ExteriorAlgebra.ι ℂ (b a) from
        CliffordAlgebra.involute_ι _, Finset.card_insert_of_notMem fun h => lt_irrefl _ (ha a h),
      pow_succ, mul_neg_one, neg_smul, mul_smul_comm, neg_mul, smul_neg]

theorem basis_mem_evenOddPart (A : Finset I) :
    b.ExteriorAlgebra A ∈ ExteriorAlgebra.evenOddPart ℂ M (A.card : ZMod 2) := by
  induction A using Finset.induction_on_min with
  | empty =>
    rw [basis_empty, Finset.card_empty, Nat.cast_zero]
    exact SetLike.GradedOne.one_mem (A := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M))
  | insert a A ha ih =>
    rw [basis_insert_min b ha, Finset.card_insert_of_notMem fun h => lt_irrefl _ (ha a h),
      Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (A := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ M))
      (CliffordAlgebra.ι_mem_evenOdd_one _ _) ih

/-- The Koszul differential of a monomial. -/
theorem koszul_basis [Fintype I] (a c : I → ℂ) (A : Finset I) :
    ExteriorAlgebra.ι ℂ (∑ k, a k • b k) * b.ExteriorAlgebra A +
        CliffordAlgebra.contractLeft (∑ k, c k • b.coord k) (b.ExteriorAlgebra A) =
      ∑ k, (Forms.shuffle {k} A * if k ∈ A then c k else a k) • b.ExteriorAlgebra (A ∆ {k}) := by
  rw [map_sum, map_sum, Finset.sum_mul, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, ι_mul_basis, contractLeft_basis]
  by_cases h : k ∈ A
  · rw [if_pos h, if_pos h, if_pos h, smul_zero, zero_add, smul_smul, mul_comm,
      show A ∆ {k} = A.erase k by ext x; simp [Finset.mem_symmDiff]; grind]
  · rw [if_neg h, if_neg h, if_neg h, smul_zero, add_zero, smul_smul, mul_comm,
      show A ∆ {k} = insert k A by ext x; simp [Finset.mem_symmDiff]; grind]

theorem shuffle_symmDiff_right (S A B : Finset I) :
    Forms.shuffle S (A ∆ B) = Forms.shuffle S A * Forms.shuffle S B := by
  have hA : Forms.shuffle S A = Forms.shuffle S (A \ B) * Forms.shuffle S (A ∩ B) := by
    rw [← Forms.shuffle_union_right _ (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : Forms.shuffle S B = Forms.shuffle S (B \ A) * Forms.shuffle S (A ∩ B) := by
    rw [Finset.inter_comm, ← Forms.shuffle_union_right _ (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB, Finset.symmDiff_def, Forms.shuffle_union_right _ disjoint_sdiff_sdiff]
  linear_combination (-(Forms.shuffle S (A \ B) * Forms.shuffle S (B \ A))) *
    Forms.shuffle_mul_self S (A ∩ B)

theorem shuffle_symmDiff_left (A B S : Finset I) :
    Forms.shuffle (A ∆ B) S = Forms.shuffle A S * Forms.shuffle B S := by
  have hA : Forms.shuffle A S = Forms.shuffle (A \ B) S * Forms.shuffle (A ∩ B) S := by
    rw [← Forms.shuffle_union_left (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : Forms.shuffle B S = Forms.shuffle (B \ A) S * Forms.shuffle (A ∩ B) S := by
    rw [Finset.inter_comm, ← Forms.shuffle_union_left (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB, Finset.symmDiff_def, Forms.shuffle_union_left disjoint_sdiff_sdiff]
  linear_combination (-(Forms.shuffle (A \ B) S * Forms.shuffle (B \ A) S)) *
    Forms.shuffle_mul_self (A ∩ B) S

section Flip

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The basis in which the columns of the rows in `R` are exchanged. -/
def flip (f : Module.Basis (Finset I) ℂ V) (R : Finset I) : Module.Basis (Finset I) ℂ V :=
  (f.reindex (symmDiff_right_involutive R).toPerm).unitsSMul
    fun A => Units.mk (Forms.shuffle A R) (Forms.shuffle A R) (Forms.shuffle_mul_self A R)
      (Forms.shuffle_mul_self A R)

theorem flip_apply (f : Module.Basis (Finset I) ℂ V) (R A : Finset I) :
    flip f R A = Forms.shuffle A R • f (R ∆ A) := by
  rw [flip, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]
  rfl

theorem flip_repr (f : Module.Basis (Finset I) ℂ V) (R : Finset I) (v : V) (A : Finset I) :
    (flip f R).repr v A = Forms.shuffle A R * f.repr v (R ∆ A) := by
  rw [flip, Module.Basis.repr_unitsSMul, Module.Basis.repr_reindex_apply]
  rfl

/-- The Koszul differential in the flipped basis. -/
theorem flip_koszul [Fintype I] {f : Module.Basis (Finset I) ℂ V} {D : V →ₗ[ℂ] V} {a c : I → ℂ}
    (h : ∀ A, D (f A) =
      ∑ k, (Forms.shuffle {k} A * if k ∈ A then c k else a k) • f (A ∆ {k})) (R A : Finset I) :
    D (flip f R A) = ∑ k, (Forms.shuffle {k} A * if k ∈ A then (if k ∈ R then a k else c k)
      else if k ∈ R then c k else a k) • flip f R (A ∆ {k}) := by
  rw [flip_apply, map_smul, h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flip_apply, symmDiff_assoc, smul_smul, smul_smul, shuffle_symmDiff_right,
    shuffle_symmDiff_left]
  congr 1
  by_cases h1 : k ∈ A <;> by_cases h2 : k ∈ R <;> simp [Finset.mem_symmDiff, h1, h2] <;> ring

end Flip

section Coefficients

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Fintype ι] in
theorem shuffle_erase (k : ι) (A : Finset ι) :
    Forms.shuffle {k} (A.erase k) = Forms.shuffle {k} A := by
  rw [Forms.shuffle, Forms.shuffle]
  congr 2
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
  grind

/-- The coefficients of a Koszul differential. -/
theorem repr_koszul (e : Module.Basis (Finset ι) ℂ V) (row col : ι → S.Point → ℂ) (z : S.Point)
    (A A' : Finset ι) :
    e.repr (∑ k, (Forms.shuffle {k} A * if k ∈ A then row k z else col k z) • e (A ∆ {k})) A' =
      koszulCoeff row z A A' + koszulCoeff col z A' A := by
  have h : ∀ (r : ι → S.Point → ℂ) (B B' : Finset ι), koszulCoeff r z B B' =
      ∑ k, if k ∈ B then (if B' = B.erase k then Forms.shuffle {k} B' * r k z else 0) else 0 :=
    fun r B B' => by rw [Finset.sum_ite_mem, Finset.univ_inter, koszulCoeff]
  rw [map_sum, Finsupp.finsetSum_apply, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, e.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  by_cases hk : k ∈ A
  · rw [show A ∆ {k} = A.erase k by ext x; simp [Finset.mem_symmDiff]; grind, if_pos hk, if_pos hk,
      show (if k ∈ A' then if A = A'.erase k then Forms.shuffle {k} A * col k z else 0 else 0) = 0
        by split_ifs with h1 h2
           · exact absurd hk (h2 ▸ Finset.notMem_erase k A')
           · rfl
           · rfl, add_zero]
    simp only [eq_comm (a := A')]
    split_ifs with h1
    · rw [← h1, shuffle_erase]
    · rfl
  · rw [show A ∆ {k} = insert k A by ext x; simp [Finset.mem_symmDiff]; grind, if_neg hk, if_neg hk,
      zero_add, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hk).symm⟩
    · rintro ⟨h1, h2⟩
      rw [h2, Finset.insert_erase h1]

end Coefficients

section Coordinates

variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem koszul_monomial (a b : ι → ℂ) (A : Finset ι) :
    ExteriorAlgebra.ι ℂ a * (Pi.basisFun ℂ ι).ExteriorAlgebra A +
      CliffordAlgebra.contractLeft (∑ k, b k • LinearMap.proj k)
        ((Pi.basisFun ℂ ι).ExteriorAlgebra A) =
      ∑ k, (Forms.shuffle {k} A * if k ∈ A then b k else a k) •
        (Pi.basisFun ℂ ι).ExteriorAlgebra (A ∆ {k}) := by
  rw [← koszul_basis (Pi.basisFun ℂ ι) a b A]
  congr 3
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The basis `f` of the images of the monomials determines the Koszul differential. -/
theorem koszul_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {D : V →ₗ[ℂ] V} {a b : ι → ℂ}
    {φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] V}
    (h : ∀ A, D (φ ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) =
      ∑ k, (Forms.shuffle {k} A * if k ∈ A then b k else a k) •
        φ ((Pi.basisFun ℂ ι).ExteriorAlgebra (A ∆ {k}))) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    D (φ v) = φ (ExteriorAlgebra.ι ℂ a * v +
      CliffordAlgebra.contractLeft (∑ k, b k • LinearMap.proj k) v) := by
  have e : D ∘ₗ φ.toLinearMap = φ.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ a) +
      CliffordAlgebra.contractLeft (∑ k, b k • LinearMap.proj k)) :=
    (Pi.basisFun ℂ ι).ExteriorAlgebra.ext fun A => by
      refine (h A).trans (Eq.trans ?_ (congrArg φ (koszul_monomial a b A)).symm)
      simp only [map_sum, map_smul]
  exact LinearMap.congr_fun e v

/-- An operator that is diagonal on monomials comes from the generators. -/
theorem map_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {D : V →ₗ[ℂ] V} {c : ι → ℂ}
    {φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] V}
    (h : ∀ A, D (φ ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) =
      (∏ k ∈ A, c k) • φ ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    D (φ v) = φ (ExteriorAlgebra.map (LinearMap.mulLeft ℂ c) v) := by
  have e : D ∘ₗ φ.toLinearMap =
      φ.toLinearMap ∘ₗ (ExteriorAlgebra.map (LinearMap.mulLeft ℂ c)).toLinearMap :=
    (Pi.basisFun ℂ ι).ExteriorAlgebra.ext fun A => by
      refine (h A).trans (Eq.trans ?_ (congrArg φ (map_basis _ (c := c) (fun k => ?_) A)).symm)
      · rw [map_smul]
      · rw [Pi.basisFun_apply, LinearMap.mulLeft_apply]
        funext j
        by_cases hj : j = k
        · rw [hj]; simp
        · simp [hj]
  exact LinearMap.congr_fun e v

/-- The parity is determined by the monomials. -/
theorem involute_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {D : V →ₗ[ℂ] V}
    {φ : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] V}
    (h : ∀ A, D (φ ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) =
      (-1 : ℂ) ^ A.card • φ ((Pi.basisFun ℂ ι).ExteriorAlgebra A)) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    D (φ v) = φ (CliffordAlgebra.involute v) := by
  have e : D ∘ₗ φ.toLinearMap = φ.toLinearMap ∘ₗ
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (ι → ℂ)))).toLinearMap :=
    (Pi.basisFun ℂ ι).ExteriorAlgebra.ext fun A => by
      refine (h A).trans (Eq.trans ?_ (congrArg φ (involute_basis _ A)).symm)
      rw [map_smul]
  exact LinearMap.congr_fun e v

omit [Fintype ι] in
/-- The weight of a monomial after exchanging columns. -/
theorem prod_switch {K : Type*} [CommGroup K] (f : ι → K) {c : K} {R : Finset ι}
    (h : c * ∏ k ∈ R, f k = 1) (A : Finset ι) :
    c * ∏ k ∈ R ∆ A, f k = ∏ k ∈ A, (if k ∈ R then f k else (f k)⁻¹)⁻¹ := by
  have h1 : ∏ k ∈ A, (if k ∈ R then f k else (f k)⁻¹)⁻¹ = ∏ k ∈ A, if k ∈ R then (f k)⁻¹ else f k :=
    Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
  rw [h1, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
    Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, Finset.prod_inv_distrib,
    eq_inv_of_mul_eq_one_left h, ← Finset.prod_inter_mul_prod_sdiff R A f, Finset.inter_comm]
  rw [mul_inv_rev, mul_assoc, mul_left_comm, inv_mul_cancel_left]

omit [Fintype ι] in
theorem pow_card_symmDiff {p : ℕ} {R : Finset ι} (h : Even (p + R.card)) (A : Finset ι) :
    (-1 : ℂ) ^ (p + (R ∆ A).card) = (-1) ^ A.card := by
  have h1 : (R ∆ A).card + 2 * (R ∩ A).card = R.card + A.card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h2 := Finset.card_sdiff_add_card_inter R A
    have h3 := Finset.card_sdiff_add_card_inter A R
    rw [Finset.inter_comm] at h3
    omega
  obtain ⟨m, hm⟩ := h
  have h4 : p + (R ∆ A).card + 2 * (R ∩ A).card = A.card + 2 * m := by omega
  have h5 := congrArg (fun k => (-1 : ℂ) ^ k) h4
  simpa [pow_add, pow_mul] using h5

end Coordinates

end ExteriorMonomial

end FurtherTheory
