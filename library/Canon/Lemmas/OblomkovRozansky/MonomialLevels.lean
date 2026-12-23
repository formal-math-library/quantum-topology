/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.QuotientObj
import Canon.Lemmas.MatrixFactorization.Subquotient
import Canon.Lemmas.OblomkovRozansky.KoszulLevels
import Canon.MatrixFactorization.Equivariant.Morphism
import Canon.MatrixFactorization.Equivariant.PotentialEq

/-!
# Levels of monomials with a Koszul contraction

Let the space of a factorisation of zero be spanned by monomials `θ^C ⊗ M`, some of whose
generators form a block outside a set `P`.  Suppose that the group preserves the number of
generators outside `P` and the monomials free of the block, that the differential lowers that
number by at most one, only by the contraction with the rows of the block, and that on the subset
where the rows vanish it keeps the monomials free of the block of one number from the others of
that number.  Then these monomials form a factorisation on the subset for each number, and they
are the Koszul levels of the factorisation.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.IsMonomialLevels`: the data.
* `MatrixFactorization.IsMonomialLevels.levelObj`: the factorisation of one number.

## Main results

* `MatrixFactorization.IsMonomialLevels.isKoszulLevels`.
* `MatrixFactorization.IsMonomialLevels.nonempty_homology`: the homology of the one level.
-/

noncomputable section

open OblomkovRozansky (componentAt monomialAt degreePart)

namespace MatrixFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S S' : BorelSpace G R₀ n ℓ}
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {M : Type} [AddCommGroup M]
  [Module ℂ M] {P : MixedFactorization S (0 : S.Point → ℂ)}

/-- A monomial without generators of the block. -/
abbrev IsBlockFree (ε : κ ↪ ι) (C : Finset ι) : Prop :=
  ∀ b, ε b ∉ C

/-- The monomials of one level free of the block. -/
abbrev LevelIndex (ε : κ ↪ ι) (Ps : Finset ι) (k : ℕ) : Type :=
  {C : Finset ι // (C \ Ps).card = k ∧ IsBlockFree ε C}

/-- The hypotheses, along the monomials. -/
structure IsMonomialLevels (j : S'.Point → S.Point) (Ψ : P.carrier ≃ₗ[ℂ] (Finset ι → M))
    (ε : κ ↪ ι) (Ps : Finset ι) (row : κ → S.leftInvariants) : Prop where
  strictMono : StrictMono ε
  notMem : ∀ b, ε b ∉ Ps
  equivariant : ∀ (h : EquivGroup G n ℓ) z, j (h • z) = h • j z
  regular : ∀ a ∈ S.ring, (fun z => a (j z)) ∈ S'.ring
  lift : ∀ a ∈ S'.ring, ∃ b ∈ S.ring, ∀ z, b (j z) = a z
  vanishes : ∀ b z, (row b : S.Point → ℂ) (j z) = 0
  rep : ∀ h (C C' : Finset ι), (C' \ Ps).card ≠ (C \ Ps).card ∨
      (IsBlockFree ε C ∧ ¬IsBlockFree ε C') → ∀ m,
    componentAt Ψ C' (P.rep h (monomialAt Ψ C m)) = 0
  strong : ∀ s (C C' : Finset ι), C' ≠ C → ∀ m,
    componentAt Ψ C' (P.rep (strongIncl G n ℓ s) (monomialAt Ψ C m)) = 0
  sign : ∀ C C' : Finset ι, C' ≠ C → ∀ m, componentAt Ψ C' (P.sign (monomialAt Ψ C m)) = 0
  lower : ∀ T z (C C' : Finset ι), (C' \ Ps).card + 1 < (C \ Ps).card ∨
      ((C' \ Ps).card + 1 = (C \ Ps).card ∧ T ≠ ∅) → ∀ m,
    componentAt Ψ C' (P.diff T z (monomialAt Ψ C m)) = 0
  lead : ∀ z (C C' : Finset ι), (C' \ Ps).card + 1 = (C \ Ps).card → ∀ m,
    componentAt Ψ C' (P.diff ∅ z (monomialAt Ψ C m)) =
      (∑ b, if ε b ∈ C ∧ C' = C.erase (ε b) then
        Forms.shuffle {ε b} C' * (row b : S.Point → ℂ) z else 0) • m
  stable : ∀ T z (C C' : Finset ι), IsBlockFree ε C → ¬IsBlockFree ε C' →
      (C' \ Ps).card = (C \ Ps).card → ∀ m,
    componentAt Ψ C' (P.diff T (j z) (monomialAt Ψ C m)) = 0

section Split

variable (ε : κ ↪ ι) (Ψ : P.carrier ≃ₗ[ℂ] (Finset ι → M))

/-- The generators of the block in a monomial. -/
def blockPart (C : Finset ι) : Finset κ :=
  Finset.univ.filter fun b => ε b ∈ C

/-- The other generators of a monomial. -/
def outsidePart (C : Finset ι) : {R : Finset ι // IsBlockFree ε R} :=
  ⟨C \ Finset.univ.map ε, fun b hb =>
    (Finset.mem_sdiff.1 hb).2 (Finset.mem_map_of_mem ε (Finset.mem_univ b))⟩

omit [Fintype ι] [LinearOrder κ] in
theorem union_parts (C : Finset ι) : (blockPart ε C).map ε ∪ (outsidePart ε C).1 = C := by
  ext a
  by_cases ha : a ∈ Finset.univ.map ε
  · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    simp [blockPart, outsidePart]
  · simp only [Finset.mem_union, outsidePart, Finset.mem_sdiff, ha, not_false_eq_true, and_true,
      or_iff_right_iff_imp]
    exact fun h => absurd ((Finset.map_subset_map.2 (Finset.subset_univ _)) h) ha

omit [Fintype ι] in
theorem parts_union (B : Finset κ) (R : {R : Finset ι // IsBlockFree ε R}) :
    blockPart ε (B.map ε ∪ R.1) = B ∧ outsidePart ε (B.map ε ∪ R.1) = R := by
  refine ⟨Finset.ext fun b => by simp [blockPart, R.2 b], Subtype.ext (Finset.ext fun a => ?_)⟩
  simp only [outsidePart, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨b, -, hb⟩ | ha, h⟩
    exacts [absurd ⟨b, hb⟩ h, ha]
  · exact fun ha => ⟨Or.inr ha, fun ⟨b, hb⟩ => R.2 b (hb ▸ ha)⟩

/-- The block, then the other generators, with the sign of reordering. -/
def blockSplit : P.carrier ≃ₗ[ℂ] (Finset κ → {R : Finset ι // IsBlockFree ε R} → M) :=
  Ψ ≪≫ₗ
    { toFun := fun f B R => Forms.shuffle (B.map ε) R.1 • f (B.map ε ∪ R.1)
      invFun := fun g C => Forms.shuffle ((blockPart ε C).map ε) (outsidePart ε C).1 •
        g (blockPart ε C) (outsidePart ε C)
      map_add' := fun f g => funext fun B => funext fun R => smul_add _ _ _
      map_smul' := fun c f => funext fun B => funext fun R => smul_comm _ c _
      left_inv := fun f => funext fun C => by
        simp only [smul_smul, Forms.shuffle_mul_self, one_smul, union_parts]
      right_inv := fun g => funext fun B => funext fun R => by
        obtain ⟨h₁, h₂⟩ := parts_union ε B R
        simp only [h₁, h₂, smul_smul, Forms.shuffle_mul_self, one_smul] }

omit [Fintype ι] in
theorem componentAt_blockSplit (B : Finset κ) (w : P.carrier)
    (R : {R : Finset ι // IsBlockFree ε R}) :
    componentAt (blockSplit ε Ψ) B w R =
      Forms.shuffle (B.map ε) R.1 • componentAt Ψ (B.map ε ∪ R.1) w :=
  rfl

omit [Fintype ι] in
theorem componentAt_degreePart_blockSplit (i : ℤ) (C : Finset ι) (w : P.carrier) :
    componentAt Ψ C (degreePart (blockSplit ε Ψ) i w) =
      if ((blockPart ε C).card : ℤ) = i then componentAt Ψ C w else 0 := by
  have hsmul : ∀ B R (x y : P.carrier),
      componentAt (blockSplit ε Ψ) B x R = componentAt (blockSplit ε Ψ) B y R →
        componentAt Ψ (B.map ε ∪ R.1) x = componentAt Ψ (B.map ε ∪ R.1) y := fun B R x y h =>
    smul_right_injective M (left_ne_zero_of_mul_eq_one (Forms.shuffle_mul_self (B.map ε) R.1)) h
  have h := congrFun (OblomkovRozansky.componentAt_degreePart (blockSplit ε Ψ) i (blockPart ε C) w)
    (outsidePart ε C)
  conv_lhs => rw [← union_parts ε C]
  conv_rhs => enter [2]; rw [← union_parts ε C]
  split_ifs at h ⊢
  · exact hsmul _ _ _ _ h
  · refine (hsmul _ _ _ 0 ?_).trans (map_zero _)
    rw [h, map_zero]

/-- The monomials of one level. -/
def levelPart (Ps : Finset ι) (k : ℕ) : P.carrier →ₗ[ℂ] P.carrier :=
  Ψ.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun C => if (C \ Ps).card = k then LinearMap.proj C else 0) ∘ₗ Ψ.toLinearMap

omit [Fintype ι] [Fintype κ] [LinearOrder κ] in
theorem componentAt_levelPart (Ps : Finset ι) (k : ℕ) (C : Finset ι) (w : P.carrier) :
    componentAt Ψ C (levelPart Ψ Ps k w) =
      if (C \ Ps).card = k then componentAt Ψ C w else 0 := by
  simp only [componentAt, levelPart, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.proj_apply, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The monomials of higher levels and those of the level free of the block. -/
def levelSpan (Ps : Finset ι) (k : ℕ) : Submodule ℂ P.carrier :=
  ⨅ C : {C : Finset ι // (C \ Ps).card < k ∨ ((C \ Ps).card = k ∧ ¬IsBlockFree ε C)},
    LinearMap.ker (componentAt Ψ C.1)

/-- The monomials of higher levels. -/
def higherSpan (Ps : Finset ι) (k : ℕ) : Submodule ℂ P.carrier :=
  ⨅ C : {C : Finset ι // (C \ Ps).card ≤ k}, LinearMap.ker (componentAt Ψ C.1)

omit [Fintype ι] [Fintype κ] [LinearOrder κ] in
theorem mem_levelSpan {Ps : Finset ι} {k : ℕ} {w : P.carrier} : w ∈ levelSpan ε Ψ Ps k ↔
    ∀ C, ((C \ Ps).card < k ∨ ((C \ Ps).card = k ∧ ¬IsBlockFree ε C)) → componentAt Ψ C w = 0 := by
  simp [levelSpan]

omit [Fintype ι] [Fintype κ] [LinearOrder κ] in
theorem mem_higherSpan {Ps : Finset ι} {k : ℕ} {w : P.carrier} :
    w ∈ higherSpan Ψ Ps k ↔ ∀ C, (C \ Ps).card ≤ k → componentAt Ψ C w = 0 := by
  simp [higherSpan]

/-- The coefficients of one level free of the block. -/
def levelProj (Ps : Finset ι) (k : ℕ) : P.carrier →ₗ[ℂ] (LevelIndex ε Ps k → M) :=
  LinearMap.pi fun C => componentAt Ψ C.1

omit [LinearOrder κ] in
/-- The monomials of one level free of the block, as an inclusion. -/
def levelIncl (Ps : Finset ι) (k : ℕ) : (LevelIndex ε Ps k → M) →ₗ[ℂ] P.carrier :=
  ∑ C : LevelIndex ε Ps k, monomialAt Ψ C.1 ∘ₗ LinearMap.proj C

omit [Fintype ι] [Fintype κ] [LinearOrder κ] in
theorem levelProj_apply (Ps : Finset ι) (k : ℕ) (w : P.carrier) (C : LevelIndex ε Ps k) :
    levelProj ε Ψ Ps k w C = componentAt Ψ C.1 w :=
  rfl

end Split

variable {ε : κ ↪ ι} {Ψ : P.carrier ≃ₗ[ℂ] (Finset ι → M)} {Ps : Finset ι}

omit [LinearOrder κ] in
theorem componentAt_levelIncl (k : ℕ) (v : LevelIndex ε Ps k → M) (C : Finset ι) :
    componentAt Ψ C (levelIncl ε Ψ Ps k v) =
      if h : (C \ Ps).card = k ∧ IsBlockFree ε C then v ⟨C, h⟩ else 0 := by
  simp only [levelIncl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨C, h⟩ (fun D _ hD =>
      OblomkovRozansky.componentAt_monomialAt_of_ne Ψ (fun e => hD (Subtype.ext e.symm)) _)
      fun hn => absurd (Finset.mem_univ _) hn, OblomkovRozansky.componentAt_monomialAt_self]
  · exact Finset.sum_eq_zero fun D _ =>
      OblomkovRozansky.componentAt_monomialAt_of_ne Ψ (fun e => h (by rw [e]; exact D.2)) _

omit [Fintype ι] [LinearOrder ι] in
theorem componentAt_ext {v w : P.carrier} (h : ∀ C, componentAt Ψ C v = componentAt Ψ C w) :
    v = w :=
  Ψ.injective (funext h)

omit [Fintype κ] [LinearOrder κ] in
/-- A component of an image vanishes when each monomial it could come from has none. -/
theorem componentAt_map_eq_zero (L : P.carrier →ₗ[ℂ] P.carrier) (w : P.carrier) (C' : Finset ι)
    (h : ∀ C, componentAt Ψ C w = 0 ∨ ∀ m, componentAt Ψ C' (L (monomialAt Ψ C m)) = 0) :
    componentAt Ψ C' (L w) = 0 := by
  conv_lhs => rw [← OblomkovRozansky.sum_monomialAt_componentAt Ψ w]
  simp only [map_sum]
  exact Finset.sum_eq_zero fun C _ => (h C).elim (fun h0 => by simp [h0]) fun h0 => h0 _

/-- The coefficients of a level, on the subquotient. -/
def spanMap (ε : κ ↪ ι) (Ψ : P.carrier ≃ₗ[ℂ] (Finset ι → M)) (Ps : Finset ι) (k : ℕ) :
    (levelSpan ε Ψ Ps k ⧸
      EquivariantFactorization.withinCarrier (levelSpan ε Ψ Ps k) (higherSpan Ψ Ps k)) →ₗ[ℂ]
      (LevelIndex ε Ps k → M) :=
  Submodule.liftQ _ (levelProj ε Ψ Ps k ∘ₗ (levelSpan ε Ψ Ps k).subtype) fun a ha => by
    rw [LinearMap.mem_ker]
    exact funext fun C => ((mem_higherSpan Ψ).1 ha) C.1 C.2.1.le

omit [LinearOrder κ] in
theorem levelProj_levelIncl (k : ℕ) (v : LevelIndex ε Ps k → M) :
    levelProj ε Ψ Ps k (levelIncl ε Ψ Ps k v) = v := by
  funext C
  rw [levelProj_apply, componentAt_levelIncl, dif_pos C.2]

omit [LinearOrder κ] in
theorem levelIncl_mem (k : ℕ) (v : LevelIndex ε Ps k → M) :
    levelIncl ε Ψ Ps k v ∈ levelSpan ε Ψ Ps k := by
  rw [mem_levelSpan ε Ψ]
  intro C hC
  rw [componentAt_levelIncl, dif_neg]
  rintro ⟨h₁, h₂⟩
  rcases hC with h | ⟨-, h⟩
  · omega
  · exact h h₂

omit [LinearOrder κ] in
theorem spanMap_surjective (k : ℕ) : Function.Surjective (spanMap ε Ψ Ps k) := fun v =>
  ⟨Submodule.Quotient.mk ⟨levelIncl ε Ψ Ps k v, levelIncl_mem k v⟩, levelProj_levelIncl k v⟩

omit [Fintype ι] [LinearOrder κ] in
theorem eq_zero_of_spanMap_eq_zero {k : ℕ}
    {q : levelSpan ε Ψ Ps k ⧸
      EquivariantFactorization.withinCarrier (levelSpan ε Ψ Ps k) (higherSpan Ψ Ps k)}
    (h : spanMap ε Ψ Ps k q = 0) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_higherSpan Ψ).2 fun C hC => ?_)
    by_cases hb : (C \ Ps).card = k ∧ IsBlockFree ε C
    · exact congrFun h ⟨C, hb⟩
    · refine (mem_levelSpan ε Ψ).1 a.2 C ?_
      rcases hC.lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', fun hf => hb ⟨h', hf⟩⟩

/-- The free monomials of a level are all of a vector of that level in its span. -/
theorem levelIncl_levelProj (k : ℕ) (w : P.carrier) :
    levelIncl ε Ψ Ps k (levelProj ε Ψ Ps k w) =
      degreePart (blockSplit ε Ψ) 0 (levelPart Ψ Ps k w) := by
  refine componentAt_ext (Ψ := Ψ) fun C => ?_
  rw [componentAt_levelIncl, componentAt_degreePart_blockSplit, componentAt_levelPart]
  have hb : ((blockPart ε C).card : ℤ) = 0 ↔ IsBlockFree ε C := by
    simp [blockPart, Finset.filter_eq_empty_iff, IsBlockFree]
  by_cases h : (C \ Ps).card = k ∧ IsBlockFree ε C
  · rw [dif_pos h, if_pos (hb.2 h.2), if_pos h.1, levelProj_apply]
  · rw [dif_neg h]
    split_ifs with h₁ h₂
    exacts [absurd ⟨h₂, hb.1 h₁⟩ h, rfl, rfl]

omit [LinearOrder κ] in
theorem levelPart_eq_of_mem {k : ℕ} {w : P.carrier} (hw : w ∈ levelSpan ε Ψ Ps k) :
    levelPart Ψ Ps k w = levelIncl ε Ψ Ps k (levelProj ε Ψ Ps k w) := by
  refine componentAt_ext (Ψ := Ψ) fun C => ?_
  rw [componentAt_levelIncl, componentAt_levelPart]
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact (mem_levelSpan ε Ψ).1 hw C (Or.inr ⟨h₁, fun hf => h₂ ⟨h₁, hf⟩⟩)
  · exact absurd h₃.1 h₁
  · rfl

theorem levelPart_map_of_level (L : P.carrier →ₗ[ℂ] P.carrier)
    (hL : ∀ C C' : Finset ι, (C' \ Ps).card ≠ (C \ Ps).card → ∀ m,
      componentAt Ψ C' (L (monomialAt Ψ C m)) = 0) (k : ℕ) (w : P.carrier) :
    levelPart Ψ Ps k (L w) = L (levelPart Ψ Ps k w) := by
  refine componentAt_ext (Ψ := Ψ) fun C' => ?_
  rw [componentAt_levelPart]
  split_ifs with h
  · rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine componentAt_map_eq_zero _ _ C' fun C => ?_
    by_cases hC : (C \ Ps).card = k
    · exact Or.inl (by rw [map_sub, componentAt_levelPart, if_pos hC, sub_self])
    · exact Or.inr (hL C C' (by omega))
  · refine (componentAt_map_eq_zero _ _ C' fun C => ?_).symm
    by_cases hC : (C \ Ps).card = k
    · exact Or.inr (hL C C' (by omega))
    · exact Or.inl (by rw [componentAt_levelPart, if_neg hC])

theorem degreePart_map_of_diagonal (L : P.carrier →ₗ[ℂ] P.carrier)
    (hL : ∀ C C' : Finset ι, C' ≠ C → ∀ m, componentAt Ψ C' (L (monomialAt Ψ C m)) = 0) (i : ℤ)
    (w : P.carrier) :
    degreePart (blockSplit ε Ψ) i (L w) = L (degreePart (blockSplit ε Ψ) i w) := by
  refine componentAt_ext (Ψ := Ψ) fun C' => ?_
  rw [componentAt_degreePart_blockSplit]
  split_ifs with h
  · rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine componentAt_map_eq_zero _ _ C' fun C => ?_
    rcases eq_or_ne C' C with rfl | hC
    · exact Or.inl (by rw [map_sub, componentAt_degreePart_blockSplit, if_pos h, sub_self])
    · exact Or.inr (hL C C' hC)
  · refine (componentAt_map_eq_zero _ _ C' fun C => ?_).symm
    rcases eq_or_ne C' C with rfl | hC
    · exact Or.inl (by rw [componentAt_degreePart_blockSplit, if_neg h])
    · exact Or.inr (hL C C' hC)

namespace IsMonomialLevels

variable {j : S'.Point → S.Point} {row : κ → S.leftInvariants}
  (hM : IsMonomialLevels j Ψ ε Ps row)
include hM

omit [Fintype ι] in
/-- On the subset no monomial reaches a lower level. -/
theorem componentAt_diff_lower (T : Finset (Root n ℓ)) (z : S'.Point) {C C' : Finset ι}
    (h : (C' \ Ps).card < (C \ Ps).card) (m : M) :
    componentAt Ψ C' (P.diff T (j z) (monomialAt Ψ C m)) = 0 := by
  rcases Nat.lt_or_ge ((C' \ Ps).card + 1) (C \ Ps).card with hlt | hge
  · exact hM.lower T _ C C' (Or.inl hlt) m
  · rcases eq_or_ne T ∅ with rfl | hT
    · rw [hM.lead _ C C' (le_antisymm (Nat.succ_le_of_lt h) hge),
        Finset.sum_eq_zero fun b _ => by simp [hM.vanishes], zero_smul]
    · exact hM.lower T _ C C' (Or.inr ⟨le_antisymm (Nat.succ_le_of_lt h) hge, hT⟩) m

theorem isStableAlong_levelSpan (k : ℕ) : P.IsStableAlong j (levelSpan ε Ψ Ps k) where
  rep h w hw := by
    rw [mem_levelSpan ε Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    by_cases hC : (C \ Ps).card < k ∨ ((C \ Ps).card = k ∧ ¬IsBlockFree ε C)
    · exact Or.inl (hw C hC)
    · refine Or.inr (hM.rep h C C' ?_)
      rw [not_or, not_and_not_right] at hC
      rcases hC' with hlt | ⟨he, hb⟩
      · exact Or.inl (by omega)
      · rcases eq_or_ne (C' \ Ps).card (C \ Ps).card with heq | hne
        · exact Or.inr ⟨hC.2 (heq.symm.trans he), hb⟩
        · exact Or.inl hne
  sign w hw := by
    rw [mem_levelSpan ε Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    rcases eq_or_ne C' C with rfl | hne
    · exact Or.inl (hw C' hC')
    · exact Or.inr (hM.sign C C' hne)
  diff T z w hw := by
    rw [mem_levelSpan ε Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    by_cases hC : (C \ Ps).card < k ∨ ((C \ Ps).card = k ∧ ¬IsBlockFree ε C)
    · exact Or.inl (hw C hC)
    · refine Or.inr ?_
      rw [not_or, not_and_not_right] at hC
      rcases Nat.lt_or_ge (C' \ Ps).card (C \ Ps).card with hlt | hge
      · exact hM.componentAt_diff_lower T z hlt
      · rcases hC' with hlt' | ⟨he, hb⟩
        · omega
        · exact hM.stable T z C C' (hC.2 (by omega)) hb (by omega)

theorem isStableAlong_higherSpan (k : ℕ) : P.IsStableAlong j (higherSpan Ψ Ps k) where
  rep h w hw := by
    rw [mem_higherSpan Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    by_cases hC : (C \ Ps).card ≤ k
    · exact Or.inl (hw C hC)
    · exact Or.inr (hM.rep h C C' (Or.inl (by omega)))
  sign w hw := by
    rw [mem_higherSpan Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    rcases eq_or_ne C' C with rfl | hne
    · exact Or.inl (hw C' hC')
    · exact Or.inr (hM.sign C C' hne)
  diff T z w hw := by
    rw [mem_higherSpan Ψ] at hw ⊢
    refine fun C' hC' => componentAt_map_eq_zero _ w C' fun C => ?_
    by_cases hC : (C \ Ps).card ≤ k
    · exact Or.inl (hw C hC)
    · exact Or.inr (hM.componentAt_diff_lower T z (by omega))

/-- The subquotient of one level. -/
abbrev spanObj (k : ℕ) : MixedFactorization S' fun z => (0 : S.Point → ℂ) (j z) :=
  EquivariantFactorization.subquotient hM.equivariant hM.regular
    (hM.isStableAlong_levelSpan k) (hM.isStableAlong_higherSpan k)

theorem spanMap_rep_eq_zero (k : ℕ) (h : EquivGroup G n ℓ) (q : (hM.spanObj k).carrier)
    (hq : spanMap ε Ψ Ps k q = 0) : spanMap ε Ψ Ps k ((hM.spanObj k).rep h q) = 0 :=
  (congrArg _ ((congrArg _ (eq_zero_of_spanMap_eq_zero hq)).trans (map_zero _))).trans
    (map_zero _)

theorem spanMap_sign_eq_zero (k : ℕ) (q : (hM.spanObj k).carrier)
    (hq : spanMap ε Ψ Ps k q = 0) : spanMap ε Ψ Ps k ((hM.spanObj k).sign q) = 0 :=
  (congrArg _ ((congrArg _ (eq_zero_of_spanMap_eq_zero hq)).trans (map_zero _))).trans
    (map_zero _)

theorem spanMap_diff_eq_zero (k : ℕ) (T : Finset (Root n ℓ)) (z : S'.Point)
    (q : (hM.spanObj k).carrier) (hq : spanMap ε Ψ Ps k q = 0) :
    spanMap ε Ψ Ps k ((hM.spanObj k).diff T z q) = 0 :=
  (congrArg _ ((congrArg _ (eq_zero_of_spanMap_eq_zero hq)).trans (map_zero _))).trans
    (map_zero _)

/-- **The factorisation of one level on the subset.** -/
def levelObj (k : ℕ) : MixedFactorization S' (0 : S'.Point → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj (fun _ => rfl)
    ((hM.spanObj k).quotientObj (π := spanMap ε Ψ Ps k) (spanMap_surjective k)
      (hM.spanMap_rep_eq_zero k) (hM.spanMap_sign_eq_zero k) (hM.spanMap_diff_eq_zero k))

theorem levelObj_rep (k : ℕ) (h : EquivGroup G n ℓ) (v : LevelIndex ε Ps k → M) :
    (hM.levelObj k).rep h v = levelProj ε Ψ Ps k (P.rep h (levelIncl ε Ψ Ps k v)) := by
  conv_lhs => rw [← levelProj_levelIncl (Ψ := Ψ) k v]
  exact (hM.spanObj k).quotientObj_rep (π := spanMap ε Ψ Ps k) (spanMap_surjective k)
    (hM.spanMap_rep_eq_zero k) (hM.spanMap_sign_eq_zero k) (hM.spanMap_diff_eq_zero k) h
    (Submodule.Quotient.mk ⟨_, levelIncl_mem k v⟩)

theorem levelObj_sign (k : ℕ) (v : LevelIndex ε Ps k → M) :
    (hM.levelObj k).sign v = levelProj ε Ψ Ps k (P.sign (levelIncl ε Ψ Ps k v)) := by
  conv_lhs => rw [← levelProj_levelIncl (Ψ := Ψ) k v]
  exact (hM.spanObj k).quotientObj_sign (π := spanMap ε Ψ Ps k) (spanMap_surjective k)
    (hM.spanMap_rep_eq_zero k) (hM.spanMap_sign_eq_zero k) (hM.spanMap_diff_eq_zero k)
    (Submodule.Quotient.mk ⟨_, levelIncl_mem k v⟩)

theorem levelObj_diff (k : ℕ) (T : Finset (Root n ℓ)) (z : S'.Point)
    (v : LevelIndex ε Ps k → M) :
    (hM.levelObj k).diff T z v = levelProj ε Ψ Ps k (P.diff T (j z) (levelIncl ε Ψ Ps k v)) := by
  conv_lhs => rw [← levelProj_levelIncl (Ψ := Ψ) k v]
  exact (hM.spanObj k).quotientObj_diff (π := spanMap ε Ψ Ps k) (spanMap_surjective k)
    (hM.spanMap_rep_eq_zero k) (hM.spanMap_sign_eq_zero k) (hM.spanMap_diff_eq_zero k) T z
    (Submodule.Quotient.mk ⟨_, levelIncl_mem k v⟩)

omit [Fintype ι] [Fintype κ] hM in
theorem map_union_insert (B : Finset κ) (R : Finset ι) (b : κ) :
    insert (ε b) (B.map ε ∪ R) = (insert b B).map ε ∪ R := by
  rw [Finset.map_insert, Finset.insert_union]

omit [Fintype ι] in
theorem card_sdiff_union (B : Finset κ) (R : {R : Finset ι // IsBlockFree ε R}) :
    ((B.map ε ∪ R.1) \ Ps).card = B.card + (R.1 \ Ps).card := by
  have hB : B.map ε \ Ps = B.map ε := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2
    fun a ha haP => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact hM.notMem b haP)
  rw [Finset.union_sdiff_distrib, hB, Finset.card_union_of_disjoint, Finset.card_map]
  refine Finset.disjoint_left.2 fun a ha ha' => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
  exact R.2 b (Finset.mem_sdiff.1 ha').1

theorem levelPart_lead (z : S.Point) (k : ℕ) (w : P.carrier) :
    levelPart Ψ Ps k (P.diff ∅ z (levelPart Ψ Ps (k + 1) w)) =
      contractionAt (blockSplit ε Ψ) (fun b => (row b : S.Point → ℂ) z)
        (levelPart Ψ Ps (k + 1) w) := by
  refine (blockSplit ε Ψ).injective (funext fun B => funext fun R => ?_)
  show componentAt (blockSplit ε Ψ) B _ R = componentAt (blockSplit ε Ψ) B _ R
  rw [componentAt_contractionAt, KoszulForms.contraction_apply, Finset.sum_apply,
    componentAt_blockSplit, componentAt_levelPart]
  simp only [Pi.smul_apply, componentAt_blockSplit, componentAt_levelPart, hM.card_sdiff_union]
  have hb : ∀ b ∈ Finset.univ \ B, ε b ∉ B.map ε ∪ R.1 := fun b hb h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 hb).2 ((Finset.mem_map' ε).1 h)
    · exact R.2 b h
  by_cases hk : B.card + (R.1 \ Ps).card = k
  · rw [if_pos hk]
    conv_lhs => rw [← OblomkovRozansky.sum_monomialAt_componentAt Ψ (levelPart Ψ Ps (k + 1) w)]
    simp only [map_sum, componentAt_levelPart]
    rw [Finset.sum_congr rfl fun C _ => show componentAt Ψ (B.map ε ∪ R.1) (P.diff ∅ z
        (monomialAt Ψ C (if (C \ Ps).card = k + 1 then componentAt Ψ C w else 0))) =
      ∑ b, (if ε b ∈ C ∧ B.map ε ∪ R.1 = C.erase (ε b) then
        Forms.shuffle {ε b} (B.map ε ∪ R.1) * (row b : S.Point → ℂ) z else 0) •
          (if (C \ Ps).card = k + 1 then componentAt Ψ C w else 0) by
        by_cases hC : (C \ Ps).card = k + 1
        · rw [if_pos hC, hM.lead z C _ (by rw [hM.card_sdiff_union]; omega), Finset.sum_smul]
        · simp [if_neg hC],
      Finset.sum_comm, Finset.smul_sum,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ B))]
    · refine Finset.sum_congr rfl fun b hbB => ?_
      have hbB' := (Finset.mem_sdiff.1 hbB).2
      rw [Finset.sum_eq_single (insert (ε b) (B.map ε ∪ R.1)) (fun C _ hC => ?_)
        fun hn => absurd (Finset.mem_univ _) hn,
        if_pos ⟨Finset.mem_insert_self _ _, (Finset.erase_insert (hb b hbB)).symm⟩,
        map_union_insert, hM.card_sdiff_union, Finset.card_insert_of_notMem hbB',
        ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, smul_smul,
        ← OblomkovRozansky.shuffle_singleton]
      · congr 1
        rw [Finset.map_insert, Finset.insert_eq (ε b), Forms.shuffle_union_left
            (Finset.disjoint_singleton_left.2 fun h => hbB' ((Finset.mem_map' ε).1 h)),
          Forms.shuffle_union_right _ (Finset.disjoint_left.2 fun a ha ha' => by
            obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ha
            exact R.2 c ha'),
          ← Forms.shuffle_map hM.strictMono {b} B, Finset.map_singleton]
        ring
      · rw [if_neg, zero_smul]
        rintro ⟨hm, he⟩
        exact hC (by rw [he, Finset.insert_erase hm])
    · intro b _ hbB
      rw [Finset.mem_sdiff, not_and_not_right] at hbB
      rw [Finset.sum_eq_zero, smul_zero]
      intro C _
      rw [if_neg, zero_smul]
      rintro ⟨-, he⟩
      exact (Finset.notMem_erase (ε b) C)
        (he ▸ Finset.mem_union_left _ (Finset.mem_map_of_mem ε (hbB (Finset.mem_univ b))))
  · rw [if_neg hk, smul_zero]
    refine (Finset.sum_eq_zero fun b hbB => ?_).symm
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hbB).2, if_neg (by omega)]
    simp

/-- **The levels.** -/
theorem isKoszulLevels :
    IsKoszulLevels j (blockSplit ε Ψ) row (levelPart Ψ Ps) (Fintype.card ι + 1) hM.levelObj
      (levelIncl ε Ψ Ps) (levelProj ε Ψ Ps) where
  equivariant := hM.equivariant
  regular := hM.regular
  lift := hM.lift
  sum_eq w := componentAt_ext (Ψ := Ψ) fun C => by
    rw [map_sum]
    simp only [componentAt_levelPart]
    rw [Finset.sum_ite_eq, if_pos]
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _))
  orthogonal i k w := componentAt_ext (Ψ := Ψ) fun C => by
    rw [componentAt_levelPart, componentAt_levelPart, apply_ite (componentAt Ψ C), map_zero,
      componentAt_levelPart]
    split_ifs <;> first | rfl | omega
  eq_zero k hk := LinearMap.ext fun w => componentAt_ext (Ψ := Ψ) fun C => by
    rw [componentAt_levelPart, if_neg, LinearMap.zero_apply, map_zero]
    have := Finset.card_le_univ (C \ Ps)
    omega
  proj_rep h := levelPart_map_of_level _ fun C C' hC => hM.rep h C C' (Or.inl hC)
  proj_sign := levelPart_map_of_level _ fun C C' hC => hM.sign C C' fun e => hC (e ▸ rfl)
  proj_degree k i w := componentAt_ext (Ψ := Ψ) fun C => by
    simp only [componentAt_levelPart, componentAt_degreePart_blockSplit]
    split_ifs <;> rfl
  graded s := degreePart_map_of_diagonal _ fun C C' hC => hM.strong s C C' hC
  graded_sign := degreePart_map_of_diagonal _ hM.sign
  bottom w := componentAt_ext (Ψ := Ψ) fun C => by
    rw [componentAt_degreePart_blockSplit, componentAt_levelPart]
    by_cases h₂ : (C \ Ps).card = 0
    · rw [if_pos]
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
      rw [Finset.card_eq_zero] at h₂
      exact Finset.notMem_empty (ε b) (h₂ ▸ Finset.mem_sdiff.2
        ⟨(Finset.mem_filter.1 hb).2, hM.notMem b⟩)
    · rw [if_neg h₂, ite_self]
  lower T z i k hik w := componentAt_ext (Ψ := Ψ) fun C' => by
    rw [componentAt_levelPart, map_zero]
    split_ifs with hk
    · refine componentAt_map_eq_zero _ _ C' fun C => ?_
      by_cases hC : (C \ Ps).card = i
      · exact Or.inr (hM.lower T z C C' (by
          rcases hik with h | ⟨h, hT⟩
          exacts [Or.inl (by omega), Or.inr ⟨by omega, hT⟩]))
      · exact Or.inl (by rw [componentAt_levelPart, if_neg hC])
    · rfl
  lead := hM.levelPart_lead
  proj_incl := levelProj_levelIncl
  incl_proj := levelIncl_levelProj
  incl_rep h k v := by
    have hmem := (hM.isStableAlong_levelSpan k).rep h _ (levelIncl_mem k v)
    refine (congrArg (levelIncl ε Ψ Ps k) (hM.levelObj_rep k h v)).trans ?_
    rw [← levelPart_eq_of_mem hmem,
      levelPart_map_of_level _ (fun C C' hC => hM.rep h C C' (Or.inl hC)),
      levelPart_eq_of_mem (levelIncl_mem k v)]
    exact congrArg (P.rep h)
      (congrArg (levelIncl ε Ψ Ps k) (levelProj_levelIncl k v))
  incl_sign k v := by
    have hmem := (hM.isStableAlong_levelSpan k).sign _ (levelIncl_mem k v)
    refine (congrArg (levelIncl ε Ψ Ps k) (hM.levelObj_sign k v)).trans ?_
    rw [← levelPart_eq_of_mem hmem,
      levelPart_map_of_level _ (fun C C' hC => hM.sign C C' fun e => hC (e ▸ rfl)),
      levelPart_eq_of_mem (levelIncl_mem k v)]
    exact congrArg P.sign
      (congrArg (levelIncl ε Ψ Ps k) (levelProj_levelIncl k v))
  incl_diff T z k v := by
    have hmem := (hM.isStableAlong_levelSpan k).diff T z _ (levelIncl_mem k v)
    refine (congrArg (levelIncl ε Ψ Ps k) (hM.levelObj_diff k T z v)).trans ?_
    rw [← levelPart_eq_of_mem hmem]
    rfl

/-- **The homology is that of the one level which is not acyclic** in the weights next to `d`. -/
theorem nonempty_homology (γ : StrongSection S) {Z : SubMulAction (EquivGroup G n ℓ) S.Point}
    (hP : IsRelativePresentation S ⊤ Z row) (hjZ : ∀ z, z ∈ Z ↔ ∃ z', j z' = z) {μ : Type}
    [Fintype μ] [LinearOrder μ] (φ : S.CoverFamily μ) {k₀ : ℕ}
    (d : ScaledTorus n ℓ × ℤˣ →* ℂˣ)
    (hac : ∀ k ≤ Fintype.card ι, k ≠ k₀ → ∀ i : ℤ, Subsingleton
      (((hM.levelObj k).cechModule (φ.along j hM.equivariant hM.regular)).Homology Finset.univ
        (d * degreeCharacter n ℓ (-1) ^ i))) :
    Nonempty ((P.cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      ((hM.levelObj k₀).cechModule (φ.along j hM.equivariant hM.regular)).Homology
        Finset.univ d) :=
  hM.isKoszulLevels.nonempty_homology γ hP hjZ φ d fun k hk => hac k (Nat.le_of_lt_succ hk)

end IsMonomialLevels

end MatrixFactorization

end
