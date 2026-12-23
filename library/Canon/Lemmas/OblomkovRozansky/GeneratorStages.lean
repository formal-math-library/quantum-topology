/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesDegrees

/-!
# The two stages of the columns of a generator

Split the equations of a stabilisation into the set `P` and the others. The monomials in the others
make the columns of the total operator Koszul columns for those equations. Where they vanish the
columns on the bottom are, in the complementary monomials in `P`, Koszul columns for any functions
`q` independent of `X` with `F = ∑ row a * q a`, and what they induce on the last bottom is zero.
No formula for the stabilisation is needed: degrees and `D² = F` force all of this.

## Main definitions

* `OblomkovRozansky.splitEquiv`, `OblomkovRozansky.complementEquiv`: the two splittings.

## Main results

* `OblomkovRozansky.IsSplitBasis.isKoszulColumns_splitEquiv`.
* `OblomkovRozansky.IsSplitBasis.isKoszulColumns_complementEquiv`.
* `OblomkovRozansky.IsSplitBasis.bottomColumn_eq_zero`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

section Splitting

variable {ι : Type} [LinearOrder ι]

/-- A set of elements of a subset as a set. -/
abbrev widen {p : ι → Prop} (B : Finset {a // p a}) : Finset ι :=
  B.map (Function.Embedding.subtype p)

/-- The signs of the monomials in a subset are those of the whole set. -/
theorem shuffle_widen {p : ι → Prop} [DecidablePred p] (A B : Finset {a // p a}) :
    Forms.shuffle (widen A) (widen B) = Forms.shuffle A B := by
  rw [Forms.shuffle, Forms.shuffle]
  congr 1
  refine (Finset.card_bij (fun x _ => (x.1.1, x.2.1)) (fun x hx => ?_) (fun x _ y _ h => ?_)
    fun x hx => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨Finset.mem_map_of_mem _ hx.1.1, Finset.mem_map_of_mem _ hx.1.2⟩, hx.2⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hx
    obtain ⟨⟨⟨a, ha, e₁⟩, b, hb, e₂⟩, hlt⟩ := hx
    refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩, Prod.ext e₁ e₂⟩
    rw [← e₁, ← e₂] at hlt
    exact hlt

variable {P : Finset ι}

/-- The set with the given parts outside and inside `P`. -/
abbrev joined (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) : Finset ι :=
  widen B ∪ widen C

omit [LinearOrder ι] in
theorem disjoint_widen (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) :
    Disjoint (widen B) (widen C) :=
  Finset.disjoint_left.2 fun a ha hb => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hb
    exact b.2 ((show c.1 = b.1 from hc) ▸ c.2)

theorem joined_sdiff (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) :
    joined B C \ P = widen B := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  grind

theorem joined_inter (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) :
    joined B C ∩ P = widen C := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right]
  grind

theorem joined_subtype (A : Finset ι) :
    joined (A.subtype (· ∉ P)) (A.subtype (· ∈ P)) = A := by
  ext a
  by_cases h : a ∈ P <;> simp [h]

theorem joined_inj {B B' : Finset {a // a ∉ P}} {C C' : Finset {a // a ∈ P}}
    (h : joined B C = joined B' C') : B = B' ∧ C = C' :=
  ⟨Finset.map_injective _ ((joined_sdiff B C).symm.trans (h ▸ joined_sdiff B' C')),
    Finset.map_injective _ ((joined_inter B C).symm.trans (h ▸ joined_inter B' C'))⟩

theorem card_joined (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) :
    (joined B C).card = B.card + C.card := by
  rw [Finset.card_union_of_disjoint (disjoint_widen B C), Finset.card_map, Finset.card_map]

theorem erase_joined (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}) (b : {a // a ∉ P}) :
    (joined B C).erase b.1 = joined (B.erase b) C := by
  have hm : b.1 ∉ widen C := fun h => by
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 h
    exact b.2 ((show c.1 = b.1 from hc) ▸ c.2)
  rw [joined, joined, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hm, widen, widen,
    widen, Finset.map_erase, Function.Embedding.coe_subtype]

/-- Signs square to one. -/
theorem shuffle_mul_shuffle_mul (A B : Finset ι) (x : ℂ) :
    Forms.shuffle A B * (Forms.shuffle A B * x) = x := by
  rw [← mul_assoc, Forms.shuffle_mul_self, one_mul]

end Splitting

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}
  {row : ι → (configurationSpace n ℓ).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {P : Finset ι}

/-- The monomials outside `P`, then those in `P`, with the sign of reordering. -/
def splitEquiv (e : Module.Basis (Finset ι) ℂ X.carrier) (P : Finset ι) :
    X.carrier ≃ₗ[ℂ] (Finset {a // a ∉ P} → Finset {a // a ∈ P} → ℂ) :=
  e.equivFun ≪≫ₗ
    { toFun := fun f B C => Forms.shuffle (widen B) (widen C) * f (joined B C)
      invFun := fun g A =>
        Forms.shuffle (widen (A.subtype (· ∉ P))) (widen (A.subtype (· ∈ P))) *
          g (A.subtype (· ∉ P)) (A.subtype (· ∈ P))
      map_add' := fun f g => funext fun B => funext fun C => mul_add _ _ _
      map_smul' := fun c f => funext fun B => funext fun C => mul_left_comm _ c _
      left_inv := fun f => funext fun A => by
        simp only [shuffle_mul_shuffle_mul]
        rw [joined_subtype]
      right_inv := fun g => funext fun B => funext fun C => by
        obtain ⟨h₁, h₂⟩ := joined_inj (joined_subtype (P := P) (joined B C))
        simp only [h₁, h₂, shuffle_mul_shuffle_mul] }

variable {e : Module.Basis (Finset ι) ℂ X.carrier}

theorem componentAt_splitEquiv (B : Finset {a // a ∉ P}) (w : X.carrier)
    (C : Finset {a // a ∈ P}) :
    componentAt (splitEquiv e P) B w C =
      Forms.shuffle (widen B) (widen C) * e.repr w (joined B C) :=
  rfl

theorem monomialAt_splitEquiv (B : Finset {a // a ∉ P}) (v : Finset {a // a ∈ P} → ℂ) :
    monomialAt (splitEquiv e P) B v =
      ∑ C, (Forms.shuffle (widen B) (widen C) * v C) • e (joined B C) := by
  refine (splitEquiv e P).injective (funext fun B' => funext fun C' => ?_)
  show componentAt (splitEquiv e P) B' (monomialAt (splitEquiv e P) B v) C' =
    componentAt (splitEquiv e P) B' _ C'
  conv_rhs => rw [componentAt_splitEquiv, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, e.repr_self, smul_eq_mul]
  rcases eq_or_ne B' B with rfl | hB
  · rw [componentAt_monomialAt_self, Finset.sum_eq_single C' (fun C _ hC => ?_)
      fun h => absurd (Finset.mem_univ C') h, Finsupp.single_eq_same, mul_one,
      shuffle_mul_shuffle_mul]
    rw [Finsupp.single_eq_of_ne fun h => hC (joined_inj h).2.symm, mul_zero]
  · rw [componentAt_monomialAt_of_ne _ hB, Pi.zero_apply, Finset.sum_eq_zero fun C _ => ?_,
      mul_zero]
    rw [Finsupp.single_eq_of_ne fun h => hB (joined_inj h).1, mul_zero]

/-- The action of an operator diagonal in the basis preserves the monomials outside `P`. -/
theorem componentAt_splitEquiv_of_diagonal {L : Module.End ℂ X.carrier} {c : Finset ι → ℂ}
    (hL : ∀ A, L (e A) = c A • e A) (B B' : Finset {a // a ∉ P}) (v : Finset {a // a ∈ P} → ℂ)
    (C : Finset {a // a ∈ P}) :
    componentAt (splitEquiv e P) B' (L (monomialAt (splitEquiv e P) B v)) C =
      if B = B' then c (joined B C) * v C else 0 := by
  simp only [monomialAt_splitEquiv, map_sum, map_smul, hL, componentAt_splitEquiv, e.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single C (fun C₀ _ hC => ?_) fun h => absurd (Finset.mem_univ C) h,
      Finsupp.single_eq_same]
    · rw [mul_one]
      linear_combination (c (joined B C) * v C) * Forms.shuffle_mul_self (widen B) (widen C)
    · rw [Finsupp.single_eq_of_ne fun h => hC (joined_inj h).2.symm, mul_zero, mul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun C₀ _ => ?_
    rw [Finsupp.single_eq_of_ne fun e => h (joined_inj e).1.symm, mul_zero, mul_zero, mul_zero]

variable (hX : X.LeftTrivial)

theorem componentAt_column (B B' : Finset {a // a ∉ P}) (v : Finset {a // a ∈ P} → ℂ)
    (T : Finset (Root n ℓ)) (z : (configurationSpace n ℓ).Point) (C' : Finset {a // a ∈ P}) :
    componentAt (splitEquiv e P) B'
        (EquivariantFactorization.totalColumn X hX (monomialAt (splitEquiv e P) B v) T z) C' =
      ∑ C, v C * (Forms.shuffle (widen B) (widen C) * Forms.shuffle (widen B') (widen C') *
        columnEntry hX e T z (joined B C) (joined B' C')) := by
  simp only [componentAt_splitEquiv, monomialAt_splitEquiv, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum,
    columnEntry]
  exact Finset.sum_congr rfl fun C _ => by ring

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

omit [Fintype ι] in
/-- The contraction, in the split monomials. -/
theorem entry_joined {B B' : Finset {a // a ∉ P}} (h : B'.card + 1 = B.card)
    (C C' : Finset {a // a ∈ P}) (T : Finset (Root n ℓ))
    (z : (configurationSpace n ℓ).Point) :
    Forms.shuffle (widen B) (widen C) * Forms.shuffle (widen B') (widen C') *
        columnEntry hX e T z (joined B C) (joined B' C') =
      if T = ∅ ∧ C = C' then
        ∑ a ∈ B, if B' = B.erase a then Forms.shuffle {a} B' * row a.1 z else 0
      else 0 := by
  have hc : ∀ (B : Finset {a // a ∉ P}) (C : Finset {a // a ∈ P}),
      (joined B C).card = B.card + C.card ∧ (joined B C ∩ P).card = C.card ∧
        (joined B C \ P).card = B.card := fun B C =>
    ⟨card_joined B C, by rw [joined_inter, Finset.card_map],
      by rw [joined_sdiff, Finset.card_map]⟩
  obtain ⟨hA, hAi, hAd⟩ := hc B C
  obtain ⟨hA', hAi', hAd'⟩ := hc B' C'
  by_cases hlt : T = ∅ ∧ C'.card ≤ C.card
  swap
  · rw [hS.entry_eq_zero hX T z (by
      rw [hA, hA', hAi, hAi', hAd, hAd']
      rcases not_and_or.1 hlt with h₁ | h₁
      · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h₁)
        omega
      · omega), mul_zero, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hlt ⟨rfl, le_rfl⟩
  obtain ⟨rfl, hle⟩ := hlt
  rw [hS.entry_contraction hX z (by omega), koszulCoeff,
    Finset.sum_union (disjoint_widen B C), Finset.sum_map, Finset.sum_map]
  rw [Finset.sum_eq_zero (s := C) fun c _ => if_neg fun he => ?_, add_zero]
  · by_cases hC : C = C'
    · subst hC
      rw [if_pos ⟨rfl, rfl⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.Embedding.coe_subtype, erase_joined]
      by_cases hB : B' = B.erase a
      · subst hB
        rw [if_pos rfl, if_pos rfl]
        have e₁ : Forms.shuffle ({a.1} : Finset ι) (joined (B.erase a) C) =
            Forms.shuffle {a} (B.erase a) * Forms.shuffle {a.1} (widen C) := by
          rw [Forms.shuffle_union_right _ (disjoint_widen _ C), ← shuffle_widen {a} (B.erase a)]
          simp [widen]
        have e₂ : Forms.shuffle (widen B) (widen C) =
            Forms.shuffle {a.1} (widen C) * Forms.shuffle (widen (B.erase a)) (widen C) := by
          conv_lhs => rw [← Finset.insert_erase ha, widen, Finset.map_insert, Finset.insert_eq]
          exact Forms.shuffle_union_left (by simp) _
        rw [e₁, e₂]
        linear_combination Forms.shuffle {a} (B.erase a) * row a.1 z *
          (Forms.shuffle_mul_self {a.1} (widen C) *
              (Forms.shuffle (widen (B.erase a)) (widen C) *
                Forms.shuffle (widen (B.erase a)) (widen C)) +
            Forms.shuffle_mul_self (widen (B.erase a)) (widen C))
      · rw [if_neg fun he => hB (joined_inj he).1, if_neg hB, mul_zero]
    · rw [if_neg fun h => hC h.2, Finset.sum_eq_zero fun a _ => if_neg fun he => ?_, mul_zero]
      rw [Function.Embedding.coe_subtype, erase_joined] at he
      exact hC (joined_inj he).2.symm
  · have : (joined B' C' \ P).card = ((joined B C).erase c.1 \ P).card :=
      congrArg (fun A => (A \ P).card) he
    rw [hAd', Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem
      (fun hm => (Finset.mem_sdiff.1 hm).2 c.2), hAd] at this
    omega

/-- **First stage**: the columns are Koszul columns for the equations outside `P`. -/
theorem isKoszulColumns_splitEquiv :
    IsKoszulColumns (splitEquiv e P) (EquivariantFactorization.totalColumn X hX)
      fun a z => row a.1 z where
  low B B' h v T z := funext fun C' => by
    rw [componentAt_column, Pi.zero_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [hS.entry_eq_zero hX T z (by
      simp only [card_joined, joined_inter, joined_sdiff, Finset.card_map]
      omega), mul_zero, mul_zero]
  lead B B' h v T z := funext fun C' => by
    rw [componentAt_column, Finset.sum_congr rfl fun C _ => by rw [hS.entry_joined hX h C C' T z]]
    rw [Finset.sum_eq_single C' (fun C _ hC => by rw [if_neg fun h => hC h.2, mul_zero])
      fun h => absurd (Finset.mem_univ C') h]
    by_cases hT : T = ∅
    · rw [if_pos hT, if_pos ⟨hT, rfl⟩, Pi.smul_apply, smul_eq_mul, mul_comm]
    · rw [if_neg hT, if_neg fun h => hT h.1, mul_zero, Pi.zero_apply]

end IsSplitBasis

/-- The sign of `θ^A` in the complementary monomials. -/
def complementSign (A : Finset ι) : ℂ :=
  Forms.shuffle A Aᶜ * (-1) ^ A.card.choose 2

theorem complementSign_mul_self (A : Finset ι) : complementSign A * complementSign A = 1 := by
  rw [complementSign, mul_mul_mul_comm, Forms.shuffle_mul_self, ← mul_pow]
  simp

theorem complementSign_insert {A : Finset ι} {a : ι} (h : a ∉ A) :
    complementSign A * complementSign (insert a A) * Forms.shuffle {a} A =
      Forms.shuffle {a} (insert a A)ᶜ := by
  set C := (insert a A)ᶜ with hC
  have haC : a ∉ C := by simp [hC]
  have hAc : Aᶜ = {a} ∪ C := by
    rw [← Finset.insert_eq, hC, Finset.compl_insert,
      Finset.insert_erase (Finset.mem_compl.2 h)]
  have hd : Disjoint ({a} : Finset ι) A := Finset.disjoint_singleton_left.2 h
  rw [complementSign, complementSign, ← hC, hAc, Finset.card_insert_of_notMem h, Finset.insert_eq,
    Forms.shuffle_union_left hd,
    Forms.shuffle_union_right _ (Finset.disjoint_singleton_left.2 haC), Forms.shuffle_comm hd,
    Nat.choose_succ_succ, Nat.choose_one_right, pow_add, Finset.card_singleton, one_mul]
  have h₁ := Forms.shuffle_mul_self A C
  have h₂ := Forms.shuffle_mul_self {a} A
  have h₃ : ((-1 : ℂ) ^ A.card) * (-1) ^ A.card = 1 := by rw [← mul_pow]; simp
  have h₄ : ((-1 : ℂ) ^ A.card.choose 2) * (-1) ^ A.card.choose 2 = 1 := by rw [← mul_pow]; simp
  linear_combination (norm := ring_nf)
    Forms.shuffle {a} C * ((-1 : ℂ) ^ A.card * (-1) ^ A.card *
      ((-1) ^ A.card.choose 2 * (-1) ^ A.card.choose 2) *
      (Forms.shuffle {a} A * Forms.shuffle {a} A) * h₁ +
    ((-1 : ℂ) ^ A.card * (-1) ^ A.card * ((-1) ^ A.card.choose 2 * (-1) ^ A.card.choose 2)) * h₂ +
    ((-1 : ℂ) ^ A.card * (-1) ^ A.card) * h₄ + h₃)

/-- A contraction, in the complementary monomials, is a wedge. -/
theorem sum_erase_eq_complement {B B' : Finset ι} (h : B'.card + 1 = B.card) (c : ι → ℂ)
    {a₀ : ι} (ha₀ : a₀ ∈ B'ᶜ) (ha₀' : a₀ ∉ Bᶜ) :
    (∑ a ∈ B, if B' = B.erase a then Forms.shuffle {a} B' * c a else 0) =
      complementSign B'ᶜ * complementSign Bᶜ *
        if Bᶜ = B'ᶜ.erase a₀ then Forms.shuffle {a₀} Bᶜ * c a₀ else 0 := by
  have ha₀B : a₀ ∈ B := by simpa using ha₀'
  rw [Finset.sum_eq_single_of_mem a₀ ha₀B fun a _ hne => if_neg ?_]
  · by_cases hB : B' = B.erase a₀
    · subst hB
      have hins : (B.erase a₀)ᶜ = insert a₀ Bᶜ := Finset.compl_erase
      rw [if_pos rfl, if_pos (by rw [hins, Finset.erase_insert ha₀']), hins]
      have hs := complementSign_insert ha₀'
      rw [← hins, compl_compl] at hs
      rw [hins] at hs
      linear_combination -(c a₀) * hs
    · rw [if_neg hB, if_neg fun he => hB ?_, mul_zero]
      exact compl_injective (by rw [Finset.compl_erase, he, Finset.insert_erase ha₀])
  · rintro rfl
    rw [Finset.compl_erase, Finset.mem_insert] at ha₀
    exact ha₀' (ha₀.resolve_left fun e => hne e.symm)

/-- The complementary monomials. -/
def complementEquiv (ι : Type) [Fintype ι] [LinearOrder ι] :
    (Finset ι → ℂ) ≃ₗ[ℂ] (Finset ι → ℂ) where
  toFun f B := complementSign Bᶜ * f Bᶜ
  invFun g A := complementSign A * g Aᶜ
  map_add' f g := funext fun B => mul_add _ _ _
  map_smul' c f := funext fun B => mul_left_comm _ c _
  left_inv f := funext fun A => by
    simp only [compl_compl, ← mul_assoc, complementSign_mul_self, one_mul]
  right_inv g := funext fun B => by
    simp only [compl_compl, ← mul_assoc, complementSign_mul_self, one_mul]

theorem componentAt_complementEquiv (B : Finset ι) (f : Finset ι → ℂ) :
    componentAt (complementEquiv ι) B f = complementSign Bᶜ * f Bᶜ :=
  rfl

theorem monomialAt_complementEquiv (B : Finset ι) (v : ℂ) :
    monomialAt (complementEquiv ι) B v = Pi.single Bᶜ (complementSign Bᶜ * v) := by
  refine funext fun A => ?_
  show complementSign A * (Pi.single B v : Finset ι → ℂ) Aᶜ = _
  rcases eq_or_ne A Bᶜ with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne, mul_zero]
    rintro rfl
    exact h (compl_compl A).symm

variable {Z : Type*} (f : Z → (configurationSpace n ℓ).Point)

theorem bottomColumn_splitEquiv (v : Finset {a // a ∈ P} → ℂ) (T : Finset (Root n ℓ)) (z : Z)
    (C' : Finset {a // a ∈ P}) :
    bottomColumn (splitEquiv e P) f (EquivariantFactorization.totalColumn X hX) v T z C' =
      ∑ C, v C * columnEntry hX e T (f z) (widen C) (widen C') := by
  rw [bottomColumn_apply, componentAt_column]
  exact Finset.sum_congr rfl fun C _ => by simp [joined]

theorem componentAt_bottomColumn (B B' : Finset {a // a ∈ P}) (v : ℂ) (T : Finset (Root n ℓ))
    (z : Z) :
    componentAt (complementEquiv {a // a ∈ P}) B'
        (bottomColumn (splitEquiv e P) f (EquivariantFactorization.totalColumn X hX)
          (monomialAt (complementEquiv {a // a ∈ P}) B v) T z) =
      complementSign B'ᶜ * complementSign Bᶜ * v *
        columnEntry hX e T (f z) (widen Bᶜ) (widen B'ᶜ) := by
  rw [componentAt_complementEquiv, bottomColumn_splitEquiv,
    Finset.sum_eq_single Bᶜ (fun C _ hC => ?_) fun h => absurd (Finset.mem_univ Bᶜ) h,
    monomialAt_complementEquiv]
  · rw [Pi.single_eq_same]
    ring
  · rw [monomialAt_complementEquiv, Pi.single_eq_of_ne hC, zero_mul]

omit [Fintype ι] in
theorem widen_inter (C : Finset {a // a ∈ P}) : widen C ∩ P = widen C :=
  Finset.inter_eq_left.2 fun a ha => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ha
    exact c.2

omit [Fintype ι] in
theorem widen_sdiff (C : Finset {a // a ∈ P}) : widen C \ P = ∅ :=
  Finset.sdiff_eq_empty_iff_subset.2 fun a ha => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ha
    exact c.2

/-- The equations outside `P` vanish at `z`, and one can move `X` so that those of `P` take the
values of any unit vector while the others stay zero, `F` being the pairing with `q` there. -/
def HasDualAt (F : (configurationSpace n ℓ).Point → ℂ)
    (row : ι → (configurationSpace n ℓ).Point → ℂ) (P : Finset ι)
    (q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ)
    (z : (configurationSpace n ℓ).Point) : Prop :=
  ∀ a₀ : {a // a ∈ P}, ∃ z' : (configurationSpace n ℓ).Point, z.g = z'.g ∧ z.Y = z'.Y ∧
    (∀ a, row a z' = if a = a₀.1 then 1 else 0) ∧ F z' = q a₀ z

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

/-- The raising part is the wedge with `q`. -/
theorem entry_raising {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    {z : (configurationSpace n ℓ).Point} (hq : HasDualAt F row P q z)
    {C C' : Finset {a // a ∈ P}} (h : C.card + 1 = C'.card) {a₀ : {a // a ∈ P}}
    (ha : a₀ ∈ C') (ha' : a₀ ∉ C) :
    columnEntry hX e ∅ z (widen C) (widen C') =
      if C = C'.erase a₀ then Forms.shuffle {a₀} C * q a₀ z else 0 := by
  obtain ⟨z', hg, hY, hrow, hF⟩ := hq a₀
  rw [hS.entry_congr hX ∅ (by
    simp only [widen_inter, widen_sdiff, Finset.card_map, Finset.card_empty]
    omega) hg hY]
  have hz : ∀ {A A' : Finset ι}, A'.card < A.card → (A' ≠ A.erase a₀.1 ∨ a₀.1 ∉ A) →
      columnEntry hX e ∅ z' A A' = 0 := fun {A A'} hlt h => by
    rw [hS.entry_contraction hX z' hlt, koszulCoeff]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [hrow]
    rcases eq_or_ne a a₀.1 with rfl | hne
    · rw [if_neg (h.resolve_right (not_not.2 ha))]
    · simp [hne]
  have hA₀ : a₀.1 ∈ widen C' := Finset.mem_map_of_mem _ ha
  have hA : a₀.1 ∉ widen C := fun hm => by
    obtain ⟨c, hc, he⟩ := Finset.mem_map.1 hm
    exact ha' (Subtype.ext (p := (· ∈ P)) he ▸ hc)
  have hcard : ((widen C').erase a₀.1).card = (widen C).card := by
    rw [Finset.card_erase_of_mem hA₀, Finset.card_map, Finset.card_map]
    omega
  have hsum := sum_entry_mul_entry hX (e := e) z' (widen C) ((widen C').erase a₀.1)
  rw [Finset.sum_eq_single (widen C') (fun B _ hB => ?_)
    fun hn => absurd (Finset.mem_univ _) hn] at hsum
  swap
  · rcases lt_trichotomy B.card (widen C).card with hlt | heq | hgt
    · rw [hz hlt (Or.inr hA), zero_mul]
    · rw [hS.entry_empty_eq_zero hX z' heq, zero_mul]
    · by_cases hh : a₀.1 ∈ B ∧ (widen C').erase a₀.1 = B.erase a₀.1
      · exact absurd (by rw [← Finset.insert_erase hh.1, ← hh.2, Finset.insert_erase hA₀]) hB
      · rw [hz (A := B) (by omega) ((not_and_or.1 hh).symm.imp id id), mul_zero]
  have hlt' : ((widen C').erase a₀.1).card < (widen C').card :=
    Finset.card_erase_lt_of_mem hA₀
  rw [hS.entry_contraction hX z' hlt', koszulCoeff,
    Finset.sum_eq_single_of_mem a₀.1 hA₀ fun b _ hb => by simp [hrow, hb],
    if_pos rfl, hrow, if_pos rfl, mul_one, hF] at hsum
  have he : (widen C').erase a₀.1 = widen (C'.erase a₀) :=
    (Finset.map_erase _ C' a₀).symm
  have hsh : Forms.shuffle ({a₀.1} : Finset ι) (widen (C'.erase a₀)) =
      Forms.shuffle {a₀} (C'.erase a₀) := by
    rw [← shuffle_widen {a₀} (C'.erase a₀)]
    simp [widen]
  rw [he, hsh] at hsum
  have hiff : widen C = widen (C'.erase a₀) ↔ C = C'.erase a₀ := (Finset.map_injective _).eq_iff
  have hsq := Forms.shuffle_mul_self {a₀} (C'.erase a₀)
  split_ifs at hsum ⊢ with h₁ h₂ h₂
  · rw [← h₁] at hsum hsq
    linear_combination Forms.shuffle {a₀} C * hsum -
      columnEntry hX e ∅ z' (widen C) (widen C') * hsq
  · exact absurd (hiff.2 h₁) h₂
  · exact absurd (hiff.1 h₂) h₁
  · linear_combination Forms.shuffle {a₀} (C'.erase a₀) * hsum -
      columnEntry hX e ∅ z' (widen C) (widen C') * hsq

/-- **Second stage**: on the complementary monomials in `P` the bottom columns are Koszul columns
for `q`. -/
theorem isKoszulColumns_complementEquiv
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    (hq : ∀ z, HasDualAt F row P q (f z)) :
    IsKoszulColumns (complementEquiv {a // a ∈ P})
      (bottomColumn (splitEquiv e P) f (EquivariantFactorization.totalColumn X hX))
      fun a z => q a (f z) where
  low B B' h v T z := by
    rw [componentAt_bottomColumn, hS.entry_eq_zero hX T (f z) (by
      have := Finset.card_compl_add_card B
      have := Finset.card_compl_add_card B'
      simp only [widen_inter, widen_sdiff, Finset.card_map, Finset.card_empty]
      omega), mul_zero]
  lead B B' h v T z := by
    rw [componentAt_bottomColumn]
    have h₁ := Finset.card_compl_add_card B
    have h₂ := Finset.card_compl_add_card B'
    by_cases hT : T = ∅
    swap
    · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
      rw [if_neg hT, hS.entry_eq_zero hX T (f z) (by
        simp only [widen_inter, widen_sdiff, Finset.card_map, Finset.card_empty]
        omega), mul_zero]
    subst hT
    rw [if_pos rfl, smul_eq_mul]
    obtain ⟨a₀, ha₀, ha₀'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show Bᶜ.card < B'ᶜ.card by omega)
    rw [hS.entry_raising hX (hq z) (by omega) ha₀ ha₀']
    rw [sum_erase_eq_complement h (fun a => q a (f z)) ha₀ ha₀']
    ring

/-- The diagonal of the part of degree one is zero. -/
theorem entry_diagonal (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n ℓ).Point → ℂ,
      c a = 0 ∧ (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n ℓ).ring)
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    {z : (configurationSpace n ℓ).Point} (hq : HasDualAt F row P q z)
    (C : Finset {a // a ∈ P}) (r : Root n ℓ) :
    columnEntry hX e {r} z (widen C) (widen C) = 0 := by
  induction C using Finset.induction with
  | empty =>
    rw [widen, Finset.map_empty, entry_eq, hS.bottom _ (Finset.singleton_ne_empty r), zero_add,
      Finset.sum_eq_single r (fun b _ hb => if_neg fun h =>
        hb (Finset.singleton_injective h).symm) fun h => absurd (Finset.mem_univ r) h, if_pos rfl,
      rootPart]
    simp only [IsKoszulStabilisation.coord_empty_rootSubgroup hS.rep hS.scaling, curveDeriv_const]
  | @insert a₀ C ha₀ ih =>
    obtain ⟨z', hg, hY, hrow', -⟩ := hq a₀
    have hcongr : ∀ C : Finset {a // a ∈ P},
        columnEntry hX e {r} z (widen C) (widen C) = columnEntry hX e {r} z' (widen C) (widen C) :=
      fun C =>
      hS.entry_congr hX {r} (by simp [widen_inter, widen_sdiff]) hg hY
    rw [hcongr] at ih ⊢
    have hA : a₀.1 ∉ widen C := fun hm => by
      obtain ⟨c, hc, he⟩ := Finset.mem_map.1 hm
      exact ha₀ (Subtype.ext (p := (· ∈ P)) he ▸ hc)
    have hins : widen (insert a₀ C) = insert a₀.1 (widen C) := Finset.map_insert _ _ _
    rw [hins]
    set A := widen C
    have hcard : A.card < (insert a₀.1 A).card := by
      rw [Finset.card_insert_of_notMem hA]
      omega
    have hfun : (fun w => columnEntry hX e ∅ w (insert a₀.1 A) A) =
        Forms.shuffle {a₀.1} A • row a₀.1 := funext fun w => by
      rw [hS.entry_contraction hX w hcard, koszulCoeff,
        Finset.sum_eq_single_of_mem a₀.1 (Finset.mem_insert_self _ _) fun b hb hne => if_neg ?_,
        if_pos (Finset.erase_insert hA).symm, Pi.smul_apply, smul_eq_mul]
      intro he
      have hb' := (Finset.mem_insert.1 hb).resolve_left hne
      rw [he, Finset.mem_erase] at hb'
      exact hb'.1 rfl
    have hl : (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r
          (fun w => columnEntry hX e ∅ w (insert a₀.1 A) A) z' = 0 := by
      rw [hfun, BorelSpace.lie_smul (fun v => const_mem_regularMaps v) r _
        (regularMaps_complex.2 (hrow a₀.1))]
      obtain ⟨c, hc, he⟩ := hlie r a₀.1 a₀.2
      rw [he, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_eq_zero fun b _ => ?_, smul_zero]
      rw [Pi.mul_apply, hrow']
      split_ifs with hb
      · rw [hb, hc, Pi.zero_apply, zero_mul]
      · rw [mul_zero]
    have hz : ∀ {A₁ A₂ : Finset ι}, A₂.card < A₁.card → (A₂ ≠ A₁.erase a₀.1 ∨ a₀.1 ∉ A₁) →
        columnEntry hX e ∅ z' A₁ A₂ = 0 := fun {A₁ A₂} hlt h => by
      rw [hS.entry_contraction hX z' hlt, koszulCoeff]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [hrow']
      rcases eq_or_ne a a₀.1 with rfl | hne
      · rw [if_neg (h.resolve_right (not_not.2 ha))]
      · simp [hne]
    have h := lie_add_sum_entry hX (e := e) r z' (insert a₀.1 A) A
    rw [hl, zero_add, Finset.sum_eq_single A (fun B _ hB => ?_)
        (fun hn => absurd (Finset.mem_univ _) hn), Finset.sum_eq_single (insert a₀.1 A)
        (fun B _ hB => ?_) (fun hn => absurd (Finset.mem_univ _) hn), ih, mul_zero, zero_sub,
      congrFun hfun z', Pi.smul_apply, hrow', if_pos rfl, smul_eq_mul, mul_one] at h
    · have hne : Forms.shuffle ({a₀.1} : Finset ι) A ≠ 0 := fun h0 => by
        simpa [h0] using Forms.shuffle_mul_self ({a₀.1} : Finset ι) A
      exact (mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_right hne
    · by_cases hlt : B.card < (insert a₀.1 A).card
      · rw [hS.entry_eq_zero hX {r} z' (Or.inl (by rw [Finset.card_singleton]; omega)), zero_mul]
      · by_cases hh : a₀.1 ∈ B ∧ A = B.erase a₀.1
        · exact absurd (by rw [hh.2, Finset.insert_erase hh.1]) hB
        · rw [hz (A₁ := B) (by omega) ((not_and_or.1 hh).symm.imp id id), mul_zero]
    · by_cases hlt : A.card < B.card
      · rw [hS.entry_eq_zero hX {r} z' (Or.inl (by rw [Finset.card_singleton]; omega)), mul_zero]
      · rw [hz (A₁ := insert a₀.1 A) (by omega) (Or.inl (by rwa [Finset.erase_insert hA])),
          zero_mul]

/-- **The last bottom**: the operator induced on it is zero. -/
theorem bottomColumn_eq_zero (hlie : ∀ r a, a ∈ P → ∃ c : ι → (configurationSpace n ℓ).Point → ℂ,
      c a = 0 ∧ (configurationSpace n ℓ).lie
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) ℂ) r (row a) = ∑ b, c b * row b)
    (hrow : ∀ a, row a ∈ (configurationSpace n ℓ).ring)
    {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    (hq : ∀ z, HasDualAt F row P q (f z)) {Z' : Type*} (g : Z' → Z) :
    bottomColumn (complementEquiv {a // a ∈ P}) g
      (bottomColumn (splitEquiv e P) f (EquivariantFactorization.totalColumn X hX)) = 0 := by
  refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
  rw [bottomColumn_apply, componentAt_bottomColumn, Finset.compl_empty]
  suffices columnEntry hX e T (f (g z)) (widen (Finset.univ : Finset {a // a ∈ P}))
      (widen Finset.univ) = 0 by rw [this, mul_zero]; rfl
  rcases Nat.lt_or_ge 1 T.card with h | h
  · exact hS.entry_eq_zero hX T _ (Or.inl (by omega))
  rcases (show T.card = 0 ∨ T.card = 1 by omega) with h | h
  · rw [Finset.card_eq_zero.1 h]
    exact hS.entry_empty_eq_zero hX _ rfl
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 h
    exact hS.entry_diagonal hX hlie hrow (hq (g z)) _ r

/-- The sign on the last bottom. -/
theorem bottomPart_sign (h : Even (p₀ + P.card)) :
    bottomPart (complementEquiv {a // a ∈ P}) (bottomPart (splitEquiv e P) X.sign) = 1 := by
  refine LinearMap.ext fun v => ?_
  show componentAt (complementEquiv _) ∅ (componentAt (splitEquiv e P) ∅
    (X.sign (monomialAt (splitEquiv e P) ∅ (monomialAt (complementEquiv _) ∅ v)))) = v
  rw [componentAt_complementEquiv, componentAt_splitEquiv_of_diagonal hS.sign, if_pos rfl,
    monomialAt_complementEquiv, Finset.compl_empty, Pi.single_eq_same]
  have hj : (joined (∅ : Finset {a // a ∉ P}) (Finset.univ : Finset {a // a ∈ P})).card =
      P.card := by
    simp [card_joined]
  rw [hj, h.neg_one_pow, one_mul, ← mul_assoc, complementSign_mul_self, one_mul]

end IsSplitBasis

end OblomkovRozansky
