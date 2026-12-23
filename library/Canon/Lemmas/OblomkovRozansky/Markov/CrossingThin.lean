/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingSlice
import Canon.Lemmas.OblomkovRozansky.Markov.ThinQuotient

/-!
# A level of a first crossing on the thin space

The top monomial of a level of a first crossing leaves on the thin space the monomials without
generators of the first column of `X̃`.  Split along those of the block of `X̃` and the generator
of the crossing, their differential lowers the degree only by the contraction with the equations
of the row space, so the level has the homology of its bottom there: the monomials in the
generators of the first column of `u`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.ThinGen`, `OblomkovRozansky.Markov.RowMonomial`: the two kinds of
  generators.
* `OblomkovRozansky.Markov.IsCrossingSlice.rowLevel`: the level on the row space.

## Main results

* `OblomkovRozansky.Markov.IsCrossingSlice.nonempty_homology_rowLevel`: the homologies agree.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n v : ℕ}

/-! ### The monomials -/

/-- The generators of the crossing involving `X` outside the first column of `X̃`. -/
abbrev ThinGen (i : Fin (n + 1 - 1)) : Type :=
  {a : Root (n + 1) 2 // a ∈ crossingRoots i ∧ a ∉ vanX n}

/-- The monomials of degree `v` in the generators of the first column of `u`. -/
abbrev RowMonomial (i : Fin (n + 1 - 1)) (v : ℕ) : Type :=
  {B : Finset (Root (n + 1) 2) // B ⊆ vanU i ∧ B.card = v}

section Thin

variable {i : Fin (n + 1 - 1)} (hi : i.val = 0)

include hi in
theorem disjoint_crossingRoots_blockU : Disjoint (crossingRoots i) (blockU n) :=
  Finset.disjoint_right.2 fun _ ha => (notMem_crossingRoots_iff hi).2 (Or.inr ha)

theorem disjoint_vanU_blockU : Disjoint (vanU i) (blockU n) :=
  Finset.disjoint_left.2 fun _ h h' => (mem_blockU.1 h').2 (mem_vanU.1 h).2

theorem disjoint_crossingRoots_vanU : Disjoint (crossingRoots i) (vanU i) :=
  Finset.disjoint_right.2 fun _ ha => (mem_vanU.1 ha).1

theorem widen_subset_crossingRoots (C : Finset (ThinGen i)) : widen C ⊆ crossingRoots i :=
  fun _ ha => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2.1

theorem disjoint_widen_vanX (C : Finset (ThinGen i)) : Disjoint (widen C) (vanX n) :=
  Finset.disjoint_left.2 fun _ ha => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2.2

theorem RowMonomial.disjoint_crossingRoots (B : RowMonomial i v) :
    Disjoint B.1 (crossingRoots i) :=
  (disjoint_crossingRoots_vanU.mono_right B.2.1).symm

theorem disjoint_widen_row (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    Disjoint (widen C) B.1 :=
  B.disjoint_crossingRoots.symm.mono_left (widen_subset_crossingRoots C)

theorem disjoint_widen_vanX_union (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    Disjoint (widen C) (vanX n ∪ B.1) :=
  Finset.disjoint_union_right.2 ⟨disjoint_widen_vanX C, disjoint_widen_row C B⟩

theorem RowMonomial.disjoint_vanX (B : RowMonomial i v) : Disjoint B.1 (vanX n) :=
  B.disjoint_crossingRoots.mono_right vanX_subset_crossingRoots

/-- The monomial with the generators `C` and `B`. -/
def thinJoin (C : Finset (ThinGen i)) (B : RowMonomial i v) : RestMonomial i v :=
  ⟨⟨widen C ∪ B.1, Finset.disjoint_union_left.2
      ⟨(disjoint_crossingRoots_blockU hi).mono_left (widen_subset_crossingRoots C),
        disjoint_vanU_blockU.mono_left B.2.1⟩, by
    rw [Finset.union_sdiff_distrib,
      Finset.sdiff_eq_empty_iff_subset.2 (widen_subset_crossingRoots C), Finset.empty_union,
      Finset.sdiff_eq_self_iff_disjoint.2 B.disjoint_crossingRoots, B.2.2]⟩,
    Finset.disjoint_union_left.2 ⟨disjoint_widen_vanX C, B.disjoint_vanX⟩⟩

/-- The monomials without generators of the first column of `X̃` as the pairs of the two kinds. -/
def thinMonomialEquiv : RestMonomial i v ≃ Finset (ThinGen i) × RowMonomial i v where
  toFun R := (Finset.univ.filter fun a => a.1 ∈ R.1.1,
    ⟨R.1.1 \ crossingRoots i, fun a ha => by
      obtain ⟨ha, hP⟩ := Finset.mem_sdiff.1 ha
      exact ((notMem_crossingRoots_iff hi).1 hP).resolve_right
        fun h => Finset.disjoint_left.1 R.1.2.1 ha h, R.1.2.2⟩)
  invFun p := thinJoin hi p.1 p.2
  left_inv R := by
    refine Subtype.ext (Subtype.ext ?_)
    ext a
    simp only [thinJoin, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype, Finset.mem_sdiff]
    refine ⟨?_, fun ha => ?_⟩
    · rintro (⟨b, hb, rfl⟩ | h)
      exacts [hb, h.1]
    · by_cases hP : a ∈ crossingRoots i
      · exact Or.inl ⟨⟨a, hP, Finset.disjoint_left.1 R.2 ha⟩, ha, rfl⟩
      · exact Or.inr ⟨ha, hP⟩
  right_inv := by
    rintro ⟨C, B⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext a
      simp only [thinJoin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Function.Embedding.coe_subtype]
      refine ⟨?_, fun h => Or.inl ⟨a, h, rfl⟩⟩
      rintro (⟨b, hb, h⟩ | h)
      · rwa [← Subtype.ext h]
      · exact absurd a.2.1 (Finset.disjoint_left.1 B.disjoint_crossingRoots h)
    · show (widen C ∪ B.1) \ crossingRoots i = B.1
      rw [Finset.union_sdiff_distrib,
        Finset.sdiff_eq_empty_iff_subset.2 (widen_subset_crossingRoots C), Finset.empty_union,
        Finset.sdiff_eq_self_iff_disjoint.2 B.disjoint_crossingRoots]

theorem thinMonomialEquiv_join (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    thinMonomialEquiv hi (thinJoin hi C B) = (C, B) :=
  (thinMonomialEquiv hi).apply_symm_apply (C, B)

/-- The whole monomial of the level. -/
abbrev fullJoin (C : Finset (ThinGen i)) (B : RowMonomial i v) : LevelMonomial i v :=
  levelJoin Finset.univ (thinJoin hi C B)

theorem coe_fullJoin (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    (fullJoin hi C B).1 = vanX n ∪ (widen C ∪ B.1) := by
  show Finset.univ.map (vanXRoot n).toEmbedding ∪ (widen C ∪ B.1) = _
  rw [map_vanXRoot_univ]

theorem fullJoin_inj {C C' : Finset (ThinGen i)} {B B' : RowMonomial i v}
    (h : fullJoin hi C B = fullJoin hi C' B') : C = C' ∧ B = B' := by
  have h' : thinJoin hi C B = thinJoin hi C' B' := by
    rw [← levelRest_join (Finset.univ : Finset (Fin n)) (thinJoin hi C B),
      show levelJoin Finset.univ (thinJoin hi C B) = _ from h, levelRest_join]
  simpa [thinMonomialEquiv_join] using congrArg (thinMonomialEquiv hi) h'

theorem card_vanX : (vanX n).card = n := by
  rw [← map_vanXRoot_univ, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem card_fullJoin (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    (fullJoin hi C B).1.card = n + C.card + v := by
  rw [coe_fullJoin, Finset.card_union_of_disjoint
    (Finset.disjoint_union_right.2 ⟨(disjoint_widen_vanX C).symm, B.disjoint_vanX.symm⟩),
    Finset.card_union_of_disjoint (disjoint_widen_row C B), Finset.card_map, B.2.2, card_vanX,
    add_assoc]

/-- The sign of moving the generators involving `X` to the front. -/
abbrev genSign (C : Finset (ThinGen i)) (B : RowMonomial i v) : ℂ :=
  Forms.shuffle (widen C) (vanX n ∪ B.1)

theorem genSign_empty (B : RowMonomial i v) : genSign (∅ : Finset (ThinGen i)) B = 1 := by
  simp [genSign, Forms.shuffle]

/-- The coefficient of the splitting. -/
abbrev thinCoeff (C : Finset (ThinGen i)) (B : RowMonomial i v) : ℂ :=
  columnSign Finset.univ (thinJoin hi C B) * genSign C B

theorem thinCoeff_mul_self (C : Finset (ThinGen i)) (B : RowMonomial i v) :
    thinCoeff hi C B * thinCoeff hi C B = 1 := by
  rw [mul_mul_mul_comm, Forms.shuffle_mul_self, Forms.shuffle_mul_self, one_mul]

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The coefficients along the generators involving `X`, twisted by the parity. -/
def thinSplit (σ : Module.End ℂ M) (hσ : ∀ x, σ (σ x) = x) :
    (RestMonomial i v → M) ≃ₗ[ℂ] (Finset (ThinGen i) → RowMonomial i v → M) where
  toFun f C B := thinCoeff hi C B • (σ ^ C.card) (f (thinJoin hi C B))
  invFun g R := thinCoeff hi (thinMonomialEquiv hi R).1 (thinMonomialEquiv hi R).2 •
    (σ ^ (thinMonomialEquiv hi R).1.card)
      (g (thinMonomialEquiv hi R).1 (thinMonomialEquiv hi R).2)
  map_add' f g := funext fun C => funext fun B => by simp [smul_add]
  map_smul' c f := funext fun C => funext fun B => by simp [smul_comm c]
  left_inv f := funext fun R => by
    dsimp only
    rw [map_smul, pow_pow_self hσ, smul_smul, thinCoeff_mul_self, one_smul]
    exact congrArg f ((thinMonomialEquiv hi).symm_apply_apply R)
  right_inv g := funext fun C => funext fun B => by
    simp only [thinMonomialEquiv_join]
    rw [map_smul, pow_pow_self hσ, smul_smul, thinCoeff_mul_self, one_smul]

variable {X : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  {e : Module.Basis (Finset (Root (n + 1) 2)) ℂ X.carrier}
  {P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ)}
  {Ψ : P.carrier ≃ₗ[ℂ] (LevelMonomial i v → M)}
  {ρ : Representation ℂ (EquivGroup Unit (n + 1) 1) M} {σ : Module.End ℂ M}
  {d : (thinSpace n).Field M M} {p₀ q₀ : ℕ} (hP : IsCrossingSlice e P Ψ ρ σ d p₀)
  {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ q₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)

/-- The value of a split monomial. -/
theorem monomialAt_thinSplit_apply (hσ : ∀ x, σ (σ x) = x) (C D : Finset (ThinGen i))
    (w : RowMonomial i v → M) (B : RowMonomial i v) :
    monomialAt (thinSplit hi σ hσ) C w (thinJoin hi D B) =
      if D = C then thinCoeff hi C B • (σ ^ C.card) (w B) else 0 := by
  show thinCoeff hi _ _ • (σ ^ _) ((Pi.single C w : Finset (ThinGen i) → _) _ _) = _
  rw [thinMonomialEquiv_join]
  split_ifs with hD
  · subst hD
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hD, Pi.zero_apply, map_zero, smul_zero]

/-- The signs and parities of two splittings in a component. -/
theorem smul_pow_comp {F : M →ₗ[ℂ] M} (k k' l : ℕ) {a a' b b' : ℂ} (hb : b * b = 1)
    (hb' : b' * b' = 1) (x : M) :
    (b' * a') • (σ ^ k') ((b' * b) • (σ ^ l) (F ((σ ^ l) ((b * a) • (σ ^ k) x)))) =
      (a * a') • (σ ^ (k' + l)) (F ((σ ^ (l + k)) x)) := by
  simp only [map_smul, smul_smul, pow_add, Module.End.mul_apply]
  congr 1
  linear_combination (a * a' * (b * b)) * hb' + a * a' * hb

namespace IsCrossingSlice

/-- The level on the thin space. -/
abbrev thinLevel : MixedFactorization (thinSpace n) (0 : ThinPoint n → ℂ) :=
  (hP.isTopMonomial hi hS hX).thinObj

/-- Its monomials along the generators involving `X`. -/
def thinSplitLevel :
    (thinLevel hi hP hS hX).carrier ≃ₗ[ℂ] (Finset (ThinGen i) → RowMonomial i v → M) :=
  thinSplit hi σ hP.sign_sign

include hP in
/-- A coefficient of an operator on the top monomial along the generators involving `X`. -/
theorem componentAt_thinSplit (L : P.carrier →ₗ[ℂ] P.carrier)
    (C C' : Finset (ThinGen i)) (w : RowMonomial i v → M) (B' : RowMonomial i v) :
    componentAt (thinSplit hi σ hP.sign_sign) C' (componentAt hP.split Finset.univ
        (L (monomialAt hP.split Finset.univ
          (monomialAt (thinSplit hi σ hP.sign_sign) C w)))) B' =
      ∑ B, (genSign C B * genSign C' B') • (σ ^ (C'.card + n))
        (Ψ (L (Ψ.symm (Pi.single (fullJoin hi C B) ((σ ^ (n + C.card)) (w B)))))
          (fullJoin hi C' B')) := by
  show thinCoeff hi C' B' • (σ ^ C'.card) (componentAt (Ψ ≪≫ₗ sliceSplit σ hP.sign_sign)
    Finset.univ (L (monomialAt (Ψ ≪≫ₗ sliceSplit σ hP.sign_sign) Finset.univ _))
      (thinJoin hi C' B')) = _
  rw [componentAt_sliceSplit, ← (thinMonomialEquiv hi).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single C (fun D _ hD => Finset.sum_eq_zero fun B _ => by
      rw [show (thinMonomialEquiv hi).symm (D, B) = thinJoin hi D B from rfl,
        monomialAt_thinSplit_apply hi hP.sign_sign, if_neg hD]
      simp) fun h => absurd (Finset.mem_univ _) h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [show (thinMonomialEquiv hi).symm (C, B) = thinJoin hi C B from rfl,
    monomialAt_thinSplit_apply hi hP.sign_sign, if_pos rfl, Finset.card_univ, Fintype.card_fin]
  exact smul_pow_comp (F := LinearMap.proj (fullJoin hi C' B') ∘ₗ Ψ.toLinearMap ∘ₗ L ∘ₗ
      Ψ.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ : LevelMonomial i v => M) (fullJoin hi C B))
    C.card C'.card n (a := genSign C B) (a' := genSign C' B')
    (b := columnSign Finset.univ (thinJoin hi C B))
    (b' := columnSign Finset.univ (thinJoin hi C' B'))
    (Forms.shuffle_mul_self _ _) (Forms.shuffle_mul_self _ _) (w B)

include hi hS in
theorem thinLevel_graded (h : EquivGroup Unit (n + 1) 1) (C C' : Finset (ThinGen i))
    (hC : C.card ≠ C'.card) (w : RowMonomial i v → M) :
    componentAt (thinSplitLevel hi hP hS hX) C'
      ((thinLevel hi hP hS hX).rep h (monomialAt (thinSplitLevel hi hP hS hX) C w)) = 0 :=
  funext fun B' => by
    refine (hP.componentAt_thinSplit hi (P.rep h) C C' w B').trans
      (Finset.sum_eq_zero fun B _ => ?_)
    rw [hP.rep]
    by_cases hc : e.coord (fullJoin hi C' B').1
        (X.rep (closureHom (n + 1) h) (e (fullJoin hi C B).1)) = 0
    · rw [hc, zero_smul, map_zero, smul_zero]
    · have := (isRaise_of_coord_rep_ne_zero hi hS hc).card_eq
      rw [card_fullJoin, card_fullJoin] at this
      exact absurd (by omega) hC

theorem thinLevel_graded_sign (C C' : Finset (ThinGen i)) (hC : C.card ≠ C'.card)
    (w : RowMonomial i v → M) :
    componentAt (thinSplitLevel hi hP hS hX) C'
      ((thinLevel hi hP hS hX).sign (monomialAt (thinSplitLevel hi hP hS hX) C w)) = 0 :=
  funext fun B' => by
    refine (hP.componentAt_thinSplit hi P.sign C C' w B').trans
      (Finset.sum_eq_zero fun B _ => ?_)
    rw [hP.sign, if_neg fun h => hC (by rw [(fullJoin_inj hi h).1]), map_zero, smul_zero]

include hS in
/-- Where the number of generators falls a component is the contraction, without forms. -/
theorem sliceEntry_drop {T : Finset (Root (n + 1) 1)} (y : (columnSection n).Point)
    {A A' : Finset (Root (n + 1) 2)} (h : A'.card < A.card) :
    sliceEntry e T y A A' =
      if T = ∅ then koszulCoeff (crossingRow i) (swapPoint y) A A' else 0 := by
  split_ifs with hT
  · subst hT
    rw [sliceEntry, Finset.sum_eq_single ∅ (fun U _ hU => ?_) fun h => absurd (Finset.mem_univ _) h,
      show Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) ∅ ∅ = 1 by
        simp [Forms.reindexCoeff, Forms.single_apply_self], one_mul, hS.contraction _ _ _ h]
    rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h => hU (Finset.card_eq_zero.1 h.symm)),
      zero_mul]
  · refine Finset.sum_eq_zero fun U _ => ?_
    rcases U.eq_empty_or_nonempty with rfl | hU
    · rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h => hT (Finset.card_eq_zero.1 h)), zero_mul]
    · rw [hS.diff_eq_zero U _ (Or.inl (by have := hU.card_pos; omega)), mul_zero]

theorem thinLevel_low (T : Finset (Root (n + 1) 1)) (z : ThinPoint n)
    (C C' : Finset (ThinGen i)) (hlt : C'.card < C.card)
    (h : T ≠ ∅ ∨ C'.card + 1 < C.card) (w : RowMonomial i v → M) :
    componentAt (thinSplitLevel hi hP hS hX) C'
      ((thinLevel hi hP hS hX).diff T z (monomialAt (thinSplitLevel hi hP hS hX) C w)) = 0 :=
  funext fun B' => by
    obtain ⟨y, rfl⟩ := thinPoint_surjective z
    erw [IsTopMonomial.thinObj_diff]
    refine (hP.componentAt_thinSplit hi (P.diff T y) C C' w B').trans
      (Finset.sum_eq_zero fun B _ => ?_)
    have hne : fullJoin hi C B ≠ fullJoin hi C' B' := fun he =>
      hlt.ne (by rw [(fullJoin_inj hi he).1])
    rw [hP.diff, if_neg hne, zero_add,
      sliceEntry_drop hS y (by rw [card_fullJoin, card_fullJoin]; omega)]
    by_cases hT : T = ∅
    · have h' := h.resolve_left (not_not.2 hT)
      rw [if_pos hT, koszulCoeff, Finset.sum_eq_zero fun a ha => if_neg fun he => ?_, zero_smul,
        map_zero, smul_zero]
      have hc := congrArg Finset.card he
      rw [Finset.card_erase_of_mem ha, card_fullJoin, card_fullJoin] at hc
      omega
    · rw [if_neg hT, zero_smul, map_zero, smul_zero]

end IsCrossingSlice

/-- A generator in front of a monomial without it. -/
theorem genSign_mul_erase {C : Finset (ThinGen i)} {a : ThinGen i} (ha : a ∈ C)
    (B : RowMonomial i v) :
    genSign C B * genSign (C.erase a) B *
      Forms.shuffle {a.1} (fullJoin hi (C.erase a) B).1 = Forms.shuffle {a} (C.erase a) := by
  set C' := C.erase a
  have h₁ : genSign C B = Forms.shuffle {a.1} (vanX n ∪ B.1) * genSign C' B := by
    have hC : widen C = {a.1} ∪ widen C' := by
      rw [← Finset.insert_erase ha]
      rw [widen, Finset.map_insert, Finset.insert_eq]
      rfl
    rw [genSign, hC, Forms.shuffle_union_left (by simp [C'])]
  have h₂ : Forms.shuffle {a.1} (fullJoin hi C' B).1 =
      Forms.shuffle {a.1} (vanX n ∪ B.1) * Forms.shuffle {a} C' := by
    rw [coe_fullJoin, ← Finset.union_assoc, Finset.union_comm (vanX n) (widen C'),
      Finset.union_assoc, Forms.shuffle_union_right _ (disjoint_widen_vanX_union C' B),
      show ({a.1} : Finset (Root (n + 1) 2)) = widen {a} from
        (Finset.map_singleton (Function.Embedding.subtype _) a).symm,
      shuffle_widen, mul_comm]
  rw [h₁, h₂]
  linear_combination Forms.shuffle {a} C' *
    (Forms.shuffle_mul_self {a.1} (vanX n ∪ B.1) * (genSign C' B * genSign C' B) +
      Forms.shuffle_mul_self (widen C') (vanX n ∪ B.1))

/-- The contraction between the monomials. -/
theorem koszulCoeff_fullJoin (z : (configurationSpace (n + 1) 2).Point)
    {C C' : Finset (ThinGen i)} (B B' : RowMonomial i v) :
    koszulCoeff (crossingRow i) z (fullJoin hi C B).1 (fullJoin hi C' B').1 =
      ∑ a ∈ C, if C' = C.erase a ∧ B' = B then
        Forms.shuffle {a.1} (fullJoin hi C' B').1 * crossingRow i a.1 z else 0 := by
  have herase : ∀ a ∈ C, (fullJoin hi C B).1.erase a.1 = (fullJoin hi (C.erase a) B).1 :=
    fun a _ => by
      rw [coe_fullJoin, coe_fullJoin, Finset.erase_union_distrib, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem a.2.2, Finset.erase_eq_of_notMem fun h =>
          Finset.disjoint_left.1 B.disjoint_crossingRoots h a.2.1, widen, widen,
        Finset.map_erase]
      rfl
  have hsub : widen C ⊆ (fullJoin hi C B).1 := fun a ha => by
    rw [coe_fullJoin]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha)
  rw [koszulCoeff, ← Finset.sum_subset hsub fun a ha haC => if_neg fun he => ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun a ha => if_ctx_congr ?_ (fun _ => rfl) fun _ => rfl
    show (fullJoin hi C' B').1 = (fullJoin hi C B).1.erase a.1 ↔ _
    rw [herase a ha]
    exact ⟨fun h => fullJoin_inj hi (Subtype.ext h), fun h => by rw [h.1, h.2]⟩
  · have haA := ha
    rw [coe_fullJoin, Finset.mem_union, Finset.mem_union] at ha
    rcases ha with ha | ha | ha
    · have hA' : a ∈ (fullJoin hi C' B').1 := by
        rw [coe_fullJoin]
        exact Finset.mem_union_left _ ha
      rw [he] at hA'
      exact Finset.notMem_erase a _ hA'
    · exact haC ha
    · have h₁ : ((fullJoin hi C' B').1 \ crossingRoots i).card + 1 =
          ((fullJoin hi C B).1 \ crossingRoots i).card := by
        rw [he, Finset.erase_sdiff_comm, Finset.card_erase_add_one]
        exact Finset.mem_sdiff.2 ⟨haA, Finset.disjoint_left.1 B.disjoint_crossingRoots ha⟩
      rw [(fullJoin hi C' B').2.2, (fullJoin hi C B).2.2] at h₁
      omega

end Thin

/-! ### The equations of the row space -/

section Rows

variable {m : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] {i : Fin (m + 1 + 1 - 1)} (hi : i.val = 0)

include hi in
theorem rightStrand_eq_one : rightStrand (n := m + 1 + 1) i = 1 :=
  Fin.ext (by simp [rightStrand, hi])

/-- The generator of an equation of the row space. -/
def rowGen : Option (Root (m + 1) 1) → ThinGen i
  | none => ⟨crossingRoot i, mem_crossingRoots.2 (Or.inr rfl), fun h => by
      simp [mem_vanX, crossingRoot] at h⟩
  | some b => ⟨⟨0, b.row.succ, b.col.succ, Fin.succ_lt_succ_iff.2 b.row_lt_col⟩,
      mem_crossingRoots.2 (Or.inl rfl), fun h => Fin.succ_ne_zero _ (mem_vanX.1 h).2⟩

theorem rowGen_bijective : Function.Bijective (rowGen (i := i)) := by
  refine ⟨?_, fun a => ?_⟩
  · rintro (_ | b) (_ | b') h <;>
      simp only [rowGen, Subtype.mk.injEq, crossingRoot] at h
    · rfl
    · exact absurd (show (1 : Fin 2) = 0 from congrArg Root.copy h) (by decide)
    · exact absurd (show (0 : Fin 2) = 1 from congrArg Root.copy h) (by decide)
    · exact congrArg some (Root.ext' (Subsingleton.elim _ _)
        (Fin.succ_injective _ (congrArg Root.row h)) (Fin.succ_injective _ (congrArg Root.col h)))
  · obtain ⟨⟨k, r, c, hrc⟩, hP, hX⟩ := a
    rcases mem_crossingRoots.1 hP with hk | hk
    · obtain rfl : k = 0 := hk
      obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.2 fun h => hX (mem_vanX.2 ⟨rfl, h⟩)
      obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hrc)
      exact ⟨some ⟨0, r, c, Fin.succ_lt_succ_iff.1 hrc⟩, rfl⟩
    · exact ⟨none, Subtype.ext hk.symm⟩

/-- The generators as the indices of the equations. -/
def thinGenEquiv : ThinGen i ≃ Option (Root (m + 1) 1) :=
  (Equiv.ofBijective rowGen rowGen_bijective).symm

include hi in
/-- On the section the equations of the generators are those of the row space. -/
theorem crossingRow_thinGen (a : ThinGen i) (y : (columnSection (m + 1)).Point) :
    crossingRow i a.1 (swapPoint y) =
      (thinRow 1 (thinGenEquiv a) : ThinPoint (m + 1) → ℂ) (thinPoint y) := by
  obtain ⟨o, rfl⟩ := (thinGenEquiv (i := i)).symm.surjective a
  rw [Equiv.apply_symm_apply]
  show crossingRow i (rowGen o).1 _ = _
  rcases o with _ | b
  · show crossingRow i (crossingRoot i) (swapPoint y) = _
    rw [crossingRow_crossingRoot, thinRow_none, one_mul]
    simp only [transition_swapPoint, framedX_swapPoint, leftStrand_eq_zero hi,
      rightStrand_eq_one hi]
    simp
  · rw [thinRow_some, crossingRow_of_ne, unitRow]
    · refine (if_pos rfl).trans ?_
      rw [framedX_swapPoint]
      rfl
    · intro h
      simpa [rowGen, crossingRoot] using congrArg Root.copy h

variable {X : MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}
  {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ X.carrier}
  {P : MixedFactorization (columnSection (m + 1))
    (0 : (columnSection (m + 1)).Point → ℂ)}
  {Ψ : P.carrier ≃ₗ[ℂ] (LevelMonomial i v → M)}
  {ρ : Representation ℂ (EquivGroup Unit (m + 1 + 1) 1) M} {σ : Module.End ℂ M}
  {d : (thinSpace (m + 1)).Field M M} {p₀ q₀ : ℕ} (hP : IsCrossingSlice e P Ψ ρ σ d p₀)
  {χ₀ : StrongGroup (GL (Fin (m + 1 + 1)) ℂ) (m + 1 + 1) 2 → ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ q₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)

namespace IsCrossingSlice

theorem thinLevel_lead (z : (thinSpace (m + 1)).Point) (C C' : Finset (ThinGen i))
    (hC : C'.card + 1 = C.card) (w : RowMonomial i v → M) :
    componentAt (thinSplitLevel hi hP hS hX) C'
        ((thinLevel hi hP hS hX).diff ∅ z (monomialAt (thinSplitLevel hi hP hS hX) C w)) =
      koszulCoeff (fun a => (thinRow 1 (thinGenEquiv a) : ThinPoint (m + 1) → ℂ)) z C C' • w :=
  funext fun B' => by
    obtain ⟨y, rfl⟩ := thinPoint_surjective z
    erw [IsTopMonomial.thinObj_diff]
    refine (hP.componentAt_thinSplit hi (P.diff ∅ y) C C' w B').trans ?_
    rw [Pi.smul_apply, koszulCoeff, Finset.sum_smul]
    have hterm : ∀ B, (genSign C B * genSign C' B') • (σ ^ (C'.card + (m + 1)))
        (Ψ (P.diff ∅ y (Ψ.symm (Pi.single (fullJoin hi C B) ((σ ^ (m + 1 + C.card)) (w B)))))
          (fullJoin hi C' B')) =
        ∑ a ∈ C, (if C' = C.erase a ∧ B' = B then
          genSign C B * genSign C' B' * (Forms.shuffle {a.1} (fullJoin hi C' B').1 *
            crossingRow i a.1 (swapPoint y)) else 0) • w B := fun B => by
      have hne : fullJoin hi C B ≠ fullJoin hi C' B' := fun h => by
        have := (fullJoin_inj hi h).1
        subst this
        omega
      rw [hP.diff, if_neg hne, zero_add,
        sliceEntry_drop hS y (by rw [card_fullJoin, card_fullJoin]; omega), if_pos rfl,
        map_smul, Finset.card_empty, add_zero, pow_one, ← Module.End.mul_apply (σ ^ _) σ,
        ← pow_succ, show C'.card + (m + 1) + 1 = m + 1 + C.card by omega,
        pow_pow_self hP.sign_sign, smul_smul, koszulCoeff_fullJoin, Finset.mul_sum,
        Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_ite, mul_zero]
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hCa : C' = C.erase a
    · subst hCa
      rw [Finset.sum_eq_single B' (fun B _ hB => by rw [if_neg fun h => hB h.2.symm, zero_smul])
        fun h => absurd (Finset.mem_univ _) h, if_pos ⟨rfl, rfl⟩, if_pos rfl,
        crossingRow_thinGen hi, ← mul_assoc, genSign_mul_erase hi ha]
    · rw [Finset.sum_eq_zero fun B _ => by rw [if_neg fun h => hCa h.1, zero_smul], if_neg hCa,
        zero_smul]

/-- **The level on the row space.** -/
def rowLevel : MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ) :=
  rowQuotient (thinGenEquiv (i := i)) one_ne_zero (Φ := thinSplitLevel hi hP hS hX)
    (thinLevel_graded hi hP hS hX) (thinLevel_graded_sign hi hP hS hX)
    (thinLevel_low hi hP hS hX) (thinLevel_lead hi hP hS hX)

theorem rowLevel_rep (h : EquivGroup Unit (m + 2) 1) (u : RowMonomial i v → M)
    (B' : RowMonomial i v) :
    (rowLevel hi hP hS hX).rep h u B' = ∑ B,
      e.coord (fullJoin hi ∅ B').1
          (X.rep (closureHom (m + 1 + 1) h) (e (fullJoin hi ∅ B).1)) •
        (σ ^ (m + 1)) (ρ h ((σ ^ (m + 1)) (u B))) := by
  conv_lhs => rw [← componentAt_monomialAt_self (thinSplitLevel hi hP hS hX) ∅ u]
  refine (congrFun (rowQuotient_rep (thinGenEquiv (i := i)) one_ne_zero _ _ _ _ h _) B').trans
    ((hP.componentAt_thinSplit hi (P.rep h) ∅ ∅ u B').trans (Finset.sum_congr rfl fun B _ => ?_))
  rw [hP.rep, map_smul, smul_smul]
  simp [genSign]

theorem rowLevel_sign (u : RowMonomial i v → M) (B' : RowMonomial i v) :
    (rowLevel hi hP hS hX).sign u B' = (-1 : ℂ) ^ (p₀ + (m + 1 + v)) • σ (u B') := by
  conv_lhs => rw [← componentAt_monomialAt_self (thinSplitLevel hi hP hS hX) ∅ u]
  refine (congrFun (rowQuotient_sign (thinGenEquiv (i := i)) one_ne_zero _ _ _ _ _) B').trans
    ((hP.componentAt_thinSplit hi P.sign ∅ ∅ u B').trans ?_)
  rw [Finset.sum_eq_single B' (fun B _ hB => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [hP.sign, if_pos rfl, map_smul, Finset.card_empty, zero_add, add_zero,
      ← Module.End.mul_apply (σ ^ _) σ, ← pow_succ, pow_succ', Module.End.mul_apply,
      pow_pow_self hP.sign_sign, smul_smul, card_fullJoin, Finset.card_empty, add_zero]
    simp [genSign]
  · rw [hP.sign, if_neg fun h => hB (fullJoin_inj hi h).2, map_zero, smul_zero]

theorem rowLevel_diff (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (y : (columnSection (m + 1)).Point) (hy : thinPoint y = rowThin z)
    (u : RowMonomial i v → M) (B' : RowMonomial i v) :
    (rowLevel hi hP hS hX).diff T z u B' =
      (σ ^ (m + 1)) (d T (rowThin z) ((σ ^ (m + 1)) (u B'))) + ∑ B,
        sliceEntry e T y (fullJoin hi ∅ B).1 (fullJoin hi ∅ B').1 •
          (σ ^ (1 + T.card)) (u B) := by
  conv_lhs => rw [← componentAt_monomialAt_self (thinSplitLevel hi hP hS hX) ∅ u]
  refine (congrFun (rowQuotient_diff (thinGenEquiv (i := i)) one_ne_zero _ _ _ _ T z _) B').trans ?_
  rw [← hy]
  erw [IsTopMonomial.thinObj_diff]
  refine (hP.componentAt_thinSplit hi (P.diff T y) ∅ ∅ u B').trans ?_
  have hterm : ∀ B, (genSign ∅ B * genSign ∅ B') •
      (σ ^ ((∅ : Finset (ThinGen i)).card + (m + 1))) (Ψ (P.diff T y (Ψ.symm
        (Pi.single (fullJoin hi ∅ B) ((σ ^ (m + 1 + (∅ : Finset (ThinGen i)).card)) (u B)))))
          (fullJoin hi ∅ B')) =
      (if B = B' then (σ ^ (m + 1)) (d T (thinPoint y) ((σ ^ (m + 1)) (u B))) else 0) +
        sliceEntry e T y (fullJoin hi ∅ B).1 (fullJoin hi ∅ B').1 •
          (σ ^ (1 + T.card)) (u B) := fun B => by
    rw [genSign_empty, genSign_empty, one_mul, one_smul, Finset.card_empty, zero_add, add_zero,
      hP.diff, map_add, map_smul]
    congr 1
    · by_cases hB : B = B'
      · rw [if_pos hB, if_pos (by rw [hB])]
      · rw [if_neg hB, if_neg fun h => hB (fullJoin_inj hi h).2, map_zero]
    · congr 1
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add,
        show m + 1 + (1 + T.card) + (m + 1) = m + 1 + (m + 1) + (1 + T.card) by omega, pow_add,
        Module.End.mul_apply, pow_add, Module.End.mul_apply, pow_pow_self hP.sign_sign]
  refine (Finset.sum_congr rfl fun B _ => hterm B).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- **The level has the homology of its bottom on the row space.** -/
theorem nonempty_homology_rowLevel (c : ScaledTorus (m + 2) 1 × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule (gaugeCover (frameCover 1) ∅ (firstRowRoots (m + 1))
        (fun _ ha => absurd ha (Finset.notMem_empty _))
        isWideClosed_firstRowRoots)).Homology Finset.univ c ≃ₗ[ℂ]
      ((rowLevel hi hP hS hX).cechModule (rowCover m)).Homology Finset.univ c) := by
  obtain ⟨a⟩ := (hP.isTopMonomial hi hS hX).nonempty_homology (thinCover (m + 1)) c
  obtain ⟨b⟩ := nonempty_homology_rowQuotient (thinGenEquiv (i := i)) one_ne_zero
    (Φ := thinSplitLevel hi hP hS hX)
    (thinLevel_graded hi hP hS hX) (thinLevel_graded_sign hi hP hS hX)
    (thinLevel_low hi hP hS hX) (thinLevel_lead hi hP hS hX) (thinCover (m + 1)) c
  rw [along_thinCover] at b
  rw [← along_thinPoint_thinCover]
  exact ⟨a.trans b⟩

end IsCrossingSlice

end Rows

end OblomkovRozansky.Markov
