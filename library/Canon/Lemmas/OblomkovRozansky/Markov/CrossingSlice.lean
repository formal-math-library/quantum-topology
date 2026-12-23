/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ReindexForms
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingEntries
import Canon.Lemmas.OblomkovRozansky.Markov.TopMonomial

/-!
# A level of a first crossing on the column section

A level of the trace against a first crossing, restricted to the column section, is the space of
the monomials of the crossing without generators of the block of `u` and with a given number
outside the equations involving `X`, times a factor on the thin space.  Along the generators of
the first column of `X̃` it satisfies the hypotheses of the top monomial.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.IsCrossingSlice`: the formulas.
* `OblomkovRozansky.Markov.sliceSplit`: the monomials along the first column of `X̃`.

## Main results

* `OblomkovRozansky.Markov.IsCrossingSlice.isTopMonomial`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart)

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

/-! ### The point and the group in the coordinates of the crossing -/

/-- A point of the column section in the coordinates of the crossing: the copies exchanged. -/
def swapPoint (y : (columnSection n).Point) : (configurationSpace (n + 1) 2).Point :=
  ((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).toFun y.1

theorem swapPoint_g (y : (columnSection n).Point) : (swapPoint y).g = 1 :=
  funext fun k => by
    fin_cases k
    exacts [y.2.2.1, y.2.1]

theorem transition_swapPoint (y : (columnSection n).Point) : transition (swapPoint y) = 1 := by
  simp [transition, swapPoint_g]

theorem framedX_swapPoint (y : (columnSection n).Point) :
    framedX (swapPoint y) = (thinPoint y).X := by
  simp [framedX, swapPoint_g]
  rfl

theorem framedDifference_swapPoint (y : (columnSection n).Point) :
    framedDifference (swapPoint y) = y.1.config.Y 1 - y.1.config.Y 0 := by
  have h : transitionInv (swapPoint y) = 1 := by simp [transitionInv, swapPoint_g]
  rw [framedDifference, transition_swapPoint, h, one_mul, mul_one]
  rfl

theorem swapPoint_mem_parabolicLocus (i : Fin (n + 1 - 1)) (y : (columnSection n).Point) :
    swapPoint y ∈ parabolicLocus i := fun k l h _ => by
  rw [transition_swapPoint, one_apply_ne h.ne']

/-! ### The monomials of a level -/

/-- The monomials of the level `v`. -/
abbrev LevelMonomial (i : Fin (n + 1 - 1)) (v : ℕ) : Type :=
  {A : Finset (Root (n + 1) 2) // Disjoint A (blockU n) ∧ (A \ crossingRoots i).card = v}

/-- Those of the level `v` without the generators of the first column of `X̃`. -/
abbrev RestMonomial (i : Fin (n + 1 - 1)) (v : ℕ) : Type :=
  {A : LevelMonomial i v // Disjoint A.1 (vanX n)}

variable (n) in
/-- The generators of the first column of `X̃`, in order. -/
def vanXRoot : Fin n ↪o Root (n + 1) 2 :=
  OrderEmbedding.ofStrictMono (fun c => ⟨0, 0, c.succ, Fin.succ_pos c⟩) fun _ _ h => by
    refine lt_iff_le_and_ne.2 ⟨?_, fun e => h.ne (Fin.succ_injective _ (congrArg Root.col e))⟩
    show Root.toLexTriple _ ≤ Root.toLexTriple _
    exact Prod.Lex.le_iff.2 (Or.inr ⟨rfl, Prod.Lex.le_iff.2
      (Or.inr ⟨rfl, (Fin.succ_lt_succ_iff.2 h).le⟩)⟩)

theorem map_vanXRoot_univ : Finset.univ.map (vanXRoot n).toEmbedding = vanX n := by
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_vanX]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨rfl, rfl⟩
  · obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a.row_lt_col)
    exact ⟨c, Root.ext' h.1.symm h.2.symm hc⟩

theorem map_vanXRoot_subset (C : Finset (Fin n)) :
    C.map (vanXRoot n).toEmbedding ⊆ vanX n :=
  map_vanXRoot_univ ▸ Finset.map_subset_map.2 (Finset.subset_univ C)

variable {i : Fin (n + 1 - 1)} {v : ℕ}

theorem vanX_subset_crossingRoots : vanX n ⊆ crossingRoots i := fun _ h =>
  mem_crossingRoots.2 (Or.inl (mem_vanX.1 h).1)

theorem disjoint_vanX_blockU : Disjoint (vanX n) (blockU n) :=
  Finset.disjoint_left.2 fun _ h h' =>
    absurd ((mem_vanX.1 h).1.symm.trans (mem_blockU.1 h').1) (by decide)

/-- The monomial with generators `C` of the first column of `X̃` and the others `R`. -/
def levelJoin (C : Finset (Fin n)) (R : RestMonomial i v) : LevelMonomial i v :=
  ⟨C.map (vanXRoot n).toEmbedding ∪ R.1.1,
    Finset.disjoint_union_left.2
      ⟨disjoint_vanX_blockU.mono_left (map_vanXRoot_subset C), R.1.2.1⟩, by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2
      ((map_vanXRoot_subset C).trans vanX_subset_crossingRoots), Finset.empty_union]
    exact R.1.2.2⟩

theorem levelJoin_inter (C : Finset (Fin n)) (R : RestMonomial i v) :
    (levelJoin C R).1 ∩ vanX n = C.map (vanXRoot n).toEmbedding := by
  rw [levelJoin, Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.1 R.2, Finset.union_empty,
    Finset.inter_eq_left.2 (map_vanXRoot_subset C)]

theorem levelJoin_sdiff (C : Finset (Fin n)) (R : RestMonomial i v) :
    (levelJoin C R).1 \ vanX n = R.1.1 := by
  rw [levelJoin, Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2
    (map_vanXRoot_subset C), Finset.empty_union, Finset.sdiff_eq_self_iff_disjoint.2 R.2]

theorem card_levelJoin_inter (C : Finset (Fin n)) (R : RestMonomial i v) :
    ((levelJoin C R).1 ∩ vanX n).card = C.card := by
  rw [levelJoin_inter, Finset.card_map]

/-- The generators of the first column of `X̃` of a monomial. -/
def levelColumn (A : LevelMonomial i v) : Finset (Fin n) :=
  Finset.univ.filter fun c => vanXRoot n c ∈ A.1

/-- The others. -/
def levelRest (A : LevelMonomial i v) : RestMonomial i v :=
  ⟨⟨A.1 \ vanX n, A.2.1.mono_left Finset.sdiff_subset, by
      rw [sdiff_sdiff_left, Finset.sup_eq_union,
        Finset.union_eq_right.2 vanX_subset_crossingRoots]
      exact A.2.2⟩, Finset.sdiff_disjoint⟩

theorem levelJoin_column_rest (A : LevelMonomial i v) :
    levelJoin (levelColumn A) (levelRest A) = A := by
  refine Subtype.ext ?_
  have h : (levelColumn A).map (vanXRoot n).toEmbedding = A.1 ∩ vanX n := by
    ext a
    simp only [levelColumn, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, ← map_vanXRoot_univ]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc, c, rfl⟩
    · rintro ⟨ha, c, rfl⟩
      exact ⟨c, ha, rfl⟩
  show _ ∪ A.1 \ vanX n = A.1
  rw [h, Finset.union_comm, Finset.sdiff_union_inter]

theorem levelColumn_join (C : Finset (Fin n)) (R : RestMonomial i v) :
    levelColumn (levelJoin C R) = C := by
  refine Finset.map_injective (vanXRoot n).toEmbedding ?_
  have h := levelJoin_inter (levelColumn (levelJoin C R)) (levelRest (levelJoin C R))
  rw [levelJoin_column_rest, levelJoin_inter] at h
  exact h.symm

theorem levelRest_join (C : Finset (Fin n)) (R : RestMonomial i v) :
    levelRest (levelJoin C R) = R :=
  Subtype.ext (Subtype.ext (levelJoin_sdiff C R))

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The sign of moving the generators of the first column of `X̃` to the front. -/
abbrev columnSign (C : Finset (Fin n)) (R : RestMonomial i v) : ℂ :=
  Forms.shuffle (C.map (vanXRoot n).toEmbedding) R.1.1

theorem pow_pow_self {σ : Module.End ℂ M} (hσ : ∀ m, σ (σ m) = m) (k : ℕ) (m : M) :
    (σ ^ k) ((σ ^ k) m) = m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply σ (σ ^ k),
      ← pow_succ', pow_succ, Module.End.mul_apply, hσ, ih]

/-- The coefficients along the generators of the first column of `X̃`, twisted by the parity. -/
def sliceSplit (σ : Module.End ℂ M) (hσ : ∀ m, σ (σ m) = m) :
    (LevelMonomial i v → M) ≃ₗ[ℂ] (Finset (Fin n) → RestMonomial i v → M) where
  toFun f C R := columnSign C R • (σ ^ C.card) (f (levelJoin C R))
  invFun g A := columnSign (levelColumn A) (levelRest A) •
    (σ ^ (levelColumn A).card) (g (levelColumn A) (levelRest A))
  map_add' f g := funext fun C => funext fun R => by simp [smul_add]
  map_smul' c f := funext fun C => funext fun R => by simp [smul_comm c]
  left_inv f := funext fun A => by
    dsimp only
    rw [map_smul, pow_pow_self hσ, smul_smul, Forms.shuffle_mul_self, one_smul,
      levelJoin_column_rest]
  right_inv g := funext fun C => funext fun R => by
    simp only [levelColumn_join, levelRest_join]
    rw [map_smul, pow_pow_self hσ, smul_smul, Forms.shuffle_mul_self, one_smul]

variable {X : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
  (e : Module.Basis (Finset (Root (n + 1) 2)) ℂ X.carrier)

/-- A component of the crossing under forms of one copy. -/
def sliceEntry (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point)
    (A A' : Finset (Root (n + 1) 2)) : ℂ :=
  ∑ U, Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) U T *
    e.repr (X.diff U (swapPoint y) (e A)) A'

/-- A level of the trace against the crossing with basis `e` on the column section, with the
factor `M`. -/
structure IsCrossingSlice
    (P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ))
    (Ψ : P.carrier ≃ₗ[ℂ] (LevelMonomial i v → M))
    (ρ : Representation ℂ (EquivGroup Unit (n + 1) 1) M) (σ : Module.End ℂ M)
    (d : (thinSpace n).Field M M) (p₀ : ℕ) : Prop where
  sign_sign : ∀ m, σ (σ m) = m
  rep : ∀ h A A' m, Ψ (P.rep h (Ψ.symm (Pi.single A m))) A' =
    e.coord A'.1 (X.rep (closureHom (n + 1) h) (e A.1)) • ρ h m
  sign : ∀ A A' m, Ψ (P.sign (Ψ.symm (Pi.single A m))) A' =
    if A = A' then (-1 : ℂ) ^ (p₀ + A.1.card) • σ m else 0
  rational : IsRationalRep unitFunctions ρ
  diff : ∀ T y A A' m, Ψ (P.diff T y (Ψ.symm (Pi.single A m))) A' =
    (if A = A' then d T (thinPoint y) m else 0) +
      sliceEntry e T y A.1 A'.1 • (σ ^ (1 + T.card)) m

variable {e} {P : MixedFactorization (columnSection n) (0 : (columnSection n).Point → ℂ)}
  {Ψ : P.carrier ≃ₗ[ℂ] (LevelMonomial i v → M)} {σ : Module.End ℂ M} (hσ : ∀ m, σ (σ m) = m)

/-- A coefficient of an operator along the generators of the first column of `X̃`. -/
theorem componentAt_sliceSplit (L : P.carrier →ₗ[ℂ] P.carrier) (C C' : Finset (Fin n))
    (w : RestMonomial i v → M) (R' : RestMonomial i v) :
    componentAt (Ψ ≪≫ₗ sliceSplit σ hσ) C' (L (monomialAt (Ψ ≪≫ₗ sliceSplit σ hσ) C w)) R' =
      ∑ R, (columnSign C' R' * columnSign C R) • (σ ^ C'.card)
        (Ψ (L (Ψ.symm (Pi.single (levelJoin C R) ((σ ^ C.card) (w R))))) (levelJoin C' R')) := by
  have hm : monomialAt (Ψ ≪≫ₗ sliceSplit σ hσ) C w = ∑ R, columnSign C R •
      Ψ.symm (Pi.single (levelJoin C R) ((σ ^ C.card) (w R))) := by
    refine Ψ.injective ?_
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    refine funext fun A => ?_
    show Ψ (Ψ.symm ((sliceSplit σ hσ).symm (Pi.single C w))) A = _
    rw [LinearEquiv.apply_symm_apply, Finset.sum_apply]
    show columnSign (levelColumn A) (levelRest A) • (σ ^ (levelColumn A).card)
      ((Pi.single C w : Finset (Fin n) → RestMonomial i v → M) (levelColumn A) (levelRest A)) = _
    by_cases hC : levelColumn A = C
    · subst hC
      rw [Pi.single_eq_same, Finset.sum_eq_single (levelRest A) (fun R _ hR => ?_)
        fun h => absurd (Finset.mem_univ _) h, Pi.smul_apply, levelJoin_column_rest,
        Pi.single_eq_same]
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro hA
      exact hR (by rw [hA, levelRest_join])
    · rw [Pi.single_eq_of_ne hC, Pi.zero_apply, map_zero, smul_zero, Finset.sum_eq_zero]
      intro R _
      rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
      intro hA
      exact hC (by rw [hA, levelColumn_join])
  show sliceSplit σ hσ (Ψ _) C' R' = _
  rw [hm]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun R _ => (smul_smul _ _ _).trans (by rw [mul_comm])

section Entries

variable (hi : i.val = 0) {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)
include hi hS hX

/-- A component at equal numbers lowers the first column of `X̃` by none and raises it by at most
one. -/
theorem vanX_bound_of_diff_ne_zero {U : Finset (Root (n + 1) 2)} {y : (columnSection n).Point}
    {A A' : LevelMonomial i v} (h : e.repr (X.diff U (swapPoint y) (e A.1)) A'.1 ≠ 0) :
    (A.1 ∩ vanX n).card ≤ (A'.1 ∩ vanX n).card ∧
      (A'.1 ∩ vanX n).card ≤ (A.1 ∩ vanX n).card + 1 := by
  have hout : (A'.1 \ crossingRoots i).card = (A.1 \ crossingRoots i).card :=
    A'.2.2.trans A.2.2.symm
  have hle := sdiff_add_card_le_of_diff_ne_zero hS h
  obtain hU | hU : U.card = 0 ∨ U.card = 1 := by omega
  · rw [Finset.card_eq_zero] at hU
    subst hU
    rcases lt_trichotomy A'.1.card A.1.card with hc | hc | hc
    · rw [inter_vanX_eq_of_diff_empty_ne_zero hS
        (by rw [framedX_swapPoint]; exact (thinPoint y).firstColumn) hc h]
      omega
    · exact absurd (by rw [← entry_empty hX, hS.entry_empty_eq_zero hX _ hc]) h
    · rw [diff_empty_eq hS hX (swapPoint_mem_parabolicLocus i y) hout hc] at h
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at ha with he
      · rw [he.2]
        refine ⟨Finset.card_le_card (Finset.inter_subset_inter (Finset.subset_insert _ _)
          subset_rfl), ?_⟩
        calc (insert a A.1 ∩ vanX n).card ≤ (insert a (A.1 ∩ vanX n)).card :=
              Finset.card_le_card fun b hb => by
                simp only [Finset.mem_inter, Finset.mem_insert] at hb ⊢
                tauto
          _ ≤ _ := Finset.card_insert_le _ _
      · exact absurd rfl ha
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hU
    by_cases hr : rootPart e r A.1 A'.1 = 0
    · have hne : columnEntry hX e {r} (swapPoint y) A.1 A'.1 ≠ 0 := by
        rw [entry_eq hX, Finset.sum_eq_zero fun b _ => ?_, add_zero]
        · exact h
        · split_ifs with hb
          · rw [← Finset.singleton_injective hb, hr]
          · rfl
      rw [card_vanX_of_entry_single_ne_zero hi hS hX (swapPoint_g y) A.2.1 A'.2.1 hout hne]
      constructor <;> split_ifs <;> omega
    · exact ⟨(rootPart_raise hi hS hr).1.vanX_le, (rootPart_raise hi hS hr).2⟩

theorem vanX_bound_of_sliceEntry_ne_zero {T : Finset (Root (n + 1) 1)}
    {y : (columnSection n).Point} {A A' : LevelMonomial i v}
    (h : sliceEntry e T y A.1 A'.1 ≠ 0) :
    (A.1 ∩ vanX n).card ≤ (A'.1 ∩ vanX n).card ∧
      (A'.1 ∩ vanX n).card ≤ (A.1 ∩ vanX n).card + 1 := by
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact vanX_bound_of_diff_ne_zero hi hS hX (mul_ne_zero_iff.1 hU).2

omit hi in
/-- Between monomials with all generators of the first column of `X̃` a component depends only on
the point below. -/
theorem diff_congr_of_thinPoint {U : Finset (Root (n + 1) 2)} {y y' : (columnSection n).Point}
    (hy : thinPoint y = thinPoint y') {A A' : LevelMonomial i v} (hA : vanX n ⊆ A.1) :
    e.repr (X.diff U (swapPoint y) (e A.1)) A'.1 =
      e.repr (X.diff U (swapPoint y') (e A.1)) A'.1 := by
  have hout : (A'.1 \ crossingRoots i).card = (A.1 \ crossingRoots i).card :=
    A'.2.2.trans A.2.2.symm
  have h₁ := Finset.card_sdiff_add_card_inter A.1 (crossingRoots i)
  have h₂ := Finset.card_sdiff_add_card_inter A'.1 (crossingRoots i)
  have hg : (swapPoint y).g = (swapPoint y').g := by rw [swapPoint_g, swapPoint_g]
  by_cases h2 : 2 ≤ U.card
  · rw [hS.diff_eq_zero U _ (by omega), hS.diff_eq_zero U _ (by omega)]
  obtain hU | hU : U.card = 0 ∨ U.card = 1 := by omega
  · rw [Finset.card_eq_zero] at hU
    subst hU
    rcases lt_trichotomy A'.1.card A.1.card with hc | hc | hc
    · rw [hS.contraction _ _ _ hc, hS.contraction _ _ _ hc, koszulCoeff, koszulCoeff]
      have ht : transition (swapPoint y) = transition (swapPoint y') := by
        rw [transition_swapPoint, transition_swapPoint]
      have hx : framedX (swapPoint y) = framedX (swapPoint y') := by
        rw [framedX_swapPoint, framedX_swapPoint, hy]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [crossingRow, unitRow, ht, hx]
    · rw [← entry_empty hX, ← entry_empty hX, hS.entry_empty_eq_zero hX _ hc,
        hS.entry_empty_eq_zero hX _ hc]
    · rw [diff_empty_eq hS hX (swapPoint_mem_parabolicLocus i y) hout hc,
        diff_empty_eq hS hX (swapPoint_mem_parabolicLocus i y') hout hc]
      refine Finset.sum_congr rfl fun a haP => if_ctx_congr Iff.rfl (fun ha => ?_) fun _ => rfl
      congr 1
      by_cases hf : a = crossingRoot i
      · subst hf
        rw [stageDual_crossingRoot, crossingDual_eq_zero_of_triangular fun k l h => by
            rw [transition_swapPoint, one_apply_ne h.ne'],
          crossingDual_eq_zero_of_triangular fun k l h => by
            rw [transition_swapPoint, one_apply_ne h.ne']]
      · have hc0 : a.copy = 0 := (mem_crossingRoots.1 haP).resolve_right hf
        have hr : a.row ≠ 0 := fun h0 => ha.1 (hA (mem_vanX.2 ⟨hc0, h0⟩))
        obtain ⟨r, hr'⟩ := Fin.exists_succ_eq.2 hr
        obtain ⟨c, hc'⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a.row_lt_col)
        rw [stageDual_of_ne hf, unitDual, unitDual, framedDifference_swapPoint,
          framedDifference_swapPoint, Matrix.sub_apply, Matrix.sub_apply, ← hr', ← hc']
        exact congrArg₂ (· - ·) (congrFun (congrFun (congrArg ThinPoint.Y hy) r.succ) c.succ)
          (congrFun (congrFun (congrArg ThinPoint.Y' hy) r) c)
  · by_cases hδ : A'.1.card = A.1.card
    · exact hS.diff_congr (by omega) (by omega) hg
    · rw [hS.diff_eq_zero U _ (by omega), hS.diff_eq_zero U _ (by omega)]

omit hi in
/-- Without forms the part raising the first column of `X̃` is the wedge with the negated
coordinates of the fibres. -/
theorem sliceEntry_lead (y : (columnSection n).Point) {C C' : Finset (Fin n)}
    (hC : C'.card = C.card + 1) (R R' : RestMonomial i v) :
    sliceEntry e ∅ y (levelJoin C R).1 (levelJoin C' R').1 =
      ∑ c ∈ Cᶜ, if C' = insert c C ∧ R = R' then
        -(Forms.shuffle {vanXRoot n c} (levelJoin C R).1 * rowDifference y c) else 0 := by
  rw [sliceEntry, Finset.sum_eq_single ∅ (fun U _ hU => ?_) fun h => absurd (Finset.mem_univ _) h]
  swap
  · rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h => hU (Finset.card_eq_zero.1 h.symm)),
      zero_mul]
  rw [show Forms.reindexCoeff (fun a : Root (n + 1) 2 => a.moveTo (0 : Fin 1)) ∅ ∅ = 1 by
    simp [Forms.reindexCoeff, Forms.single_apply_self], one_mul]
  set A := levelJoin C R
  set A' := levelJoin C' R'
  have hout : (A'.1 \ crossingRoots i).card = (A.1 \ crossingRoots i).card :=
    A'.2.2.trans A.2.2.symm
  have hinter : (A'.1 ∩ vanX n).card = (A.1 ∩ vanX n).card + 1 := by
    rw [card_levelJoin_inter, card_levelJoin_inter, hC]
  have heq : ∀ c, c ∉ C → (A'.1 = insert (vanXRoot n c) A.1 ↔ C' = insert c C ∧ R = R') :=
      fun c _ => by
    have hj : insert (vanXRoot n c) A.1 = (levelJoin (insert c C) R).1 := by
      simp [A, levelJoin, Finset.map_insert, Finset.insert_union]
    rw [hj]
    refine ⟨fun h => ?_, fun h => by simp only [A', h.1, h.2]⟩
    have h' : A' = levelJoin (insert c C) R := Subtype.ext h
    exact ⟨by rw [← levelColumn_join C' R', show levelJoin C' R' = _ from h', levelColumn_join],
      by rw [← levelRest_join C' R', show levelJoin C' R' = _ from h', levelRest_join]⟩
  rcases Nat.lt_or_ge A.1.card A'.1.card with hlt | hge
  · rw [diff_empty_eq hS hX (swapPoint_mem_parabolicLocus i y) hout hlt]
    have hsub : Cᶜ.map (vanXRoot n).toEmbedding ⊆ crossingRoots i :=
      (map_vanXRoot_subset _).trans vanX_subset_crossingRoots
    rw [← Finset.sum_subset hsub fun a _ ha => if_neg fun he => ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hc' : c ∉ C := Finset.mem_compl.1 hc
      have hA : (vanXRoot n c) ∉ A.1 := fun h => hc' (by
        rw [← levelColumn_join C R]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      show (if vanXRoot n c ∉ A.1 ∧ A'.1 = insert (vanXRoot n c) A.1 then _ else _) = _
      refine if_ctx_congr ⟨fun h => (heq c hc').1 h.2, fun h => ⟨hA, (heq c hc').2 h⟩⟩
        (fun _ => ?_) fun _ => rfl
      have hne : vanXRoot n c ≠ crossingRoot i := fun h => by
        exact absurd (show (0 : Fin 2) = 1 from congrArg Root.copy h) (by decide)
      show Forms.shuffle {vanXRoot n c} A.1 * stageDual i (vanXRoot n c) _ = _
      rw [stageDual_of_ne hne, unitDual, framedDifference_swapPoint, Matrix.sub_apply]
      show _ * (y.1.config.Y 1 0 c.succ - y.1.config.Y 0 0 c.succ) =
        -(_ * (y.1.config.Y 0 - y.1.config.Y 1) 0 c.succ)
      rw [Matrix.sub_apply]
      ring
    · refine (show ¬(a ∈ vanX n) from fun hv => ha ?_) (by
        by_contra hv
        rw [he.2, Finset.insert_inter_of_notMem hv] at hinter
        omega)
      rw [← map_vanXRoot_univ] at hv
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hv
      refine Finset.mem_map_of_mem _ (Finset.mem_compl.2 fun hc => he.1 ?_)
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ hc)
  · rw [Finset.sum_eq_zero fun c hc => if_neg fun he => ?_]
    · by_contra h
      rcases hge.lt_or_eq with hlt | heq'
      · rw [inter_vanX_eq_of_diff_empty_ne_zero hS
          (by rw [framedX_swapPoint]; exact (thinPoint y).firstColumn) hlt h] at hinter
        omega
      · exact h (by rw [← entry_empty hX, hS.entry_empty_eq_zero hX _ heq'])
    · have hc' : c ∉ C := Finset.mem_compl.1 hc
      have hA : (vanXRoot n c) ∉ A.1 := fun h => hc' (by
        rw [← levelColumn_join C R]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [(heq c hc').2 he, Finset.card_insert_of_notMem hA] at hge
      omega

omit hX in
/-- The curve of the diagonal of a root between monomials with two steps of the first column of
`X̃` has no value and no derivative at zero. -/
theorem hasDerivAt_coord_slice (r : Root (n + 1) 1) {A A' : LevelMonomial i v}
    (h : (A.1 ∩ vanX n).card + 1 < (A'.1 ∩ vanX n).card) :
    e.coord A'.1 (X.rep (closureHom (n + 1) (rootSubgroup r 0)) (e A.1)) = 0 ∧
      HasDerivAt (fun t => e.coord A'.1 (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e A.1)))
        0 0 := by
  have hreg : (fun t => e.coord A'.1 (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e A.1))) ∈
      polyRing := by
    refine regularMaps_complex.1 (linearMap_comp_mem_regularMaps (e.coord A'.1)
      (comp_mem_regularMaps (R' := polyRing)
        (fun t : ℂ => closureHom (n + 1) (rootSubgroup r t)) (fun f hf => ?_) (X.rational (e A.1))))
    have h1 := comp_rootSubgroup_mem_polyRing r 1 (f := fun g => f (closureHom (n + 1) g))
      (comp_closureHom_mem hf)
    simpa using h1
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_polyRing hreg
  have hpoly : ∀ (c : Fin (n + 1) → ℂˣ) k, p.coeff k ≠ 0 →
      ∏ a ∈ A'.1, crossingRowWeight i a (diagTorus c) =
        (c r.row * (c r.col)⁻¹) ^ k * ∏ a ∈ A.1, crossingRowWeight i a (diagTorus c) := by
    intro c k hk
    have hP : Polynomial.C ((∏ a ∈ A.1, crossingRowWeight i a (diagTorus c) : ℂˣ) : ℂ) *
          p.comp (Polynomial.C ((c r.row * (c r.col)⁻¹ : ℂˣ) : ℂ) * Polynomial.X) =
        Polynomial.C ((∏ a ∈ A'.1, crossingRowWeight i a (diagTorus c) : ℂˣ) : ℂ) * p :=
      Polynomial.funext fun t => by
        rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ← hp, ← hp]
        let s : StrongGroup Unit (n + 1) 1 := ((), fun _ => c, 1)
        have hcomm := congrArg (closureHom (n + 1)) (strongIncl_mul_rootSubgroup s r t)
        rw [map_mul, map_mul, show closureHom (n + 1) (strongIncl Unit (n + 1) 1 s) =
          strongIncl (GL (Fin (n + 1)) ℂ) (n + 1) 2 (diagTorus c) from rfl] at hcomm
        have h := hS.coord_rep (diagTorus c) A'.1
          (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e A.1))
        rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hS.rep,
          map_smul, map_smul, smul_eq_mul] at h
        simp only [Units.val_mul, mul_assoc] at h
        have h' := mul_left_cancel₀ (χ₀ (diagTorus c)).ne_zero h
        simpa [Units.val_mul, mul_assoc, s] using h'
    have hc := congrArg (Polynomial.coeff · k) hP
    simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at hc
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact mul_right_cancel₀ hk (by linear_combination -hc)
  have hlow : ∀ k ≤ 1, p.coeff k = 0 := fun k hk => by
    by_contra hne
    have hw := hpoly (Pi.mulSingle 0 twoUnit) k hne
    have hr : (Pi.mulSingle 0 twoUnit : Fin (n + 1) → ℂˣ) r.row *
        ((Pi.mulSingle 0 twoUnit : Fin (n + 1) → ℂˣ) r.col)⁻¹ =
          twoUnit ^ (if r.row = 0 then 1 else 0 : ℕ) := by
      have hc : (0 : Fin (n + 1)) ≠ r.col :=
        (lt_of_le_of_lt (Fin.zero_le r.row) r.row_lt_col).ne
      by_cases h0 : r.row = 0 <;> simp [h0, hc.symm]
    simp only [crossingRowWeight_diagTorus_single, Finset.prod_mul_distrib, prod_ite_mem_pow,
      hr, ← pow_mul, ← pow_add, twoUnit_pow_inj] at hw
    have hU : ∀ B : LevelMonomial i v, (B.1 ∩ vanU i).card = v := fun B => by
      have := card_vanU_add_card_blockU hi B.1
      rw [Finset.disjoint_iff_inter_eq_empty.1 B.2.1, Finset.card_empty, B.2.2] at this
      omega
    rw [hU, hU] at hw
    split_ifs at hw <;> omega
  refine ⟨?_, ?_⟩
  · rw [hp, ← Polynomial.coeff_zero_eq_eval_zero, hlow 0 (by omega)]
  · refine (p.hasDerivAt 0).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hp)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hlow 1 le_rfl, zero_mul]

end Entries

/-! ### The hypotheses of the top monomial -/

/-- The sign of a generator put in front of a monomial. -/
theorem columnSign_mul_insert {C : Finset (Fin n)} {c : Fin n} (hc : c ∉ C)
    (R : RestMonomial i v) :
    columnSign (insert c C) R * columnSign C R *
      Forms.shuffle {vanXRoot n c} (levelJoin C R).1 = Forms.shuffle {c} C := by
  have hd : Disjoint (C.map (vanXRoot n).toEmbedding) R.1.1 :=
    R.2.symm.mono_left (map_vanXRoot_subset C)
  have h₁ : Forms.shuffle {vanXRoot n c} (levelJoin C R).1 =
      Forms.shuffle {c} C * Forms.shuffle {vanXRoot n c} R.1.1 := by
    rw [levelJoin, Forms.shuffle_union_right _ hd,
      ← Forms.shuffle_map (e := (vanXRoot n).toEmbedding) (vanXRoot n).strictMono {c} C,
      Finset.map_singleton]
    rfl
  have h₂ : columnSign (insert c C) R =
      Forms.shuffle {vanXRoot n c} R.1.1 * columnSign C R := by
    rw [columnSign, Finset.map_insert, Finset.insert_eq,
      Forms.shuffle_union_left (by simpa using hc)]
    rfl
  rw [h₁, h₂]
  linear_combination Forms.shuffle {c} C *
    (Forms.shuffle_mul_self {vanXRoot n c} R.1.1 *
      (columnSign C R * columnSign C R) +
    Forms.shuffle_mul_self (C.map (vanXRoot n).toEmbedding) R.1.1)

namespace IsCrossingSlice

variable {ρ : Representation ℂ (EquivGroup Unit (n + 1) 1) M} {d : (thinSpace n).Field M M}
  {p₀ q₀ : ℕ} (hP : IsCrossingSlice e P Ψ ρ σ d p₀) (hi : i.val = 0)
  {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ q₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)
include hP

/-- The monomials along the first column of `X̃`. -/
def split : P.carrier ≃ₗ[ℂ] (Finset (Fin n) → RestMonomial i v → M) :=
  Ψ ≪≫ₗ sliceSplit σ hP.sign_sign

omit hP in
theorem levelColumn_eq_of_join_eq {C C' : Finset (Fin n)} {R R' : RestMonomial i v}
    (h : levelJoin C R = levelJoin C' R') : C = C' := by
  rw [← levelColumn_join C R, h, levelColumn_join]

section Group

include hi hS

theorem componentAt_rep_univ (h : EquivGroup Unit (n + 1) 1) {C : Finset (Fin n)}
    (hC : C ≠ Finset.univ) (w : RestMonomial i v → M) :
    componentAt hP.split C (P.rep h (monomialAt hP.split Finset.univ w)) = 0 := funext fun R' => by
  rw [split, componentAt_sliceSplit]
  refine Finset.sum_eq_zero fun R _ => ?_
  rw [hP.rep]
  by_cases hc : e.coord (levelJoin C R').1
      (X.rep (closureHom (n + 1) h) (e (levelJoin Finset.univ R).1)) = 0
  · rw [hc, zero_smul, map_zero, smul_zero]
  · have := (isRaise_of_coord_rep_ne_zero hi hS hc).vanX_le
    rw [card_levelJoin_inter, card_levelJoin_inter, Finset.card_univ] at this
    exact absurd (Finset.eq_univ_of_card C (le_antisymm (Finset.card_le_univ C) this)) hC

theorem curveDeriv_componentAt_rep (r : Root (n + 1) 1) {C C' : Finset (Fin n)}
    (h : C.card + 1 < C'.card) (w : RestMonomial i v → M) :
    curveDeriv (fun t => componentAt hP.split C'
      (P.rep (rootSubgroup r t) (monomialAt hP.split C w))) = 0 := by
  refine curveDeriv_eq fun φ => ?_
  let K : RestMonomial i v → RestMonomial i v → M →ₗ[ℂ] ℂ := fun R' R =>
    (φ ∘ₗ LinearMap.single ℂ (fun _ : RestMonomial i v => M) R') ∘ₗ
      ((columnSign C' R' * columnSign C R) • (σ ^ C'.card : M →ₗ[ℂ] M))
  have hsum : ∀ t, φ (componentAt hP.split C'
      (P.rep (rootSubgroup r t) (monomialAt hP.split C w))) =
      ∑ R', ∑ R, e.coord (levelJoin C' R').1
          (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e (levelJoin C R).1)) *
        K R' R (ρ (rootSubgroup r t) ((σ ^ C.card) (w R))) := fun t => by
    conv_lhs => rw [← Finset.univ_sum_single (componentAt hP.split C'
      (P.rep (rootSubgroup r t) (monomialAt hP.split C w)))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun R' _ => ?_
    show (φ ∘ₗ LinearMap.single ℂ (fun _ : RestMonomial i v => M) R') _ = _
    rw [split, componentAt_sliceSplit, map_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [hP.rep]
    simp only [K, map_smul, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [map_zero]
  simp only [hsum]
  clear_value K
  have hterm : ∀ R' R, HasDerivAt (fun t => e.coord (levelJoin C' R').1
      (X.rep (closureHom (n + 1) (rootSubgroup r t)) (e (levelJoin C R).1)) *
        K R' R (ρ (rootSubgroup r t) ((σ ^ C.card) (w R)))) 0 0 := fun R' R => by
    obtain ⟨h0, hd⟩ := hasDerivAt_coord_slice hi hS r (A := levelJoin C R)
      (A' := levelJoin C' R') (by rw [card_levelJoin_inter, card_levelJoin_inter]; exact h)
    have hm : (fun t => ρ (rootSubgroup r t) ((σ ^ C.card) (w R))) ∈ regularMaps polyRing M := by
      refine comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup r t)
        (fun f hf => ?_) (hP.rational _)
      simpa using comp_rootSubgroup_mem_polyRing r 1 hf
    exact (hd.mul (hasDerivAt_curveDeriv hm (K R' R))).congr_deriv (by rw [h0]; ring)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun R' _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun R _ => hterm R' R
  simpa only [Finset.sum_const_zero] using hs

include hX

theorem componentAt_diff_univ (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point)
    {C : Finset (Fin n)} (hC : C ≠ Finset.univ) (w : RestMonomial i v → M) :
    componentAt hP.split C (P.diff T y (monomialAt hP.split Finset.univ w)) = 0 :=
  funext fun R' => by
    rw [split, componentAt_sliceSplit]
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [hP.diff, if_neg fun h => hC (levelColumn_eq_of_join_eq h).symm, zero_add]
    by_cases hc : sliceEntry e T y (levelJoin Finset.univ R).1 (levelJoin C R').1 = 0
    · rw [hc, zero_smul, map_zero, smul_zero]
    · have := (vanX_bound_of_sliceEntry_ne_zero hi hS hX hc).1
      rw [card_levelJoin_inter, card_levelJoin_inter, Finset.card_univ] at this
      exact absurd (Finset.eq_univ_of_card C (le_antisymm (Finset.card_le_univ C) this)) hC

theorem componentAt_diff_raise (T : Finset (Root (n + 1) 1)) (y : (columnSection n).Point)
    {C C' : Finset (Fin n)} (h : C.card + 1 < C'.card) (w : RestMonomial i v → M) :
    componentAt hP.split C' (P.diff T y (monomialAt hP.split C w)) = 0 := funext fun R' => by
  rw [split, componentAt_sliceSplit]
  refine Finset.sum_eq_zero fun R _ => ?_
  rw [hP.diff, if_neg fun he => by rw [levelColumn_eq_of_join_eq he] at h; omega, zero_add]
  by_cases hc : sliceEntry e T y (levelJoin C R).1 (levelJoin C' R').1 = 0
  · rw [hc, zero_smul, map_zero, smul_zero]
  · have := (vanX_bound_of_sliceEntry_ne_zero hi hS hX hc).2
    rw [card_levelJoin_inter, card_levelJoin_inter] at this
    omega

omit hi in
theorem componentAt_diff_thin (T : Finset (Root (n + 1) 1)) {y y' : (columnSection n).Point}
    (hy : thinPoint y = thinPoint y') (w : RestMonomial i v → M) :
    componentAt hP.split Finset.univ (P.diff T y (monomialAt hP.split Finset.univ w)) =
      componentAt hP.split Finset.univ (P.diff T y' (monomialAt hP.split Finset.univ w)) :=
  funext fun R' => by
    rw [split, componentAt_sliceSplit, componentAt_sliceSplit]
    refine Finset.sum_congr rfl fun R _ => ?_
    have he : sliceEntry e T y (levelJoin Finset.univ R).1 (levelJoin Finset.univ R').1 =
        sliceEntry e T y' (levelJoin Finset.univ R).1 (levelJoin Finset.univ R').1 :=
      Finset.sum_congr rfl fun U _ => congrArg (_ * ·) (diff_congr_of_thinPoint hS hX hy
        (map_vanXRoot_univ ▸ Finset.subset_union_left))
    rw [hP.diff, hP.diff, hy, he]

omit hi in
theorem componentAt_diff_lead (y : (columnSection n).Point) {C C' : Finset (Fin n)}
    (hC : C'.card = C.card + 1) (w : RestMonomial i v → M) :
    componentAt hP.split C' (P.diff ∅ y (monomialAt hP.split C w)) =
      (-1 : ℂ) • ∑ c ∈ Cᶜ,
        if C' = insert c C then (Forms.shuffle {c} C * rowDifference y c) • w else 0 := by
  funext R'
  rw [split, componentAt_sliceSplit, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  have hterm : ∀ R, (columnSign C' R' * columnSign C R) • (σ ^ C'.card)
      (Ψ (P.diff ∅ y (Ψ.symm (Pi.single (levelJoin C R) ((σ ^ C.card) (w R)))))
        (levelJoin C' R')) =
      ((columnSign C' R' * columnSign C R) *
        sliceEntry e ∅ y (levelJoin C R).1 (levelJoin C' R').1) • w R := fun R => by
    rw [hP.diff, if_neg fun he => by rw [levelColumn_eq_of_join_eq he] at hC; omega, zero_add,
      Finset.card_empty, add_zero, pow_one, map_smul, ← Module.End.mul_apply σ,
      ← pow_succ', ← hC, pow_pow_self hP.sign_sign, smul_smul]
  simp only [hterm, sliceEntry_lead hS hX y hC, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases hcC : C' = insert c C
  · subst hcC
    rw [Finset.sum_eq_single R' (fun R _ hR => by rw [if_neg fun h => hR h.2, mul_zero, zero_smul])
      fun h => absurd (Finset.mem_univ _) h, if_pos ⟨rfl, rfl⟩, if_pos rfl, Pi.smul_apply,
      smul_smul]
    congr 1
    linear_combination -rowDifference y c * columnSign_mul_insert (Finset.mem_compl.1 hc) R'
  · rw [Finset.sum_eq_zero fun R _ => by rw [if_neg fun h => hcC h.1, mul_zero, zero_smul],
      if_neg hcC, Pi.zero_apply, smul_zero]

end Group

include hi hS hX in
/-- **The top monomial in the first column of `X̃`.** -/
theorem isTopMonomial : IsTopMonomial P hP.split (-1 : ℂ) where
  ne_zero := neg_ne_zero.2 one_ne_zero
  top_torus s _ w hA := hP.componentAt_rep_univ hi hS _ hA w
  top_root r t _ w hA := hP.componentAt_rep_univ hi hS _ hA w
  top_sign C w hC := funext fun R' => by
    rw [split, componentAt_sliceSplit]
    exact Finset.sum_eq_zero fun R _ => by
      rw [hP.sign, if_neg fun h => hC (levelColumn_eq_of_join_eq h).symm, map_zero, smul_zero]
  top_diff T y _ w hA := hP.componentAt_diff_univ hi hS hX T y hA w
  top_thin T _ _ w hy := hP.componentAt_diff_thin hS hX T hy w
  root_raise r _ _ w h := hP.curveDeriv_componentAt_rep hi hS r h w
  diff_raise T y _ _ w h := hP.componentAt_diff_raise hi hS hX T y h w
  lead y _ _ w h := hP.componentAt_diff_lead hS hX y h w

end IsCrossingSlice

end OblomkovRozansky.Markov
