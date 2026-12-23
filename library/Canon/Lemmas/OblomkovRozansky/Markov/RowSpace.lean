/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreRing
import Canon.Lemmas.OblomkovRozansky.Markov.RankMap
import Canon.OblomkovRozansky.Closure
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# The space of the Markov step before the projection

The last piece of the Markov step lives on the triples of rank `n + 2` with `X₀₀ = X₁₁` together
with a strictly upper triangular matrix `Y'` of rank `n + 1`.  Forgetting the first row and column
of the triple maps them to the restricted space of rank `n + 1`, and the fibres are affine spaces:
the first entry of `v` and the entries of the first rows of `X` and `Y` to the right of the
diagonal are free.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.rowSpace n`: the space.
* `OblomkovRozansky.Markov.forgetRow n`: the map to rank `n + 1`.
* `OblomkovRozansky.Markov.rowPointEquiv n`: the points as points of rank `n + 1` with the free
  entries.
* `OblomkovRozansky.Markov.rowRingEquiv n`: the functions as polynomials in the free entries over
  those of rank `n + 1`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ}

variable (n) in
/-- The triples of rank `n + 2` with `X₀₀ = X₁₁`. -/
def equalCorners : SubMulAction (EquivGroup Unit (n + 2) 1) (FreeTriple (n + 2)) where
  carrier := {p | p.X 0 0 = p.X 1 1}
  smul_mem' h p (hp : p.X 0 0 = p.X 1 1) := by
    have hX : ∀ i, (h • p).X i i = pairFactor h 0 * p.X i i := fun i => by
      show pairFactor h 0 * conj (matrixPart h) p.pair 0 i i = _
      rw [conj_apply_self (FreeTriple.blockTriangular_matrixPart h) p.blockTriangular_pair]
      rfl
    show (h • p).X 0 0 = (h • p).X 1 1
    rw [hX, hX, hp]

/-- A triple of rank `n + 2` with equal first two diagonal entries of `X`, and a strictly upper
triangular matrix of rank `n + 1`. -/
def RowPoint (n : ℕ) : Type :=
  equalCorners n ×
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ // ∀ i j, j ≤ i → A i j = 0}

/-- The triple without its first row and column. -/
def dropTriple (p : FreeTriple (n + 2)) : FreeTriple (n + 1) :=
  ⟨p.X.submatrix Fin.succ Fin.succ, p.Y.submatrix Fin.succ Fin.succ, p.v ∘ Fin.succ,
    fun _ _ h => p.upper (Fin.succ_lt_succ_iff.2 h),
    fun _ _ h => p.strictlyUpper (Fin.succ_le_succ_iff.2 h)⟩

/-- A point without the first row and column of its triple. -/
def RowPoint.drop (z : RowPoint n) : RestrictedPoint (n + 1) :=
  (dropTriple z.1.1, z.2)

theorem submatrix_succ_borel_conj (b : borelSubgroup (n + 1))
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : ∀ i : Fin n, M i.succ 0 = 0) :
    ((b : GL (Fin (n + 1)) ℂ).val * M * ((b : GL (Fin (n + 1)) ℂ)⁻¹).val).submatrix Fin.succ
        Fin.succ =
      (borelDropFirst b : GL (Fin n) ℂ).val * M.submatrix Fin.succ Fin.succ *
        ((borelDropFirst b : GL (Fin n) ℂ)⁻¹).val := by
  rw [submatrix_succ_mul fun i => by simp [mul_apply, Fin.sum_univ_succ, hM,
    show (b : GL (Fin (n + 1)) ℂ).val i.succ 0 = 0 from b.2 (Fin.succ_pos i)],
    submatrix_succ_mul fun i => b.2 (Fin.succ_pos i)]
  rfl

theorem dropTriple_smul (h : EquivGroup Unit (n + 2) 1) (p : FreeTriple (n + 2)) :
    dropTriple (h • p) = dropHom Unit (n + 1) 1 h • dropTriple p := by
  refine FreeTriple.ext ?_ ?_ ?_
  · show (pairFactor h 0 • conj (matrixPart h) p.pair 0).submatrix Fin.succ Fin.succ = _
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply]
    exact congrArg (pairFactor h 0 • ·)
      (submatrix_succ_borel_conj (h.2.1 0) fun i => p.upper (Fin.succ_pos i))
  · show (pairFactor h 1 • conj (matrixPart h) p.pair 1).submatrix Fin.succ Fin.succ = _
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply]
    exact congrArg (pairFactor h 1 • ·)
      (submatrix_succ_borel_conj (h.2.1 0) fun i => p.strictlyUpper (Fin.zero_le _))
  · funext i
    have h0 : (matrixPart h).val i.succ 0 = 0 := (h.2.1 0).2 (Fin.succ_pos i)
    show ((h.2.2.1 : ℂ) • (matrixPart h).val *ᵥ p.v) i.succ =
      ((h.2.2.1 : ℂ) • (matrixPart (dropHom Unit (n + 1) 1 h)).val *ᵥ (p.v ∘ Fin.succ)) i
    simp [mulVec, dotProduct, Fin.sum_univ_succ, h0, borelDropFirst_apply, matrixPart, dropHom]

instance : SMul (EquivGroup Unit (n + 2) 1) (RowPoint n) where
  smul h z := (h • z.1, (dropHom Unit (n + 1) 1 h • z.drop).2)

theorem RowPoint.drop_smul (h : EquivGroup Unit (n + 2) 1) (z : RowPoint n) :
    (h • z).drop = dropHom Unit (n + 1) 1 h • z.drop :=
  Prod.ext (dropTriple_smul h z.1.1) rfl

instance : MulAction (EquivGroup Unit (n + 2) 1) (RowPoint n) where
  one_smul z := by
    refine Prod.ext (one_smul (EquivGroup Unit (n + 2) 1) z.1) ?_
    show (dropHom Unit (n + 1) 1 1 • z.drop).2 = z.2
    rw [map_one, one_smul]
    rfl
  mul_smul g h z := by
    refine Prod.ext (mul_smul g h z.1) ?_
    show (dropHom Unit (n + 1) 1 (g * h) • z.drop).2 =
      (dropHom Unit (n + 1) 1 g • (h • z).drop).2
    rw [map_mul, mul_smul, RowPoint.drop_smul]

/-- The regular functions: those of the triple and the polynomials in the entries of `Y'`. -/
def rowRing (n : ℕ) : Subalgebra ℂ (RowPoint n → ℂ) :=
  Algebra.adjoin ℂ
    ((fun a z => a z.1.1) '' (FreeTriple.functions (n + 2) : Set (FreeTriple (n + 2) → ℂ)) ∪
      Set.range (fun (p : Fin (n + 1) × Fin (n + 1)) (z : RowPoint n) => z.2.1 p.1 p.2))

theorem triple_mem_rowRing {a : FreeTriple (n + 2) → ℂ}
    (ha : a ∈ FreeTriple.functions (n + 2)) : (fun z : RowPoint n => a z.1.1) ∈ rowRing n :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem comp_drop_mem {a : RestrictedPoint (n + 1) → ℂ} (ha : a ∈ restrictedRing (n + 1)) :
    (fun z : RowPoint n => a z.drop) ∈ rowRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨p, rfl⟩
    · induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · fin_cases a
          · exact triple_mem_rowRing (FreeTriple.entry 0 i.succ j.succ).2
          · exact triple_mem_rowRing (FreeTriple.entry 1 i.succ j.succ).2
        · exact triple_mem_rowRing (FreeTriple.vecEntry i.succ).2
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem rowRing_smul {a : RowPoint n → ℂ} (ha : a ∈ rowRing n) :
    (fun q : EquivGroup Unit (n + 2) 1 × RowPoint n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions (n + 2) 1) (rowRing n) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨p, rfl⟩
    · suffices ∀ g ∈ prodRing (equivGroupRing unitFunctions (n + 2) 1)
            (FreeTriple.functions (n + 2)),
          (fun q : EquivGroup Unit (n + 2) 1 × RowPoint n => g (q.1, q.2.1.1)) ∈
            prodRing (equivGroupRing unitFunctions (n + 2) 1) (rowRing n) from
        this _ (regular_smul_freeTriple hf)
      intro g hg
      induction hg using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing hc
        · exact snd_mem_prodRing (triple_mem_rowRing hc)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · suffices ∀ g ∈ prodRing (equivGroupRing unitFunctions (n + 1) 1) (restrictedRing (n + 1)),
          (fun q : EquivGroup Unit (n + 2) 1 × RowPoint n =>
            g (dropHom Unit (n + 1) 1 q.1, q.2.drop)) ∈
            prodRing (equivGroupRing unitFunctions (n + 2) 1) (rowRing n) from
        this _ (restrictedRing_smul (Y'_mem_restrictedRing p.1 p.2))
      intro g hg
      induction hg using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing (dropHom_regular hc)
        · exact snd_mem_prodRing (comp_drop_mem hc)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- These points are an affine variety. -/
theorem isCoordinateRing_rowRing : IsCoordinateRing (rowRing n) := by
  refine FreeTriple.isCoordinateRing_functions.adjoin_union (fun z : RowPoint n => z.1.1)
    (Set.finite_range _) (fun z z' h h' => Prod.ext (Subtype.ext h)
      (Subtype.ext (Matrix.ext fun i j => h' _ ⟨(i, j), rfl⟩))) fun χ z hz => ?_
  have h0 : z.X 0 0 - z.X 1 1 = 0 :=
    (hz _ (FreeTriple.entry 0 0 0 - FreeTriple.entry 0 1 1).2).symm.trans
      ((congrArg χ (Subtype.ext (funext fun y => sub_eq_zero.2 y.1.2))).trans (map_zero χ))
  refine ⟨(⟨z, sub_eq_zero.1 h0⟩, ⟨fun i j => χ ⟨_, Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)⟩,
    fun i j h => (congrArg χ (Subtype.ext (funext fun y => y.2.2 i j h))).trans (map_zero χ)⟩),
      rfl, ?_⟩
  rintro _ ⟨p, rfl⟩
  rfl

/-- The space of these points. -/
abbrev rowSpace (n : ℕ) : BorelSpace Unit unitFunctions (n + 2) 1 where
  Point := RowPoint n
  ring := rowRing n
  variety := isCoordinateRing_rowRing
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ => rowRing_smul

variable (n) in
/-- Forgetting the first row and column, as a map to rank `n + 1` seen in one rank more. -/
def forgetRow : CopyMap (rowSpace n) (restrictedSpace (n + 1)).inflate where
  toFun := RowPoint.drop
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ ha := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, ha, rfl⟩)))
  regular _ := comp_drop_mem
  map_smul := RowPoint.drop_smul

/-! ### Coordinates on the fibres -/

/-- The free entries: those of a first row. -/
abbrev RowIndex (n : ℕ) : Type :=
  Option (Fin 2 × Fin (n + 1))

/-- The corner entries of the two matrices. -/
def cornerPair (z : RestrictedPoint (n + 1)) : Fin 2 → ℂ :=
  ![z.triple.X 0 0, 0]

/-- The free entries of a point. -/
def RowPoint.entries (z : RowPoint n) : RowIndex n → ℂ :=
  fun o => o.elim (z.1.1.v 0) fun p => z.1.1.pair p.1 0 p.2.succ

/-- The triple with the given smaller one and free entries. -/
def rowTriple (z : RestrictedPoint (n + 1)) (c : RowIndex n → ℂ) : FreeTriple (n + 2) where
  X := extendFamily z.triple.pair (cornerPair z) (rowEquiv c) 0
  Y := extendFamily z.triple.pair (cornerPair z) (rowEquiv c) 1
  v := extendVec z.triple.v (rowEquiv c)
  upper i j h := by
    induction i using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero j)
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [extendFamily]
      | succ j =>
        simpa [extendFamily, FreeTriple.pair] using z.triple.upper (Fin.succ_lt_succ_iff.1 h)
  strictlyUpper i j h := by
    induction j using Fin.cases with
    | zero => induction i using Fin.cases <;> simp [extendFamily, cornerPair]
    | succ j =>
      induction i using Fin.cases with
      | zero => exact absurd h (not_le_of_gt (Fin.succ_pos j))
      | succ i =>
        simpa [extendFamily, FreeTriple.pair] using
          z.triple.strictlyUpper (Fin.succ_le_succ_iff.1 h)

theorem rowTriple_mem (z : RestrictedPoint (n + 1)) (c : RowIndex n → ℂ) :
    rowTriple z c ∈ equalCorners n := by
  show extendFamily z.triple.pair (cornerPair z) _ 0 0 0 =
    extendFamily z.triple.pair (cornerPair z) _ 0 (Fin.succ 0) (Fin.succ 0)
  simp [extendFamily, cornerPair, FreeTriple.pair]

variable (n) in
/-- **A point is a point of rank `n + 1` with its free entries.** -/
def rowPointEquiv : RowPoint n ≃ RestrictedPoint (n + 1) × (RowIndex n → ℂ) where
  toFun z := (z.drop, z.entries)
  invFun p := (⟨rowTriple p.1 p.2, rowTriple_mem p.1 p.2⟩, p.1.2)
  left_inv := by
    rintro ⟨⟨p, hp⟩, A⟩
    refine Prod.ext (Subtype.ext (FreeTriple.ext (Matrix.ext fun i j => ?_)
      (Matrix.ext fun i j => ?_) (funext fun i => ?_))) rfl
    · induction i using Fin.cases <;> induction j using Fin.cases
      exacts [hp.symm, rfl, (p.upper (Fin.succ_pos _)).symm, rfl]
    · induction i using Fin.cases <;> induction j using Fin.cases
      exacts [(p.strictlyUpper le_rfl).symm, rfl, (p.strictlyUpper (Fin.zero_le _)).symm, rfl]
    · induction i using Fin.cases <;> rfl
  right_inv p := by
    refine Prod.ext rfl (funext fun s => ?_)
    rcases s with _ | ⟨a, j⟩
    · rfl
    · fin_cases a <;> rfl

/-! ### Functions -/

open MvPolynomial

variable (n) in
/-- A function of rank `n + 1` as one on the space. -/
def pullRow : restrictedRing (n + 1) →ₐ[ℂ] rowRing n :=
  AlgHom.mk' { toFun := fun a => ⟨fun z => a.1 z.drop, comp_drop_mem a.2⟩, map_one' := rfl,
               map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

/-- A free entry as a function. -/
def entryFunction (o : RowIndex n) : rowRing n :=
  ⟨fun z => z.entries o, by
    rcases o with _ | ⟨a, j⟩
    · exact triple_mem_rowRing (FreeTriple.vecEntry 0).2
    · exact triple_mem_rowRing (FreeTriple.entry a 0 j.succ).2⟩

variable (n) in
/-- Polynomials in the free entries over the functions of rank `n + 1`, as functions. -/
def rowPolynomial : MvPolynomial (RowIndex n) (restrictedRing (n + 1)) →ₐ[ℂ] rowRing n :=
  aevalTower (pullRow n) entryFunction

theorem rowPolynomial_X (o : RowIndex n) : rowPolynomial n (X o) = entryFunction o :=
  aevalTower_X _ _ o

theorem rowPolynomial_C (a : restrictedRing (n + 1)) : rowPolynomial n (C a) = pullRow n a :=
  aevalTower_C _ _ a

/-- The value of a polynomial at a point. -/
theorem rowPolynomial_apply (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1)))
    (z : RowPoint n) :
    (rowPolynomial n p).1 z = eval₂ ((Pi.evalAlgHom ℂ (fun _ => ℂ) z.drop).comp
      (restrictedRing (n + 1)).val).toRingHom z.entries p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rowPolynomial_C, eval₂_C]
    rfl
  | add p q hp hq => rw [map_add, eval₂_add, ← hp, ← hq]; rfl
  | mul_X p s hp => rw [map_mul, eval₂_mul, eval₂_X, ← hp, rowPolynomial_X]; rfl

theorem rowPolynomial_injective : Function.Injective (rowPolynomial n) := by
  intro p q h
  refine MvPolynomial.ext p q fun d => Subtype.ext (funext fun z => ?_)
  set φ := ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (restrictedRing (n + 1)).val).toRingHom
  have e : map φ p = map φ q := MvPolynomial.funext fun c => by
    have hc := congrArg (fun a : rowRing n => a.1 ((rowPointEquiv n).symm (z, c))) h
    simp only [rowPolynomial_apply] at hc
    rw [show ((rowPointEquiv n).symm (z, c)).drop = z from
        congrArg Prod.fst ((rowPointEquiv n).apply_symm_apply (z, c)),
      show ((rowPointEquiv n).symm (z, c)).entries = c from
        congrArg Prod.snd ((rowPointEquiv n).apply_symm_apply (z, c))] at hc
    rw [eval_map, eval_map]
    exact hc
  simpa [coeff_map, φ] using congrArg (coeff d) e

theorem mem_range_rowPolynomial {a : RowPoint n → ℂ} (ha : a ∈ rowRing n) :
    ∃ p, (rowPolynomial n p).1 = a := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              fin_cases a
              · exact ⟨C ⟨_, triple_mem_restrictedRing (FreeTriple.entry 0 0 0).2⟩,
                  (congrArg Subtype.val (rowPolynomial_C _)).trans
                    (funext fun z => z.1.2.symm)⟩
              · exact ⟨0, (congrArg Subtype.val (map_zero (rowPolynomial n))).trans
                  (funext fun z => (z.1.1.strictlyUpper le_rfl).symm)⟩
            | succ j =>
              exact ⟨X (some (a, j)), congrArg Subtype.val (rowPolynomial_X _)⟩
          | succ i =>
            induction j using Fin.cases with
            | zero =>
              exact ⟨0, (congrArg Subtype.val (map_zero (rowPolynomial n))).trans
                (funext fun z => (z.1.1.blockTriangular_pair a (Fin.succ_pos i)).symm)⟩
            | succ j =>
              refine ⟨C ⟨_, triple_mem_restrictedRing (FreeTriple.entry a i j).2⟩,
                (congrArg Subtype.val (rowPolynomial_C _)).trans (funext fun z => ?_)⟩
              fin_cases a <;> rfl
        · induction i using Fin.cases with
          | zero => exact ⟨X none, congrArg Subtype.val (rowPolynomial_X _)⟩
          | succ i =>
            exact ⟨C ⟨_, triple_mem_restrictedRing (FreeTriple.vecEntry i).2⟩,
              (congrArg Subtype.val (rowPolynomial_C _)).trans (funext fun z => rfl)⟩
      | algebraMap c =>
        exact ⟨algebraMap ℂ _ c, congrArg Subtype.val ((rowPolynomial n).commutes c)⟩
      | add x y _ _ hx hy =>
        obtain ⟨p, hp⟩ := hx
        obtain ⟨q, hq⟩ := hy
        exact ⟨p + q, by rw [map_add, Subalgebra.coe_add, hp, hq]; rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨p, hp⟩ := hx
        obtain ⟨q, hq⟩ := hy
        exact ⟨p * q, by rw [map_mul, Subalgebra.coe_mul, hp, hq]; rfl⟩
    · exact ⟨C ⟨_, Y'_mem_restrictedRing i j⟩,
        (congrArg Subtype.val (rowPolynomial_C _)).trans (funext fun z => rfl)⟩
  | algebraMap c => exact ⟨algebraMap ℂ _ c, congrArg Subtype.val ((rowPolynomial n).commutes c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, congrArg Subtype.val (map_add (rowPolynomial n) p q)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, congrArg Subtype.val (map_mul (rowPolynomial n) p q)⟩

variable (n) in
/-- **The functions on the space are the polynomials in the free entries over those of rank
`n + 1`.** -/
def rowRingEquiv : MvPolynomial (RowIndex n) (restrictedRing (n + 1)) ≃ₐ[ℂ] rowRing n :=
  AlgEquiv.ofBijective (rowPolynomial n) ⟨rowPolynomial_injective, fun a =>
    (mem_range_rowPolynomial a.2).imp fun _ h => Subtype.ext h⟩

theorem rowRingEquiv_apply (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) :
    rowRingEquiv n p = rowPolynomial n p :=
  rfl

end OblomkovRozansky.Markov
