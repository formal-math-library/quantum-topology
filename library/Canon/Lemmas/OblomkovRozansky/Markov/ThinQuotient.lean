/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CoordinatePresentations
import Canon.Lemmas.OblomkovRozansky.KoszulBottom
import Canon.Lemmas.OblomkovRozansky.Markov.RowCover
import Canon.Lemmas.OblomkovRozansky.Markov.ThinSpace

/-!
# From the thin space to the row space

The thin space of rank `m + 2` is an affine space: the entries of its matrices and its vector are
coordinates.  Its entries of `X` below the diagonal and the difference of the first two diagonal
ones present the image of the row space, so a factorisation of zero split along monomials in them
has the homology of its bottom, a factorisation on the row space.  The cover of the thin space by
the minors of `X`, `Y` and the vector goes to that of the row space, and comes from that of the
gauge section.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.rowThin`: the map from the row space.
* `OblomkovRozansky.Markov.thinCover n`: the cover of the thin space.
* `OblomkovRozansky.Markov.rowQuotient`: the bottom on the row space.

## Main results

* `OblomkovRozansky.Markov.isInvariantCoordinates_thinHom`: the coordinates.
* `OblomkovRozansky.Markov.isRelativePresentation_thinRows`: the presentation.
* `OblomkovRozansky.Markov.nonempty_homology_rowQuotient`: the homologies agree.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace MatrixFactorization.BorelSpace

variable {k ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ k ℓ}

/-- Two covers agree when their functions and their characters do. -/
theorem CoverFamily.ext_of_fn_weight {κ : Type} {φ ψ : S.CoverFamily κ} (h : φ.fn = ψ.fn)
    (h' : φ.weight = ψ.weight) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  cases h'
  rfl

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor evalAt)

variable {n m : ℕ}

/-! ### Coordinates -/

theorem mem_leftInvariants_thinSpace {a : ThinPoint n → ℂ} (ha : a ∈ thinRing n) :
    a ∈ (thinSpace n).leftInvariants :=
  ⟨ha, fun g z => by rw [show ((g, 1, 1) : EquivGroup Unit (n + 1) 1) = 1 from rfl, one_smul]⟩

variable (n) in
/-- The free entries of a thin point: of `X`, of `Y`, of `Y'` and of the vector. -/
abbrev ThinVar : Type :=
  (({p : Fin (n + 1) × Fin (n + 1) // p.2 = 0 → p.1 = 0} ⊕
    {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}) ⊕ {p : Fin n × Fin n // p.1 < p.2}) ⊕
      Fin (n + 1)

/-- The value of a free entry. -/
def ThinPoint.value (z : ThinPoint n) : ThinVar n → ℂ
  | .inl (.inl (.inl p)) => z.X p.1.1 p.1.2
  | .inl (.inl (.inr p)) => z.Y p.1.1 p.1.2
  | .inl (.inr p) => z.Y' p.1.1 p.1.2
  | .inr i => z.v i

/-- A free entry as an invariant function. -/
def thinEntry : ThinVar n → (thinSpace n).leftInvariants
  | .inl (.inl (.inl p)) => ⟨_, mem_leftInvariants_thinSpace (X_mem_thinRing p.1.1 p.1.2)⟩
  | .inl (.inl (.inr p)) => ⟨_, mem_leftInvariants_thinSpace (Y_mem_thinRing p.1.1 p.1.2)⟩
  | .inl (.inr p) => ⟨_, mem_leftInvariants_thinSpace (Y'_mem_thinRing p.1.1 p.1.2)⟩
  | .inr i => ⟨_, mem_leftInvariants_thinSpace (v_mem_thinRing i)⟩

variable (n) in
/-- The polynomials in the free entries as functions. -/
def thinHom : MvPolynomial (ThinVar n) ℂ →ₐ[ℂ] (thinSpace n).leftInvariants :=
  aeval thinEntry

theorem thinHom_apply (p : MvPolynomial (ThinVar n) ℂ) (z : ThinPoint n) :
    (thinHom n p : ThinPoint n → ℂ) z = eval z.value p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [thinHom]
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
  | mul_X p s hp =>
    rw [map_mul, map_mul, eval_X, ← hp,
      show thinHom n (X s) = thinEntry s from aeval_X _ s]
    rcases s with ((p | p) | p) | i <;> rfl

/-- The point with given free entries. -/
def thinOfValue (x : ThinVar n → ℂ) : ThinPoint n where
  X := Matrix.of fun i j => if h : j = 0 → i = 0 then x (.inl (.inl (.inl ⟨(i, j), h⟩))) else 0
  Y := Matrix.of fun i j => if h : i < j then x (.inl (.inl (.inr ⟨(i, j), h⟩))) else 0
  Y' := Matrix.of fun i j => if h : i < j then x (.inl (.inr ⟨(i, j), h⟩)) else 0
  v i := x (.inr i)
  firstColumn i := by simp [Fin.succ_ne_zero]
  Y_strict _ _ h := dif_neg (not_lt.2 h)
  Y'_strict _ _ h := dif_neg (not_lt.2 h)

theorem value_thinOfValue (x : ThinVar n → ℂ) : (thinOfValue x).value = x := by
  funext s
  rcases s with ((⟨p, h⟩ | ⟨p, h⟩) | ⟨p, h⟩) | i
  exacts [dif_pos h, dif_pos h, dif_pos h, rfl]

theorem exists_thinHom_eq {a : ThinPoint n → ℂ} (ha : a ∈ thinRing n) :
    ∃ p, (thinHom n p : ThinPoint n → ℂ) = a := by
  have key := comp_liftPoint_mem_of (n := n)
    (A := (((thinSpace n).leftInvariants.val).comp (thinHom n)).range)
    (fun i j => ?_) (fun i j => ?_) (fun i j => ?_) (fun i => ?_) ha
  · obtain ⟨p, hp⟩ := key
    exact ⟨p, hp.trans (funext fun z => congrArg a (thinPoint_liftPoint z 0))⟩
  · by_cases h : j = 0 → i = 0
    · exact ⟨X (.inl (.inl (.inl ⟨(i, j), h⟩))), congrArg Subtype.val (aeval_X _ _)⟩
    · rw [Classical.not_imp] at h
      obtain ⟨rfl, hi⟩ := h
      obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact ⟨0, (map_zero _).trans (funext fun z => (z.firstColumn c).symm)⟩
  · by_cases h : i < j
    · exact ⟨X (.inl (.inl (.inr ⟨(i, j), h⟩))), congrArg Subtype.val (aeval_X _ _)⟩
    · exact ⟨0, (map_zero _).trans (funext fun z => (z.Y_strict i j (not_lt.1 h)).symm)⟩
  · by_cases h : i < j
    · exact ⟨X (.inl (.inr ⟨(i, j), h⟩)), congrArg Subtype.val (aeval_X _ _)⟩
    · exact ⟨0, (map_zero _).trans (funext fun z => (z.Y'_strict i j (not_lt.1 h)).symm)⟩
  · exact ⟨X (.inr i), congrArg Subtype.val (aeval_X _ _)⟩

theorem thinHom_bijective : Function.Bijective (thinHom n) := by
  refine ⟨fun p q h => MvPolynomial.funext fun x => ?_, fun a =>
    (exists_thinHom_eq a.2.1).imp fun _ h => Subtype.ext h⟩
  rw [← value_thinOfValue x, ← thinHom_apply, ← thinHom_apply, h]

variable (n) in
/-- **The invariant functions are the polynomials in the free entries.** -/
theorem isInvariantCoordinates_thinHom : IsInvariantCoordinates (thinHom n) 1 where
  exists_point x _ := ⟨thinOfValue x, fun p => by rw [thinHom_apply, value_thinOfValue]⟩
  localization := by
    let := (thinHom n).toRingHom.toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one thinHom_bijective

/-! ### The row space in the thin space -/

/-- The thin point of a point of the row space. -/
def rowThin (z : RowPoint m) : ThinPoint (m + 1) where
  X := z.1.1.X
  Y := z.1.1.Y
  Y' := z.2.1
  v := z.1.1.v
  firstColumn i := z.1.1.upper (Fin.succ_pos i)
  Y_strict _ _ h := z.1.1.strictlyUpper h
  Y'_strict := z.2.2

theorem rowThin_smul (h : EquivGroup Unit (m + 2) 1) (z : RowPoint m) :
    rowThin (h • z) = h • rowThin z := by
  refine ThinPoint.ext ?_ ?_ ?_ rfl
  · show (h • z.1.1).X = _
    simp [ThinPoint.smul_X, rowThin, conj, pairFactor, FreeTriple.pair,
      show (h • z.1.1).X = pairFactor h 0 • conj (matrixPart h) z.1.1.pair 0 from rfl]
  · show (h • z.1.1).Y = _
    simp [ThinPoint.smul_Y, rowThin, conj, pairFactor, FreeTriple.pair,
      show (h • z.1.1).Y = pairFactor h 1 • conj (matrixPart h) z.1.1.pair 1 from rfl]
  · show (dropHom Unit (m + 1) 1 h • z.drop).Y' = _
    rw [OblomkovRozansky.smul_Y', ThinPoint.smul_Y']
    simp [rowThin, RowPoint.drop, pairFactor, matrixPart, dropHom]

theorem comp_rowThin_mem {a : ThinPoint (m + 1) → ℂ} (ha : a ∈ thinRing (m + 1)) :
    (fun z => a (rowThin z)) ∈ rowRing m := by
  obtain ⟨p, rfl⟩ := exists_thinHom_eq ha
  clear ha
  suffices (fun z : RowPoint m => eval (rowThin z).value p) ∈ rowRing m from
    (funext fun z : RowPoint m => thinHom_apply p (rowThin z)).symm ▸ this
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact Subalgebra.algebraMap_mem (rowRing m) a
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p s hp =>
    simp only [map_mul, eval_X]
    refine mul_mem hp ?_
    rcases s with ((⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | ⟨p, h⟩) | i
    exacts [triple_mem_rowRing (FreeTriple.entry 0 i j).2,
      triple_mem_rowRing (FreeTriple.entry 1 i j).2, Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩),
      triple_mem_rowRing (FreeTriple.vecEntry i).2]

theorem exists_comp_rowThin {a : RowPoint m → ℂ} (ha : a ∈ rowRing m) :
    ∃ b ∈ thinRing (m + 1), ∀ z, b (rowThin z) = a z := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · fin_cases a
          · exact ⟨_, X_mem_thinRing i j, fun z => rfl⟩
          · exact ⟨_, Y_mem_thinRing i j, fun z => rfl⟩
        · exact ⟨_, v_mem_thinRing i, fun z => rfl⟩
      | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun z => rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨b, hb, e⟩ := hx
        obtain ⟨b', hb', e'⟩ := hy
        exact ⟨_, add_mem hb hb', fun z => by simp [e, e']⟩
      | mul x y _ _ hx hy =>
        obtain ⟨b, hb, e⟩ := hx
        obtain ⟨b', hb', e'⟩ := hy
        exact ⟨_, mul_mem hb hb', fun z => by simp [e, e']⟩
    · exact ⟨_, Y'_mem_thinRing i j, fun z => rfl⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun z => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, e⟩ := hx
    obtain ⟨b', hb', e'⟩ := hy
    exact ⟨_, add_mem hb hb', fun z => by simp [e, e']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, e⟩ := hx
    obtain ⟨b', hb', e'⟩ := hy
    exact ⟨_, mul_mem hb hb', fun z => by simp [e, e']⟩

variable (m) in
/-- The image of the row space. -/
def rowImage : SubMulAction (EquivGroup Unit (m + 2) 1) (thinSpace (m + 1)).Point where
  carrier := Set.range (rowThin (m := m))
  smul_mem' h := by
    rintro _ ⟨z, rfl⟩
    exact ⟨h • z, rowThin_smul h z⟩

theorem exists_rowThin_eq {z : ThinPoint (m + 1)} (hz : z ∈ rowImage m) :
    ∃ w, rowThin w = z :=
  hz

/-- The equations of the image: the entries of `X` below the diagonal outside the first column,
and a multiple of the difference of the first two diagonal entries. -/
def thinRow (ε : ℂ) : Option (Root (m + 1) 1) → (thinSpace (m + 1)).leftInvariants
  | some a => ⟨_, mem_leftInvariants_thinSpace (X_mem_thinRing a.col.succ a.row.succ)⟩
  | none => ε • (⟨_, mem_leftInvariants_thinSpace
      (sub_mem (X_mem_thinRing 0 0) (X_mem_thinRing 1 1))⟩ : (thinSpace (m + 1)).leftInvariants)

theorem thinRow_some (ε : ℂ) (a : Root (m + 1) 1) (z : ThinPoint (m + 1)) :
    (thinRow ε (some a) : ThinPoint (m + 1) → ℂ) z = z.X a.col.succ a.row.succ :=
  rfl

theorem thinRow_none (ε : ℂ) (z : ThinPoint (m + 1)) :
    (thinRow (m := m) ε none : ThinPoint (m + 1) → ℂ) z = ε * (z.X 0 0 - z.X 1 1) :=
  rfl

theorem mem_rowImage_iff {ε : ℂ} (hε : ε ≠ 0) {z : ThinPoint (m + 1)} :
    z ∈ rowImage m ↔ ∀ o, (thinRow (m := m) ε o : ThinPoint (m + 1) → ℂ) z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ (_ | a)
    · rw [thinRow_none, show (rowThin w).X 0 0 = (rowThin w).X 1 1 from w.1.2, sub_self, mul_zero]
    · exact w.1.1.upper (Fin.succ_lt_succ_iff.2 a.row_lt_col)
  · intro h
    have hup : ∀ {i k}, k < i → z.X i k = 0 := by
      intro i k hki
      induction i using Fin.cases with
      | zero => exact absurd hki (Fin.not_lt_zero k)
      | succ i =>
        induction k using Fin.cases with
        | zero => exact z.firstColumn i
        | succ k => exact h (some ⟨0, k, i, Fin.succ_lt_succ_iff.1 hki⟩)
    have hd : z.X 0 0 = z.X 1 1 :=
      sub_eq_zero.1 ((mul_eq_zero.1 (h none)).resolve_left hε)
    exact ⟨(⟨⟨z.X, z.Y, z.v, fun _ _ => hup, fun _ _ => z.Y_strict _ _⟩, hd⟩,
      ⟨z.Y', z.Y'_strict⟩), rfl⟩

theorem rowThin_vanishes {ε : ℂ} (hε : ε ≠ 0) (o : Option (Root (m + 1) 1)) (z : RowPoint m) :
    (thinRow ε o : ThinPoint (m + 1) → ℂ) (rowThin z) = 0 :=
  (mem_rowImage_iff hε).1 ⟨z, rfl⟩ o

/-- The coordinate removed by an equation. -/
def rowVar : Option (Root (m + 1) 1) → ThinVar (m + 1)
  | some a => .inl (.inl (.inl ⟨(a.col.succ, a.row.succ), fun h =>
      absurd h (Fin.succ_ne_zero _)⟩))
  | none => .inl (.inl (.inl ⟨(0, 0), fun _ => rfl⟩))

/-- The coordinate `X₁₁`. -/
abbrev cornerVar : ThinVar (m + 1) :=
  .inl (.inl (.inl ⟨(1, 1), fun h => h⟩))

theorem rowVar_injective : Function.Injective (rowVar (m := m)) := by
  rintro (_ | a) (_ | b) h <;>
    simp only [rowVar, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
  · rfl
  · exact absurd h.1.symm (Fin.succ_ne_zero _)
  · exact absurd h.1 (Fin.succ_ne_zero _)
  · exact congrArg some (Root.ext' (Subsingleton.elim _ _) (Fin.succ_injective _ h.2)
      (Fin.succ_injective _ h.1))

theorem cornerVar_ne_rowVar (o : Option (Root (m + 1) 1)) : cornerVar ≠ rowVar o := by
  rcases o with _ | a <;> intro h <;>
    simp only [cornerVar, rowVar, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
  · exact Fin.zero_ne_one h.1.symm
  · rw [← Fin.succ_zero_eq_one] at h
    exact a.row_lt_col.ne ((Fin.succ_injective _ h.2).symm.trans (Fin.succ_injective _ h.1))

/-- An equation in the coordinates. -/
def rowPoly (ε : ℂ) : Option (Root (m + 1) 1) → MvPolynomial (ThinVar (m + 1)) ℂ
  | some a => X (rowVar (some a))
  | none => C ε * (X (rowVar none) - X cornerVar)

theorem thinHom_rowPoly (ε : ℂ) (o : Option (Root (m + 1) 1)) :
    thinHom (m + 1) (rowPoly ε o) = thinRow ε o := by
  refine Subtype.ext (funext fun z => ?_)
  rw [thinHom_apply]
  rcases o with _ | a
  · rw [rowPoly, map_mul, map_sub, eval_C, eval_X, eval_X]
    rfl
  · rw [rowPoly, eval_X]
    rfl

/-- **The equations present the image of the row space.** -/
theorem isRelativePresentation_thinRows {ι : Type} [Fintype ι] [LinearOrder ι]
    (e : ι ≃ Option (Root (m + 1) 1)) {ε : ℂ} (hε : ε ≠ 0) :
    IsRelativePresentation (thinSpace (m + 1)) ⊤ (rowImage m) fun a => thinRow ε (e a) := by
  refine (isInvariantCoordinates_thinHom (m + 1)).isRelativePresentation_of_cutsOutRegularly
    (U := []) (cutsOutRegularly_variables (L := []) List.nodup_nil (by simp))
    (Finset.nodup_toList Finset.univ) (fun a => by simp) (E := fun a => rowPoly ε (e a)) ?_
    (fun a => thinHom_rowPoly ε (e a) ▸ Associated.refl _)
    (fun z => ⟨fun _ q hq => absurd hq List.not_mem_nil, fun _ => trivial⟩) fun z =>
      ⟨fun hz => ⟨trivial, fun a => (mem_rowImage_iff hε).1 hz (e a)⟩, fun hz =>
        (mem_rowImage_iff hε).2 fun o => by simpa using hz.2 (e.symm o)⟩
  refine CutsOutRegularly.append_translations
    (cutsOutRegularly_variables (L := []) List.nodup_nil (by simp))
    (Finset.nodup_toList Finset.univ) (fun a => rowVar (e a))
    (fun a => C ((e a).elim ε fun _ => 1)) (fun a => rowPoly ε (e a))
    (fun a _ => (IsUnit.map C (isUnit_iff_ne_zero.2 ?_)).dvd) (fun a _ => C_mem_freeOf _ _)
    (by simp) (fun a _ b _ hab => ?_) (fun a _ => ?_) fun a _ => one_mem _
  · cases e a <;> simp [hε]
  · have hne : rowVar (e b) ≠ rowVar (e a) := fun h =>
      hab (e.injective (rowVar_injective h).symm)
    generalize e a = o at hne
    generalize e b = o' at hne
    rcases o' with _ | b
    · exact mul_mem (C_mem_freeOf _ _)
        (sub_mem (X_mem_freeOf hne) (X_mem_freeOf (cornerVar_ne_rowVar o)))
    · exact X_mem_freeOf hne
  · rcases e a with _ | c
    · simp only [rowPoly, Option.elim_none, mul_sub, sub_sub_cancel_left]
      exact neg_mem (mul_mem (C_mem_freeOf _ _) (X_mem_freeOf (cornerVar_ne_rowVar none)))
    · simp [rowPoly]

/-! ### The covers -/

theorem thinPair_smul (h : EquivGroup Unit (n + 1) 1) (z : ThinPoint n) :
    ![(h • z).X, (h • z).Y] = fun a => pairFactor h a • conj (matrixPart h) ![z.X, z.Y] a := by
  funext a
  fin_cases a <;> simp [ThinPoint.smul_X, ThinPoint.smul_Y, pairFactor, conj]

/-- The product of the corner minors of a tuple of words at a thin point. -/
def thinMinor (w : Fin (n + 1) → List (Fin 2)) (z : ThinPoint n) : ℂ :=
  cornerMinors (wordMatrix ![z.X, z.Y] z.v w)

theorem thinMinor_smul (w : Fin (n + 1) → List (Fin 2)) (h : EquivGroup Unit (n + 1) 1)
    (z : ThinPoint n) : thinMinor w (h • z) = chartWeight w h * thinMinor w z := by
  rw [thinMinor, thinMinor, thinPair_smul, ThinPoint.smul_v, cornerMinors_wordMatrix_smul,
    cornerMinors_wordMatrix_conj (FreeTriple.blockTriangular_matrixPart h),
    chartWeight, mul_assoc]

theorem thinMinor_thinPoint (w : Fin (n + 1) → List (Fin 2)) (y : (columnSection n).Point) :
    thinMinor w (thinPoint y) = frameMinorFun 1 w y.1 := by
  simp [thinMinor, frameMinorFun, framePair, frameVec, thinPoint, y.2.2.1]

variable (n) in
/-- The cover of the thin space by the minors of the words in `X` and `Y` at the vector. -/
def thinCover : (thinSpace n).CoverFamily (ChartIndex (n + 1)) where
  fn w := ⟨thinMinor (ofLex w.1), mem_leftInvariants_thinSpace (mem_thinRing.2 (by
      simpa only [thinMinor_thinPoint] using
        framed_mem_columnSection (frameMinorFun_mem 1 (ofLex w.1)))),
    fun r t z => by
      show thinMinor (ofLex w.1) (rootSubgroup r t • z) = _
      rw [thinMinor_smul, chartWeight_rootSubgroup, one_mul]⟩
  weight := (closureCover (n + 1)).weight
  fn_smul w s z := by
    show thinMinor (ofLex w.1) ((torusIncl Unit (n + 1) 1 s)⁻¹ • z) = _
    have e : ((closureCover (n + 1)).weight w s : ℂ) =
        coverWeight {w} (torusIncl Unit (n + 1) 1 s)⁻¹ := by
      rw [coe_closureCover_weight, inv_eq_of_mul_eq_one_right (coverWeight_mul_inv {w} _)]
    rw [thinMinor_smul, e, coverWeight, Finset.prod_singleton]

variable (n) in
/-- **On the gauge section the cover is that of the second frame.** -/
theorem pull_forgetThin_thinCover :
    CoverFamily.pull (forgetThin n) (thinCover n) =
      gaugeCover (frameCover 1) ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
        isWideClosed_firstRowRoots := by
  have hfn : (CoverFamily.pull (forgetThin n) (thinCover n)).fn =
      (gaugeCover (frameCover 1) ∅ (firstRowRoots n)
        (fun _ ha => absurd ha (Finset.notMem_empty _)) isWideClosed_firstRowRoots).fn :=
    funext fun w => Subtype.ext (funext fun y => thinMinor_thinPoint (ofLex w.1) y)
  exact CoverFamily.ext_of_fn_weight hfn rfl

variable (n) in
/-- The cover of the gauge section as the cover of the thin space along the projection. -/
theorem along_thinPoint_thinCover :
    (thinCover n).along thinPoint thinPoint_smul (S' := columnSection n) (fun _ ha => ha) =
      gaugeCover (frameCover 1) ∅ (firstRowRoots n) (fun _ ha => absurd ha (Finset.notMem_empty _))
        isWideClosed_firstRowRoots :=
  (CoverFamily.ext_of_fn_weight rfl rfl).trans (pull_forgetThin_thinCover n)

variable (m) in
/-- **The cover goes to that of the row space.** -/
theorem along_thinCover :
    (thinCover (m + 1)).along rowThin rowThin_smul (fun _ => comp_rowThin_mem) = rowCover m :=
  CoverFamily.ext_of_fn_weight (funext fun w => Subtype.ext (funext fun z =>
    (evalAt_chartMinor z.1.1 (ofLex w.1)).symm)) rfl

/-! ### The bottom on the row space -/

/-- The section of a space on which no group acts strongly. -/
def trivialSection {k : ℕ} (S : BorelSpace Unit unitFunctions k 1) : StrongSection S where
  copy := 0
  right := 1
  toFun _ := 1
  equivariant _ _ := rfl
  regular a _ := Subalgebra.algebraMap_mem S.ring (a 1)
  right_regular a _ := Subalgebra.algebraMap_mem (equivGroupRing unitFunctions k 1) (a 1)

section Bottom

variable {ι : Type} [Fintype ι] [LinearOrder ι] (e : ι ≃ Option (Root (m + 1) 1)) {ε : ℂ}
  (hε : ε ≠ 0) {P : MixedFactorization (thinSpace (m + 1)) (0 : ThinPoint (m + 1) → ℂ)}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Φ : P.carrier ≃ₗ[ℂ] (Finset ι → V)}
  (hgraded : ∀ h, ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.rep h (monomialAt Φ A v)) = 0)
  (hgradedSign : ∀ A A' : Finset ι, A.card ≠ A'.card → ∀ v,
    componentAt Φ A' (P.sign (monomialAt Φ A v)) = 0)
  (hlow : ∀ T z, ∀ A A' : Finset ι, A'.card < A.card → (T ≠ ∅ ∨ A'.card + 1 < A.card) → ∀ v,
    componentAt Φ A' (P.diff T z (monomialAt Φ A v)) = 0)
  (hlead : ∀ z, ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v,
    componentAt Φ A' (P.diff ∅ z (monomialAt Φ A v)) =
      koszulCoeff (fun a => (thinRow ε (e a) : ThinPoint (m + 1) → ℂ)) z A A' • v)

/-- **The bottom of a factorisation split along the equations, on the row space**: the coefficient
of `θ^∅`. -/
def rowQuotient : MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ) :=
  bottomObj (S := thinSpace (m + 1)) (S' := rowSpace m) (j := rowThin) rowThin_smul (fun _ => comp_rowThin_mem)
    (row := fun a => thinRow ε (e a)) (fun a => rowThin_vanishes hε (e a)) hgraded hgradedSign
    hlow hlead

theorem rowQuotient_rep (h : EquivGroup Unit (m + 2) 1) (w : P.carrier) :
    (rowQuotient e hε hgraded hgradedSign hlow hlead).rep h (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.rep h w) :=
  bottomObj_rep (S := thinSpace (m + 1)) (S' := rowSpace m) (j := rowThin) rowThin_smul (fun _ => comp_rowThin_mem)
    (fun a => rowThin_vanishes hε (e a)) hgraded hgradedSign hlow hlead h w

theorem rowQuotient_sign (w : P.carrier) :
    (rowQuotient e hε hgraded hgradedSign hlow hlead).sign (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.sign w) :=
  bottomObj_sign (S := thinSpace (m + 1)) (S' := rowSpace m) (j := rowThin) rowThin_smul (fun _ => comp_rowThin_mem)
    (fun a => rowThin_vanishes hε (e a)) hgraded hgradedSign hlow hlead w

theorem rowQuotient_diff (T : Finset (Root (m + 2) 1)) (z : RowPoint m) (w : P.carrier) :
    (rowQuotient e hε hgraded hgradedSign hlow hlead).diff T z (componentAt Φ ∅ w) =
      componentAt Φ ∅ (P.diff T (rowThin z) w) :=
  bottomObj_diff (S := thinSpace (m + 1)) (S' := rowSpace m) (j := rowThin) rowThin_smul (fun _ => comp_rowThin_mem)
    (fun a => rowThin_vanishes hε (e a)) hgraded hgradedSign hlow hlead T z w

/-- **The homology is that of the bottom on the row space.** -/
theorem nonempty_homology_rowQuotient {κ : Type} [Fintype κ] [LinearOrder κ]
    (φ : (thinSpace (m + 1)).CoverFamily κ) (d : ScaledTorus (m + 2) 1 × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      ((rowQuotient e hε hgraded hgradedSign hlow hlead).cechModule
        (φ.along rowThin rowThin_smul (fun _ => comp_rowThin_mem))).Homology Finset.univ d) := by
  have hQ : IsKoszulQuotient (Q := rowQuotient e hε hgraded hgradedSign hlow hlead) rowThin Φ
      (fun a => thinRow ε (e a)) (componentAt Φ ∅) 1 0 :=
    isKoszulQuotient_bottomObj (S := thinSpace (m + 1)) (S' := rowSpace m) (j := rowThin)
      rowThin_smul (fun _ => comp_rowThin_mem) (fun a => rowThin_vanishes hε (e a)) hgraded
      hgradedSign hlow hlead fun _ => exists_comp_rowThin
  have h := IsKoszulQuotient.nonempty_homology (trivialSection (thinSpace (m + 1)))
    (isRelativePresentation_thinRows e hε) (fun _ => exists_rowThin_eq) hQ φ d
  rwa [show d * twistCharacter ((1 : EquivGroup Unit (m + 2) 1 →* ℂˣ).comp
      (torusIncl Unit (m + 2) 1)) 0 = d by ext ⟨s, u⟩; simp [twistCharacter_apply]] at h

end Bottom

end OblomkovRozansky.Markov
