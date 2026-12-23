/-
Generic tuples of cosets and their Ptolemy coordinates.
-/
import Canon.Lemmas.Ptolemy.ColumnFlags
import Canon.Ptolemy.Decoration

/-!
# Generic tuples of cosets

The Ptolemy coordinates of four cosets of `N` in `SL(n, ℂ)`. A generic pair has trivial
stabiliser; cosets with the same coordinates differ by a left translation; and every solution of
the Ptolemy relations on one simplex is realised.

Route: the source rebuilds a tuple from diamond coordinates; here the cosets are built column by
column, the coordinates with one more column being triangular in the new column.

## Main results

* `Ptolemy.cosetDet`: the coordinates of four cosets.
* `Ptolemy.eq_one_of_smul_eq`: the stabiliser of a generic pair is trivial.
* `Ptolemy.exists_smul_eq`: equal coordinates give a translation.
* `Ptolemy.exists_cosets`: existence on one simplex.
-/

noncomputable section

open Finset Matrix

namespace Ptolemy

variable {n : ℕ}

lemma mem_unipotentSubgroup_iff (a : SpecialLinearGroup (Fin n) ℂ) :
    a ∈ unipotentSubgroup n ↔ ∀ j (h : j < n) (r : Fin n), j ≤ r →
      (a : Matrix (Fin n) (Fin n) ℂ) r ⟨j, h⟩ = if (r : ℕ) = j then 1 else 0 := by
  constructor
  · rintro ⟨b, hb, rfl⟩ j h r hr
    split_ifs with hrj
    · obtain rfl : r = ⟨j, h⟩ := Fin.ext hrj
      exact congrFun hb ⟨j, h⟩
    · exact b.2 (show (⟨j, h⟩ : Fin n) < r from lt_of_le_of_ne hr (fun e => hrj (congrArg Fin.val e.symm)))
  · intro ha
    refine ⟨⟨a, fun r k (hrk : k < r) => ?_⟩, funext fun i => ?_, rfl⟩
    · exact (ha k k.2 r hrk.le).trans (if_neg (Fin.val_ne_of_ne hrk.ne'))
    · exact (ha i i.2 i le_rfl).trans (if_pos rfl)

/-- Two representatives have the same coset exactly when their columns differ by combinations of
the earlier ones. -/
lemma coset_eq_iff {g g' : SpecialLinearGroup (Fin n) ℂ} :
    (g : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = g' ↔
      ∀ j < n, colSeq (g' : Matrix (Fin n) (Fin n) ℂ) j -
          colSeq (g : Matrix (Fin n) (Fin n) ℂ) j ∈
        Submodule.span ℂ (colSeq (g : Matrix (Fin n) (Fin n) ℂ) '' Set.Iio j) := by
  have key : ∀ u : SpecialLinearGroup (Fin n) ℂ, ∀ j (h : j < n),
      colSeq ((g * u : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) j =
        ∑ l : Fin n, (u : Matrix (Fin n) (Fin n) ℂ) l ⟨j, h⟩ •
          colSeq (g : Matrix (Fin n) (Fin n) ℂ) l := by
    intro u j h
    ext r
    rw [SpecialLinearGroup.coe_mul, colSeq_apply _ h, mul_apply]
    simp [colSeq_apply, mul_comm]
  rw [QuotientGroup.eq, mem_unipotentSubgroup_iff]
  constructor
  · intro hu j h
    have := key (g⁻¹ * g') j h
    rw [mul_inv_cancel_left] at this
    rw [this, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (⟨j, h⟩ : Fin n)),
      hu j h _ le_rfl, if_pos rfl, one_smul, add_sub_cancel_left]
    refine sum_mem fun l hl => ?_
    rcases lt_or_ge (l : ℕ) j with hlj | hlj
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hlj, rfl⟩)
    · have hne : (l : ℕ) ≠ j := fun e => (Finset.mem_sdiff.1 hl).2
        (Finset.mem_singleton.2 (Fin.ext e))
      rw [hu j h l hlj, if_neg hne, zero_smul]
      exact zero_mem _
  · intro hg j h r hr
    set M : Matrix (Fin n) (Fin n) ℂ := ↑(g⁻¹ : SpecialLinearGroup (Fin n) ℂ)
    have hM : ∀ l (hl : l < n), M.mulVec (colSeq (g : Matrix (Fin n) (Fin n) ℂ) l) =
        Pi.single ⟨l, hl⟩ 1 := by
      intro l hl
      rw [← colSeq_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
      ext i
      simp [colSeq_apply _ hl, one_apply, Pi.single_apply]
    have hcol : ((g⁻¹ * g' : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r ⟨j, h⟩ =
        (M.mulVec (colSeq (g : Matrix (Fin n) (Fin n) ℂ) j) +
          M.mulVec (colSeq (g' : Matrix (Fin n) (Fin n) ℂ) j -
            colSeq (g : Matrix (Fin n) (Fin n) ℂ) j)) r := by
      rw [← mulVec_add, add_sub_cancel, ← colSeq_mul, ← SpecialLinearGroup.coe_mul,
        colSeq_apply _ h]
    have hle : Submodule.span ℂ (colSeq (g : Matrix (Fin n) (Fin n) ℂ) '' Set.Iio j) ≤
        LinearMap.ker ((LinearMap.proj r).comp M.mulVecLin) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      have hl' : l < j := hl
      simp [hM l (hl'.trans h), Fin.ext_iff, Nat.ne_of_gt (lt_of_lt_of_le hl' hr)]
    have h0 : M.mulVec (colSeq (g' : Matrix (Fin n) (Fin n) ℂ) j -
        colSeq (g : Matrix (Fin n) (Fin n) ℂ) j) r = 0 := LinearMap.mem_ker.1 (hle (hg j h))
    rw [hcol, Pi.add_apply, hM j h, h0]
    simp [Pi.single_apply, Fin.ext_iff]

/-- The columns of representatives of four cosets. -/
def cosetCols (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    Fin 4 → ℕ → Fin n → ℂ :=
  fun i => colSeq ((q i).out : SpecialLinearGroup (Fin n) ℂ)

/-- The Ptolemy coordinate of four cosets at a tuple with sum `n`. -/
def cosetDet (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) (t : Fin 4 → ℕ) :
    ℂ :=
  blockDet (cosetCols q) t

variable {q q' : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} {t : Fin 4 → ℕ}

/-- Any representatives compute the coordinate. -/
lemma cosetDet_eq {A : Fin 4 → SpecialLinearGroup (Fin n) ℂ}
    (hA : ∀ i, t i ≠ 0 → (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = q i)
    (ht : ∑ i, t i = n) :
    blockDet (fun i => colSeq (A i : Matrix (Fin n) (Fin n) ℂ)) t = cosetDet q t := by
  refine blockDet_eq_of_sub_mem_span ht fun i j hj => ?_
  have hle : t i ≤ n := ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact coset_eq_iff.1 ((QuotientGroup.out_eq' (q i)).trans (hA i (by omega)).symm) j (by omega)

lemma cosetDet_smul (a : SpecialLinearGroup (Fin n) ℂ)
    (ht : ∑ i, t i = n) : cosetDet (fun i => a • q i) t = cosetDet q t := by
  rw [← cosetDet_eq (A := fun i => a * (q i).out) (fun i _ => ?_) ht]
  · have e : (fun i => colSeq ((a * (q i).out : SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)) =
        fun i j => (a : Matrix (Fin n) (Fin n) ℂ).mulVec (cosetCols q i j) := by
      funext i j
      rw [SpecialLinearGroup.coe_mul, colSeq_mul]
      rfl
    rw [e, blockDet_map _ _ ht, SpecialLinearGroup.det_coe, one_mul]
    rfl
  · show a • (((q i).out : SpecialLinearGroup (Fin n) ℂ) :
      SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = a • q i
    rw [QuotientGroup.out_eq']

/-- Relabelling by a permutation increasing on the support. -/
lemma cosetDet_comp_perm (φ : Equiv.Perm (Fin 4)) {p : Fin 4 → ℕ} (hp : ∀ i, p (φ i) = t i)
    (hφ : ∀ i l, t i ≠ 0 → t l ≠ 0 → i < l → φ i < φ l) (hq : ∀ i, t i ≠ 0 → q' (φ i) = q i)
    (ht : ∑ i, t i = n) : cosetDet q' p = cosetDet q t :=
  blockDet_comp_perm φ hp hφ (fun i j hj => by simp only [cosetCols, hq i (by omega)]) ht

/-- The first `a`, `b` and `m` columns at three labels, in increasing order. -/
lemma tripleDet_cosetCols {i j k : Fin 4} (hij : i < j) (hjk : j < k) {a b m : ℕ}
    (h : a + b + m = n) :
    tripleDet (cosetCols q i) (cosetCols q j) (cosetCols q k) a b m =
      cosetDet q (Pi.single i a + Pi.single j b + Pi.single k m) := by
  obtain ⟨φ, h0, h1, h2⟩ : ∃ φ : Equiv.Perm (Fin 4), φ 0 = i ∧ φ 1 = j ∧ φ 2 = k := by
    revert i j k; decide
  refine (blockDet_comp_perm φ (fun l => ?_) (fun l l' hl hl' hll' => ?_) (fun l x hx => ?_)
    (by simpa [Fin.sum_univ_four] using h)).symm
  · have e : ∀ l, l ≠ 0 → φ l ≠ i := fun l hl e => hl (φ.injective (e.trans h0.symm))
    have e' : ∀ l, l ≠ 1 → φ l ≠ j := fun l hl e => hl (φ.injective (e.trans h1.symm))
    have e'' : ∀ l, l ≠ 2 → φ l ≠ k := fun l hl e => hl (φ.injective (e.trans h2.symm))
    fin_cases l <;>
      simp [h0, h1, h2, hij.ne, hij.ne', hjk.ne, hjk.ne', (hij.trans hjk).ne,
        (hij.trans hjk).ne', e, e', e'']
  · fin_cases l <;> fin_cases l' <;> simp_all
    exact hij.trans hjk
  · fin_cases l <;> simp_all

/-- The first `a` and `b` columns at two labels, whatever the third sequence. -/
lemma tripleDet_cosetCols_pair {i j : Fin 4} (hij : i < j) (C : ℕ → Fin n → ℂ) {a b : ℕ}
    (h : a + b = n) :
    tripleDet (cosetCols q i) (cosetCols q j) C a b 0 =
      cosetDet q (Pi.single i a + Pi.single j b) := by
  obtain ⟨φ, h0, h1⟩ : ∃ φ : Equiv.Perm (Fin 4), φ 0 = i ∧ φ 1 = j := by
    revert i j; decide
  refine (blockDet_comp_perm φ (fun l => ?_) (fun l l' hl hl' hll' => ?_) (fun l x hx => ?_)
    (by simpa [Fin.sum_univ_four] using h)).symm
  · have e : ∀ l, l ≠ 0 → φ l ≠ i := fun l hl e => hl (φ.injective (e.trans h0.symm))
    have e' : ∀ l, l ≠ 1 → φ l ≠ j := fun l hl e => hl (φ.injective (e.trans h1.symm))
    fin_cases l <;> simp [h0, h1, hij.ne, hij.ne', e, e']
  · fin_cases l <;> fin_cases l' <;> simp_all
  · fin_cases l <;> simp_all

/-- Only the identity fixes a generic pair of cosets. -/
theorem eq_one_of_smul_eq {i j : Fin 4} (hij : i < j)
    (hgen : ∀ a b, a + b = n → cosetDet q (Pi.single i a + Pi.single j b) ≠ 0)
    {g : SpecialLinearGroup (Fin n) ℂ} (hi : g • q i = q i) (hj : g • q j = q j) : g = 1 := by
  have low : ∀ l, g • q l = q l → ∀ k < n,
      ((g : Matrix (Fin n) (Fin n) ℂ) - 1).mulVecLin (cosetCols q l k) ∈
        Submodule.span ℂ (cosetCols q l '' Set.Iio k) := by
    intro l hl k hk
    have : (((q l).out : SpecialLinearGroup (Fin n) ℂ) :
        SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) =
          ((g * (q l).out : SpecialLinearGroup (Fin n) ℂ) :
            SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) := by
      show _ = g • (((q l).out : SpecialLinearGroup (Fin n) ℂ) :
        SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
      rw [QuotientGroup.out_eq', hl]
    have := coset_eq_iff.1 this k hk
    rw [SpecialLinearGroup.coe_mul, colSeq_mul] at this
    simpa [cosetCols, sub_mulVec] using this
  have h0 := eq_zero_of_lowering (cosetCols q i) (cosetCols q j) 0
    (fun a b h => tripleDet_cosetCols_pair hij 0 h ▸ hgen a b h) _ (low i hi) (low j hj)
  apply Subtype.ext
  refine sub_eq_zero.1 (Matrix.ext_iff_mulVec.2 fun v => ?_)
  rw [zero_mulVec]
  exact LinearMap.congr_fun h0 v

/-- Two generic pairs with the same coordinates differ by a translation. -/
theorem exists_smul_pair {i j : Fin 4} (hij : i < j)
    (hgen : ∀ a b, a + b = n → cosetDet q (Pi.single i a + Pi.single j b) ≠ 0)
    (heq : ∀ a b, a + b = n → cosetDet q' (Pi.single i a + Pi.single j b) =
      cosetDet q (Pi.single i a + Pi.single j b)) :
    ∃ g : SpecialLinearGroup (Fin n) ℂ, g • q i = q' i ∧ g • q j = q' j := by
  obtain ⟨P, hPi, hPj⟩ := exists_matrix_pair (cosetCols q i) (cosetCols q j) 0
    (A' := cosetCols q' i) (B' := cosetCols q' j)
    (fun a b h => tripleDet_cosetCols_pair hij 0 h ▸ hgen a b h)
    (fun a b h => by rw [tripleDet_cosetCols_pair hij 0 h, tripleDet_cosetCols_pair hij 0 h,
      heq a b h])
  have hdet : P.det = 1 := by
    have := seqDet_eq_of_sub_mem_span (U := cosetCols q' i)
      (V := fun k => P.mulVec (cosetCols q i k)) hPi
    rw [seqDet_map] at this
    simpa [cosetCols, seqDet_colSeq] using this
  let G : SpecialLinearGroup (Fin n) ℂ := ⟨P, hdet⟩
  refine ⟨G, ?_, ?_⟩
  all_goals
    rw [← QuotientGroup.out_eq' (q _), ← QuotientGroup.out_eq' (q' _)]
    refine ((coset_eq_iff (g := (q' _).out) (g' := G * (q _).out)).2 fun k hk => ?_).symm
    rw [show ((G * (q _).out : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      P * ((q _).out : SpecialLinearGroup (Fin n) ℂ) from rfl, colSeq_mul]
  · exact hPi k hk
  · exact hPj k hk

/-- A third coset is determined by two and the coordinates of their face. -/
theorem eq_of_cosetDet_eq {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hgen : ∀ a b m, a + b + m = n →
      cosetDet q (Pi.single i a + Pi.single j b + Pi.single k m) ≠ 0)
    (heq : ∀ a b m, a + b + m = n →
      cosetDet q' (Pi.single i a + Pi.single j b + Pi.single k m) =
        cosetDet q (Pi.single i a + Pi.single j b + Pi.single k m))
    (hi : q' i = q i) (hj : q' j = q j) : q' k = q k := by
  rw [← QuotientGroup.out_eq' (q k), ← QuotientGroup.out_eq' (q' k)]
  refine (coset_eq_iff.2 fun l hl => ?_).symm
  refine sub_mem_span_of_tripleDet_eq (cosetCols q i) (cosetCols q j) (cosetCols q k)
    (C' := cosetCols q' k) (fun a b m h => tripleDet_cosetCols hij hjk h ▸ hgen a b m h)
    (fun a b m h => ?_) l hl
  have e : tripleDet (cosetCols q i) (cosetCols q j) (cosetCols q' k) a b m =
      tripleDet (cosetCols q' i) (cosetCols q' j) (cosetCols q' k) a b m := by
    simp only [cosetCols, hi, hj]
  rw [e, tripleDet_cosetCols hij hjk h, tripleDet_cosetCols hij hjk h, heq a b m h]

/-- Cosets on a face with the same nonzero coordinates differ by a translation. -/
theorem exists_smul_face {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hgen : ∀ a b m, a + b + m = n →
      cosetDet q (Pi.single i a + Pi.single j b + Pi.single k m) ≠ 0)
    (heq : ∀ a b m, a + b + m = n →
      cosetDet q' (Pi.single i a + Pi.single j b + Pi.single k m) =
        cosetDet q (Pi.single i a + Pi.single j b + Pi.single k m)) :
    ∃ g : SpecialLinearGroup (Fin n) ℂ, g • q i = q' i ∧ g • q j = q' j ∧ g • q k = q' k := by
  obtain ⟨g, hi, hj⟩ := exists_smul_pair (q := q) (q' := q') hij
    (fun a b h => by simpa using hgen a b 0 (by omega))
    (fun a b h => by simpa using heq a b 0 (by omega))
  have ht : ∀ {a b m}, a + b + m = n →
      ∑ l, (Pi.single i a + Pi.single j b + Pi.single k m : Fin 4 → ℕ) l = n := by
    intro a b m h
    simpa [Finset.sum_add_distrib] using h
  refine ⟨g, hi, hj, (eq_of_cosetDet_eq (q := fun l => g • q l) (q' := q') hij hjk
    (fun a b m h => ?_) (fun a b m h => ?_) hi.symm hj.symm).symm⟩
  · rw [cosetDet_smul g (ht h)]; exact hgen a b m h
  · rw [cosetDet_smul g (ht h)]; exact heq a b m h

/-- Equal nonzero coordinates on a simplex give a translation. -/
theorem exists_smul_eq (hgen : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q t ≠ 0)
    (heq : ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q' t = cosetDet q t) :
    ∃ g : SpecialLinearGroup (Fin n) ℂ, ∀ i, g • q i = q' i := by
  have hs : ∀ {i j k : Fin 4} {a b m}, a + b + m = n →
      ∑ l, (Pi.single i a + Pi.single j b + Pi.single k m : Fin 4 → ℕ) l = n := by
    intro i j k a b m h
    simpa [Finset.sum_add_distrib] using h
  obtain ⟨g, g0, g1, g2⟩ := exists_smul_face (q := q) (q' := q') (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (fun a b m h => hgen _ (hs h)) (fun a b m h => heq _ (hs h))
  obtain ⟨g', g0', g1', g3⟩ := exists_smul_face (q := q) (q' := q') (i := 0) (j := 1) (k := 3)
    (by decide) (by decide) (fun a b m h => hgen _ (hs h)) (fun a b m h => heq _ (hs h))
  have : g⁻¹ * g' = 1 := eq_one_of_smul_eq (q := q) (i := 0) (j := 1) (by decide)
    (fun a b h => hgen _ (by simpa [Finset.sum_add_distrib] using h))
    (by rw [mul_smul, g0', inv_smul_eq_iff, g0]) (by rw [mul_smul, g1', inv_smul_eq_iff, g1])
  obtain rfl := inv_mul_eq_one.1 this
  exact ⟨g, fun i => by fin_cases i <;> assumption⟩

/-- The coordinates satisfy the Ptolemy relation. -/
theorem cosetDet_ptolemy {α : Fin 4 → ℕ} (hα : ∑ l, α l + 2 = n)
    (h : cosetDet q (α + Pi.single 0 1 + Pi.single 1 1) ≠ 0) :
    cosetDet q (α + Pi.single 0 1 + Pi.single 3 1) *
          cosetDet q (α + Pi.single 1 1 + Pi.single 2 1) +
        cosetDet q (α + Pi.single 0 1 + Pi.single 1 1) *
          cosetDet q (α + Pi.single 2 1 + Pi.single 3 1) =
      cosetDet q (α + Pi.single 0 1 + Pi.single 2 1) *
        cosetDet q (α + Pi.single 1 1 + Pi.single 3 1) :=
  blockDet_ptolemy _ hα h

lemma cosetDet_single (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    (i : Fin 4) : cosetDet q (Pi.single i n) = 1 := by
  rw [← SpecialLinearGroup.det_coe (q i).out, ← seqDet_colSeq]
  refine seqDet_congr fun k hk => ?_
  have := blockCol_start_add (cosetCols q) (t := Pi.single i n) (i := i) (j := k) (by simpa using hk)
  rw [show blockStart (Pi.single i n) i = 0 by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : l = i <;> simp [h], zero_add] at this
  exact this

/-- Nonzero numbers at the tuples of sum `n`, `1` at the vertices and satisfying the relations,
are the coordinates of four cosets. -/
theorem exists_cosets (c : (Fin 4 → ℕ) → ℂ) (hc : ∀ t, ∑ i, t i = n → c t ≠ 0)
    (hvert : ∀ i, c (Pi.single i n) = 1)
    (hrel : ∀ α : Fin 4 → ℕ, ∑ l, α l + 2 = n →
      c (α + Pi.single 0 1 + Pi.single 3 1) * c (α + Pi.single 1 1 + Pi.single 2 1) +
          c (α + Pi.single 0 1 + Pi.single 1 1) * c (α + Pi.single 2 1 + Pi.single 3 1) =
        c (α + Pi.single 0 1 + Pi.single 2 1) * c (α + Pi.single 1 1 + Pi.single 3 1)) :
    ∃ q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      ∀ t, ∑ i, t i = n → cosetDet q t = c t := by
  have hsum : ∀ {a b m d}, a + b + m + d = n → ∑ i, (![a, b, m, d] : Fin 4 → ℕ) i = n :=
    fun h => by simpa [Fin.sum_univ_four] using h
  have hv : ∀ v : Fin 4 → ℕ, ∀ i, v = Pi.single i n → c v = 1 := fun v i h => h ▸ hvert i
  have v0 := hv ![n, 0, 0, 0] 0 (by funext l; fin_cases l <;> simp)
  have v1 := hv ![0, n, 0, 0] 1 (by funext l; fin_cases l <;> simp)
  have v2 := hv ![0, 0, n, 0] 2 (by funext l; fin_cases l <;> simp)
  have v3 := hv ![0, 0, 0, n] 3 (by funext l; fin_cases l <;> simp)
  set A : ℕ → Fin n → ℂ := colSeq 1 with hA
  obtain ⟨B, hB⟩ := exists_pair A (fun b => c ![n - b, b, 0, 0])
    (fun b hb => hc _ (hsum (by omega))) (by rw [hA, seqDet_colSeq, det_one, Nat.sub_zero, v0])
  have hB' : ∀ a b, a + b = n → tripleDet A B 0 a b 0 = c ![a, b, 0, 0] := fun a b h => by
    rw [hB a b h, show n - b = a by omega]
  obtain ⟨C, hC⟩ := exists_triple A B (fun a b m => c ![a, b, m, 0])
    (fun a b m h => hc _ (hsum (by omega))) hB'
  obtain ⟨D, hD⟩ := exists_triple A B (fun a b m => c ![a, b, 0, m])
    (fun a b m h => hc _ (hsum (by omega))) hB'
  let mk : ∀ U : ℕ → Fin n → ℂ, seqDet U = 1 → SpecialLinearGroup (Fin n) ℂ := fun U hU =>
    ⟨Matrix.of fun r (k : Fin n) => U k r, hU⟩
  have hmk : ∀ U hU, ∀ j < n, colSeq (mk U hU : Matrix (Fin n) (Fin n) ℂ) j = U j := by
    intro U hU j hj
    ext r
    rw [colSeq_apply _ hj]
    rfl
  let g : Fin 4 → SpecialLinearGroup (Fin n) ℂ :=
    ![1, mk B (by rw [← tripleDet_all_middle A B 0, hB' 0 n (zero_add n), v1]),
      mk C (by rw [← tripleDet_all_right A B C, hC 0 0 n (by omega), v2]),
      mk D (by rw [← tripleDet_all_right A B D, hD 0 0 n (by omega), v3])]
  refine ⟨fun i => g i, fun t ht => ?_⟩
  rw [← cosetDet_eq (A := g) (fun _ _ => rfl) ht]
  suffices H : ∀ s (t : Fin 4 → ℕ), ∑ i, t i = n → t 2 + t 3 = s →
      blockDet ![A, B, C, D] t = c t by
    refine Eq.trans (blockDet_congr ht fun i j hj => ?_) (H _ t ht rfl)
    have hle : t i ≤ n := ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    fin_cases i
    · simp [g, hA]
    all_goals exact hmk _ _ j (lt_of_lt_of_le hj hle)
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro t ht hs
    have ht4 : t 0 + t 1 + t 2 + t 3 = n := by rwa [Fin.sum_univ_four] at ht
    by_cases h3 : t 3 = 0
    · rw [show t = ![t 0, t 1, t 2, 0] by funext i; fin_cases i <;> simp [h3],
        ← hC (t 0) (t 1) (t 2) (by omega)]
      refine blockDet_congr (by simpa [Fin.sum_univ_four] using (by omega : t 0 + t 1 + t 2 = n))
        fun i j hj => ?_
      fin_cases i <;> simp_all
    by_cases h2 : t 2 = 0
    · rw [show t = ![t 0, t 1, 0, t 3] by funext i; fin_cases i <;> simp [h2],
        ← hD (t 0) (t 1) (t 3) (by omega)]
      refine blockDet_comp_perm (Equiv.swap 2 3) ?_ ?_ ?_
        (by simpa [Fin.sum_univ_four] using (by omega : t 0 + t 1 + t 3 = n))
      · intro i; fin_cases i <;> simp [Equiv.swap_apply_def]
      · intro i l hi hl hil
        fin_cases i <;> fin_cases l <;> simp_all [Equiv.swap_apply_def]
      · intro i j hj
        fin_cases i <;> simp_all [Equiv.swap_apply_def]
    set α : Fin 4 → ℕ := ![t 0, t 1, t 2 - 1, t 3 - 1] with hα
    have hαsum : ∑ l, α l + 2 = n := by simp [hα, Fin.sum_univ_four]; omega
    have et : t = α + Pi.single 2 1 + Pi.single 3 1 := by
      funext l
      simp only [hα, Pi.add_apply, Pi.single_apply]
      fin_cases l <;> simp <;> omega
    have hlow : ∀ i j : Fin 4, i ≠ j →
        (if i = 2 then 1 else 0) + (if i = 3 then 1 else 0) + (if j = 2 then 1 else 0) +
          (if j = 3 then 1 else 0) < 2 →
        blockDet ![A, B, C, D] (α + Pi.single i 1 + Pi.single j 1) =
          c (α + Pi.single i 1 + Pi.single j 1) := by
      intro i j _ hlt
      refine ih _ ?_ _ ?_ rfl
      · simp only [Pi.add_apply, Pi.single_apply, hα, Matrix.cons_val, eq_comm (a := (2 : Fin 4)),
          eq_comm (a := (3 : Fin 4))]
        omega
      · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
          if_true]
        omega
    have h01 := hlow 0 1 (by decide) (by simp)
    have hne : c (α + Pi.single 0 1 + Pi.single 1 1) ≠ 0 := hc _ (by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        if_true]
      omega)
    have hP := blockDet_ptolemy ![A, B, C, D] hαsum (h01 ▸ hne)
    rw [hlow 0 3 (by decide) (by simp), hlow 1 2 (by decide) (by simp), h01,
      hlow 0 2 (by decide) (by simp), hlow 1 3 (by decide) (by simp), ← hrel α hαsum] at hP
    rw [et]
    exact mul_left_cancel₀ hne (add_left_cancel hP)

/-- The determinant in the definition of the coordinates. -/
lemma det_columnsMatrix (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) (ht : ∑ i, t i = n) :
    (columnsMatrix A t ht).det = blockDet (fun i => colSeq (A i)) t := by
  rw [blockDet, seqDet]
  congr 1
  ext r k
  have hk : (k : ℕ) = blockStart t (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).1 +
      (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).2 := by
    conv_lhs => rw [show (k : ℕ) = (Fin.cast ht.symm k : ℕ) from rfl,
      ← finSigmaFinEquiv.apply_symm_apply (Fin.cast ht.symm k), finSigmaFinEquiv_apply]
    congr 1
    generalize (finSigmaFinEquiv.symm (Fin.cast ht.symm k)).1 = i
    obtain ⟨h0, h1, h2, h3⟩ := blockStart_values t
    fin_cases i <;> simp [Fin.sum_univ_three, h0, h1, h2, h3]
  have hle : ∀ i, t i ≤ n := fun i =>
    le_of_le_of_eq (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht
  rw [of_apply, hk, blockCol_start_add _ (Fin.is_lt _),
    colSeq_apply _ (lt_of_lt_of_le (Fin.is_lt _) (hle _))]
  rfl

end Ptolemy

end
