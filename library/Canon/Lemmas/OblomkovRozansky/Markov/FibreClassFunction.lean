/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ChartWeight
import Canon.Lemmas.OblomkovRozansky.Markov.FibreClass
import Canon.Lemmas.OblomkovRozansky.Markov.RowWeights

/-!
# The class of the fibres as a function on the row space

At every point the numerator of the class of `n + 2` members is their determinant against any
duals of the translations, or zero.  So it satisfies the relation of Cramer, changes by a character
of `B` times the factors of its members, and is invariant under the roots.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.classFn`: the numerators as invariant functions on the row space.
* `OblomkovRozansky.Markov.classWeight`: their character, apart from the members.

## Main results

* `OblomkovRozansky.Markov.sum_classFn`: the cocycle relation.
* `OblomkovRozansky.Markov.classFn_smul`: the semi-invariance.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor evalAt)

variable {n : ℕ}

/-- The forms of a member at a point of rank `n + 1`. -/
abbrev pointForm (b : RestrictedPoint (n + 1)) (W : Fin (n + 2) → List (Fin 2)) :
    RowIndex n → ℂ :=
  fun o => baseEval n b (chartForm W o)

/-- The translations at a point of rank `n + 1`. -/
abbrev pointTranslation (b : RestrictedPoint (n + 1)) : Fin (n + 1) → RowIndex n → ℂ :=
  mappedTranslation (baseEval n b).toRingHom

theorem suffixClosed_tail (w : ChartIndex (n + 2)) :
    IsSuffixClosed (ofLex w.1 ∘ Fin.succ) := by
  obtain ⟨w', a, j, hw⟩ := exists_chart_eq_cons w
  rw [hw, show (Fin.cons (a :: ofLex w'.1 j) (ofLex w'.1) : Fin (n + 2) → List (Fin 2)) ∘
    Fin.succ = ofLex w'.1 from funext fun i => Fin.cons_succ _ _ i]
  exact isSuffixClosed_of_mem_chartWords w'.2

theorem pointForm_eq_zero {b : RestrictedPoint (n + 1)} {W : Fin (n + 2) → List (Fin 2)}
    (h : baseEval n b (lowerMinors W) = 0) : pointForm b W = 0 := by
  funext o
  rw [pointForm, chartForm, Pi.smul_apply, smul_eq_mul, map_mul, h, zero_mul]
  rfl

/-- **At a point the numerator is the determinant against any duals of the translations.** -/
theorem baseEval_classNumerator (b : RestrictedPoint (n + 1))
    (g : Fin (n + 2) → ChartIndex (n + 2)) {ψ : Fin (n + 1) → RowIndex n → ℂ}
    (hψ : IsDualFamily (pointTranslation b) ψ) :
    baseEval n b (classNumerator fun i => ofLex (g i).1) =
      formDet (rowIndexEquiv n) (fun i => pointForm b (ofLex (g i).1)) ψ := by
  by_cases h : baseEval n b (lowerMinors (ofLex (g 0).1)) = 0
  · rw [classNumerator, map_mul, h, zero_mul, formDet]
    refine (Matrix.det_eq_zero_of_row_eq_zero ((rowIndexEquiv n).symm (.inl 0)) fun o => ?_).symm
    rw [Matrix.of_apply, Equiv.apply_symm_apply, Sum.elim_inl, pointForm_eq_zero h, Pi.zero_apply]
  · exact map_classNumerator_eq (φ := (baseEval n b).toRingHom) (fun i => ofLex (g i).1)
      (isUnit_iff_ne_zero.2 h) (suffixClosed_tail (g 0)) hψ

/-- Where a member does not vanish identically in the free entries the translations have duals and
a frame of homogeneous coordinates. -/
theorem exists_pointFrame {b : RestrictedPoint (n + 1)} (w : ChartIndex (n + 2))
    (h : baseEval n b (lowerMinors (ofLex w.1)) ≠ 0) :
    ∃ (z : Fin (n + 2) → RowIndex n → ℂ) (ψ : Fin (n + 1) → RowIndex n → ℂ),
      (∀ i j, z i ⬝ᵥ pointTranslation b j = 0) ∧ IsDualFamily (pointTranslation b) ψ ∧
      IsUnit (formDet (rowIndexEquiv n) z ψ) := by
  classical
  set φ := (baseEval n b).toRingHom
  have hw : IsChartRing φ (ofLex w.1 ∘ Fin.succ) :=
    isUnit_det_of_cornerMinors (by
      rw [cornerMinors_wordMatrix_map]
      exact isUnit_iff_ne_zero.2 h)
  obtain ⟨e, he⟩ := exists_frame hw (suffixClosed_tail w)
  exact ⟨_, _, fun i j => chartCoordinate_dotProduct hw _ _ j,
    isDualFamily_chartCoordinate hw _, he⟩

/-- The relation of Cramer at a point. -/
theorem sum_classNumerator_smul (b : RestrictedPoint (n + 1))
    (g : Fin (n + 2 + 1) → ChartIndex (n + 2)) :
    ∑ i, ((-1 : ℂ) ^ i.val * baseEval n b (classNumerator fun k => ofLex (g (i.succAbove k)).1)) •
      pointForm b (ofLex (g i).1) = 0 := by
  by_cases h : ∃ i, baseEval n b (lowerMinors (ofLex (g i).1)) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨z, ψ, hz, hψ, hu⟩ := exists_pointFrame (g i₀) hi₀
    simp only [fun i : Fin (n + 2 + 1) => baseEval_classNumerator b (fun k => g (i.succAbove k)) hψ]
    exact sum_formDet_smul hz hψ hu (g := fun i => pointForm b (ofLex (g i).1))
      (fun i j => comp_chartForm_dotProduct _ j) hψ
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [pointForm_eq_zero (not_not.1 fun hne => h ⟨i, hne⟩), smul_zero]

/-- The value of a member at a point of the row space. -/
theorem rowCover_fn_apply (w : ChartIndex (n + 2)) (z : RowPoint n) :
    ((rowCover n).fn w).1 z = pointForm z.drop (ofLex w.1) ⬝ᵥ z.entries := by
  rw [rowPolynomial_chartForm, rowPolynomial_apply, eval₂_sum]
  simp [dotProduct, pointForm, baseEval]

/-! ### Semi-invariance -/

variable (h : EquivGroup Unit (n + 2) 1)

/-- The corner of an element of `B`. -/
abbrev cornerEntry : ℂ :=
  (matrixPart h).val 0 0

/-- The lower block of the inverse of an element of `B`. -/
abbrev inverseBlock : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ((matrixPart h)⁻¹).val.submatrix Fin.succ Fin.succ

/-- The linear part of the action on the free entries. -/
def rowLinear : Matrix (RowIndex n) (RowIndex n) ℂ :=
  Matrix.of fun o o' => o.elim (o'.elim ((h.2.2.1 : ℂ) * cornerEntry h) fun _ => 0) fun p =>
    o'.elim 0 fun p' =>
      if p'.1 = p.1 then pairFactor h p.1 * cornerEntry h * inverseBlock h p'.2 p.2 else 0

theorem rowLinear_mulVec_none (x : RowIndex n → ℂ) :
    (rowLinear h *ᵥ x) none = (h.2.2.1 : ℂ) * cornerEntry h * x none := by
  simp [rowLinear, mulVec, dotProduct, Fintype.sum_option]

theorem rowLinear_mulVec_some (x : RowIndex n → ℂ) (a : Fin 2) (l : Fin (n + 1)) :
    (rowLinear h *ᵥ x) (some (a, l)) =
      pairFactor h a * cornerEntry h * ((fun k => x (some (a, k))) ᵥ* inverseBlock h) l := by
  simp [rowLinear, mulVec, vecMul, dotProduct, Fintype.sum_option, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_ite_eq', mul_comm, mul_assoc, mul_left_comm]

/-- The free entries move affinely. -/
theorem entries_smul_sub {z z' : RowPoint n} (hz : z.drop = z'.drop) :
    (h • z).entries - (h • z').entries = rowLinear h *ᵥ (z.entries - z'.entries) := by
  have hpair : ∀ (a : Fin 2) (i : Fin (n + 1)) (k : Fin (n + 2)),
      z.1.1.pair a i.succ k = z'.1.1.pair a i.succ k := fun a i k => by
    induction k using Fin.cases with
    | zero =>
      fin_cases a
      · exact (z.1.1.upper (Fin.succ_pos i)).trans (z'.1.1.upper (Fin.succ_pos i)).symm
      · exact (z.1.1.strictlyUpper (Fin.zero_le _)).trans
          (z'.1.1.strictlyUpper (Fin.zero_le _)).symm
    | succ k =>
      have := congrArg (fun b : RestrictedPoint (n + 1) => b.triple.pair a i k) hz
      fin_cases a <;> exact this
  have hv : ∀ i : Fin (n + 1), z.1.1.v i.succ = z'.1.1.v i.succ := fun i =>
    congrArg (fun b : RestrictedPoint (n + 1) => b.triple.v i) hz
  have h00 : ∀ a : Fin 2, z.1.1.pair a 0 0 = z'.1.1.pair a 0 0 := fun a => by
    fin_cases a
    · have := congrArg (fun b : RestrictedPoint (n + 1) => b.triple.X 0 0) hz
      exact z.1.2.trans (this.trans z'.1.2.symm)
    · exact (z.1.1.strictlyUpper le_rfl).trans (z'.1.1.strictlyUpper le_rfl).symm
  funext o
  rcases o with _ | ⟨a, l⟩
  · rw [rowLinear_mulVec_none, Pi.sub_apply]
    show (h • z.1.1).v 0 - (h • z'.1.1).v 0 = _
    rw [FreeTriple.v_smul, FreeTriple.v_smul]
    simp [mulVec, dotProduct, Fin.sum_univ_succ, hv, RowPoint.entries]
    ring
  · rw [rowLinear_mulVec_some, Pi.sub_apply]
    show (h • z.1.1).pair a 0 l.succ - (h • z'.1.1).pair a 0 l.succ = _
    rw [FreeTriple.pair_smul, FreeTriple.pair_smul]
    simp only [Matrix.smul_apply, conj, Matrix.mul_apply, Fin.sum_univ_succ, hpair, h00, vecMul,
      dotProduct, Matrix.submatrix_apply, Pi.sub_apply, smul_eq_mul, RowPoint.entries,
      Option.elim_some, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, add_mul, mul_add,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [cornerEntry, mul_assoc]
    ring

/-- The combination of the translations after the action. -/
def translationChange : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  cornerEntry h • inverseBlock h

/-- **The action carries the translations to combinations of the translations.** -/
theorem rowLinear_translationVector (b : RestrictedPoint (n + 1)) (j : Fin (n + 1)) :
    rowLinear h *ᵥ pointTranslation b j =
      ∑ k, translationChange h j k • pointTranslation (dropHom Unit (n + 1) 1 h • b) k := by
  set b' := dropHom Unit (n + 1) 1 h • b
  set M := matrixPart h
  have hB : ∀ i : Fin (n + 1), M.val i.succ 0 = 0 := fun i => (h.2.1 0).2 (Fin.succ_pos i)
  have hblock : inverseBlock h * M.val.submatrix Fin.succ Fin.succ = 1 := by
    rw [inverseBlock, ← submatrix_succ_mul (inv_succ_zero hB), Units.inv_mul,
      submatrix_one _ (Fin.succ_injective _)]
  have hv : b'.triple.v = (h.2.2.1 : ℂ) • M.val.submatrix Fin.succ Fin.succ *ᵥ b.triple.v := rfl
  have hZ : ∀ a, b'.triple.pair a = pairFactor h a • (M.val.submatrix Fin.succ Fin.succ *
      b.triple.pair a * inverseBlock h) := fun a => by fin_cases a <;> rfl
  have hz : ∀ a, cornerPair b' a = pairFactor h a * cornerPair b a := fun a => by
    fin_cases a
    · show b'.triple.pair 0 0 0 = _
      rw [hZ]
      show pairFactor h 0 * conj (matrixPart (dropHom Unit (n + 1) 1 h)) b.triple.pair 0 0 0 = _
      rw [conj_apply_self (FreeTriple.blockTriangular_matrixPart _) b.triple.blockTriangular_pair]
      rfl
    · simp [cornerPair]
  set u' : Fin (n + 1) → ℂ := fun k => translationChange h j k with hu'
  have hu : u' = cornerEntry h • (Pi.single j 1 ᵥ* inverseBlock h) := by
    funext k
    simp [hu', translationChange]
  have hsum : (∑ k, translationChange h j k • pointTranslation b' k) =
      rowEquiv.symm (translate b'.triple.pair b'.triple.v (cornerPair b') u' 0) := by
    funext o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    show ∑ k, translationChange h j k * baseEval n b' (translationVector k o) = _
    simp only [baseEval_translationVector]
    rcases o with _ | ⟨a, i⟩ <;>
      simp [translate, hu', dotProduct, vecMul, Finset.sum_sub_distrib, mul_sub, Pi.single_apply,
        Finset.sum_ite_eq, mul_comm]
  rw [hsum, show pointTranslation b j =
    rowEquiv.symm (translate b.triple.pair b.triple.v (cornerPair b) (Pi.single j 1) 0) from
    funext fun o => baseEval_translationVector b j o]
  funext o
  rcases o with _ | ⟨a, l⟩
  · rw [rowLinear_mulVec_none]
    simp only [translate, hu, hv, dotProduct_smul, smul_dotProduct, ← dotProduct_mulVec,
      mulVec_mulVec, hblock, one_mulVec, rowEquiv_symm_apply, Option.elim_none, Prod.fst_zero,
      zero_add, smul_eq_mul]
    ring
  · rw [rowLinear_mulVec_some]
    simp only [translate, hu, hZ, hz, rowEquiv_symm_apply, Option.elim_some, Prod.snd_zero,
      Pi.zero_apply, zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul_smul, smul_vecMul,
      vecMul_vecMul, ← Matrix.mul_assoc, hblock, Matrix.one_mul]
    rw [show (fun k => (Pi.single j 1 ᵥ* b.triple.pair a) k -
        cornerPair b a * (Pi.single j (1 : ℂ) : Fin (n + 1) → ℂ) k) =
      Pi.single j 1 ᵥ* b.triple.pair a - cornerPair b a • Pi.single j 1 from rfl, sub_vecMul,
      smul_vecMul, vecMul_vecMul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The members change by their weights. -/
theorem pointForm_vecMul (w : ChartIndex (n + 2)) (b : RestrictedPoint (n + 1)) :
    pointForm (dropHom Unit (n + 1) 1 h • b) (ofLex w.1) ᵥ* rowLinear h =
      chartWeight (ofLex w.1) h • pointForm b (ofLex w.1) := by
  have hfn : ∀ z : RowPoint n, ((rowCover n).fn w).1 (h • z) =
      chartWeight (ofLex w.1) h * ((rowCover n).fn w).1 z := fun z =>
    evalAt_smul_chartMinor h z.1.1 (ofLex w.1)
  funext o
  set z := (rowPointEquiv n).symm (b, Pi.single o 1)
  set z' := (rowPointEquiv n).symm (b, 0)
  have hd : ∀ c, ((rowPointEquiv n).symm (b, c)).drop = b := fun c =>
    congrArg Prod.fst ((rowPointEquiv n).apply_symm_apply (b, c))
  have hc : ∀ c, ((rowPointEquiv n).symm (b, c)).entries = c := fun c =>
    congrArg Prod.snd ((rowPointEquiv n).apply_symm_apply (b, c))
  have e := congrArg₂ (· - ·) (hfn z) (hfn z')
  simp only [rowCover_fn_apply, RowPoint.drop_smul, z, z', hd, ← dotProduct_sub,
    entries_smul_sub h (show z.drop = z'.drop by rw [hd, hd]), hc, dotProduct_mulVec,
    ← mul_sub] at e
  simpa using e

/-- **The numerator is semi-invariant.** -/
theorem classNumerator_smul (g : Fin (n + 2) → ChartIndex (n + 2))
    (b : RestrictedPoint (n + 1)) :
    baseEval n (dropHom Unit (n + 1) 1 h • b) (classNumerator fun i => ofLex (g i).1) *
        (rowLinear h).det =
      (∏ i, chartWeight (ofLex (g i).1) h) * (translationChange h).det *
        baseEval n b (classNumerator fun i => ofLex (g i).1) := by
  set b' := dropHom Unit (n + 1) 1 h • b
  have hlower : baseEval n b' (lowerMinors (ofLex (g 0).1)) = 0 ↔
      baseEval n b (lowerMinors (ofLex (g 0).1)) = 0 := by
    have key : ∀ c, baseEval n c (lowerMinors (ofLex (g 0).1)) =
        evalAt c.triple (chartMinor (ofLex (g 0).1 ∘ Fin.succ)) := fun c => by
      rw [evalAt_chartMinor]
      exact (cornerMinors_wordMatrix_map (baseEval n c).toRingHom _).symm.trans (by
        congr 2)
    rw [key, key, show b'.triple = dropHom Unit (n + 1) 1 h • b.triple from rfl,
      evalAt_smul_chartMinor, mul_eq_zero, or_iff_right (fun h0 => by
        simpa [h0] using chartWeight_mul_inv (ofLex (g 0).1 ∘ Fin.succ)
          (dropHom Unit (n + 1) 1 h))]
  by_cases h0 : baseEval n b' (lowerMinors (ofLex (g 0).1)) = 0
  · rw [classNumerator, map_mul, map_mul, h0, hlower.1 h0]
    simp
  obtain ⟨z', ψ', -, hψ', -⟩ := exists_pointFrame (g 0) h0
  obtain ⟨z, ψ, hz, hψ, hu⟩ := exists_pointFrame (g 0) fun e => h0 (hlower.2 e)
  rw [baseEval_classNumerator b' g hψ', baseEval_classNumerator b g hψ,
    ← formDet_vecMul (rowIndexEquiv n)]
  rw [show (fun i => pointForm b' (ofLex (g i).1) ᵥ* rowLinear h) =
    fun i => chartWeight (ofLex (g i).1) h • pointForm b (ofLex (g i).1) from
      funext fun i => pointForm_vecMul h (g i) b]
  have hdual : IsDualFamily (pointTranslation b) fun i =>
      ∑ k, (translationChange h)⁻¹ᵀ i k • (ψ' k ᵥ* rowLinear h) := fun i j => by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec,
      rowLinear_translationVector, dotProduct_sum, dotProduct_smul, transpose_apply]
    simp only [show ∀ k l, ψ' k ⬝ᵥ pointTranslation (dropHom Unit (n + 1) 1 h • b) l =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k l from hψ', Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, ← Matrix.mul_apply,
      mul_nonsing_inv _ (isUnit_translationChange h), Matrix.one_apply]
    simp [eq_comm]
  have hA := formDet_combination (rowIndexEquiv n) 1 0 (translationChange h)⁻¹ᵀ
    (fun i => chartWeight (ofLex (g i).1) h • pointForm b (ofLex (g i).1))
    (fun k => ψ' k ᵥ* rowLinear h)
  have hB := formDet_combination (rowIndexEquiv n)
    (Matrix.diagonal fun i => chartWeight (ofLex (g i).1) h) 0 1
    (fun i => pointForm b (ofLex (g i).1))
    (fun i => ∑ k, (translationChange h)⁻¹ᵀ i k • (ψ' k ᵥ* rowLinear h))
  simp only [det_one, one_mul, mul_one, det_transpose, det_nonsing_inv, det_diagonal,
    Matrix.one_apply, Matrix.diagonal_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.zero_apply, Finset.sum_const_zero, zero_add] at hA hB
  rw [formDet_congr hz hψ hu (g := fun i => pointForm b (ofLex (g i).1))
    (fun i j => comp_chartForm_dotProduct _ j) hψ hdual,
    mul_right_comm, ← hB, hA, mul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_translationChange h), one_mul]
where
  /-- The change of the translations is invertible. -/
  isUnit_translationChange (h : EquivGroup Unit (n + 2) 1) : IsUnit (translationChange h).det := by
    rw [translationChange, det_smul]
    refine IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.2 ((left_ne_zero_of_mul_eq_one
      (borel_diag_mul_inv (h.2.1 0) 0))))) ?_
    exact (Matrix.isUnit_iff_isUnit_det _).1
      (blockUnit (matrixPart h)⁻¹ fun i => (h.2.1 0)⁻¹.2 (Fin.succ_pos i)).isUnit

/-- The determinant of the linear part. -/
theorem det_rowLinear :
    (rowLinear h).det = (h.2.2.1 : ℂ) * cornerEntry h *
      ∏ a : Fin 2, (pairFactor h a * cornerEntry h) ^ (n + 1) * (inverseBlock h).det := by
  let e : Unit ⊕ Fin (n + 1) × Fin 2 ≃ RowIndex n :=
    { toFun := Sum.elim (fun _ => none) fun p => some (p.2, p.1)
      invFun := fun o => o.elim (.inl ()) fun p => .inr (p.2, p.1)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  rw [← det_submatrix_equiv_self e, show (rowLinear h).submatrix e e = Matrix.fromBlocks
      (Matrix.of fun _ _ => (h.2.2.1 : ℂ) * cornerEntry h) 0 0
      (Matrix.blockDiagonal fun a => (pairFactor h a * cornerEntry h) • (inverseBlock h)ᵀ) by
    ext (_ | ⟨k, a⟩) (_ | ⟨k', a'⟩) <;> try simp [e, rowLinear]
    rcases eq_or_ne a' a with rfl | ha
    · simp [blockDiagonal_apply]
    · simp [blockDiagonal_apply, ha, ha.symm],
    det_fromBlocks_zero₂₁, det_blockDiagonal]
  simp only [det_smul, det_transpose, Fintype.card_fin, Finset.prod_mul_distrib]
  simp

/-- The character of the numerators, apart from the members, read with the inverse. -/
def classWeight : ScaledTorus (n + 2) 1 →* ℂˣ where
  toFun s := (∏ o : RowIndex n, entryWeight o s) * ∏ j : Fin (n + 1), s.1 0 j.succ * (s.1 0 0)⁻¹
  map_one' := by
    simp [entryWeight, entryScale, Fintype.prod_option, Fintype.prod_prod_type]
  map_mul' s t := by
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun o _ => ?_
      rcases o with _ | ⟨a, k⟩
      · simp [entryWeight, mul_assoc, mul_left_comm]
      · fin_cases a <;>
          simp [entryWeight, entryScale, mul_pow, mul_assoc, mul_left_comm, mul_comm]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [mul_assoc, mul_left_comm, mul_comm]

/-- The numerators as functions on the row space. -/
def classFunction (K : Finset (ChartIndex (n + 2))) (z : RowPoint n) : ℂ :=
  if hK : K.card = n + 2 then
    baseEval n z.drop (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1) else 0

theorem classFunction_mem (K : Finset (ChartIndex (n + 2))) :
    classFunction K ∈ rowRing n := by
  rw [show classFunction K = fun z => if hK : K.card = n + 2 then
    baseEval n z.drop (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1) else 0 from rfl]
  split_ifs with hK
  · exact comp_drop_mem (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1).2
  · exact Subalgebra.zero_mem _

/-- The numerators change by the roots and the torus as their members and `classWeight`. -/
theorem classFunction_smul (K : Finset (ChartIndex (n + 2))) (z : RowPoint n) :
    classFunction K (h • z) * (rowLinear h).det =
      (∏ w ∈ K, chartWeight (ofLex w.1) h) * (translationChange h).det * classFunction K z := by
  unfold classFunction
  split_ifs with hK
  · have hprod : ∏ w ∈ K, chartWeight (ofLex w.1) h =
        ∏ i, chartWeight (ofLex (K.orderEmbOfFin hK i).1) h := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ K hK, Finset.prod_map]
      rfl
    rw [RowPoint.drop_smul, classNumerator_smul h (K.orderEmbOfFin hK), hprod]
  · simp

theorem classFunction_rootSubgroup (K : Finset (ChartIndex (n + 2))) (r : Root (n + 2) 1) (t : ℂ)
    (z : RowPoint n) :
    classFunction K ((rootSubgroup r t : EquivGroup Unit (n + 2) 1) • z) = classFunction K z := by
  set g : EquivGroup Unit (n + 2) 1 := rootSubgroup r t
  have hM : (matrixPart g).val = Matrix.transvection r.row r.col t := by
    simp [g, matrixPart, rootSubgroup, Subsingleton.elim r.copy 0]
  have hc : cornerEntry g = 1 := by
    rw [cornerEntry, hM]
    simp [Matrix.transvection, show ¬(r.row = 0 ∧ r.col = 0) from
      fun e => r.row_lt_col.ne (e.1.trans e.2.symm)]
  have hp : ∀ a, pairFactor g a = 1 := fun a => by
    fin_cases a <;> simp [pairFactor, g, rootSubgroup]
  have hdet : (inverseBlock g).det = 1 := by
    have hMi : ((matrixPart g)⁻¹).val = Matrix.transvection r.row r.col (-t) := by
      rw [Matrix.coe_units_inv, hM]
      exact Matrix.inv_eq_right_inv (by
        rw [transvection_mul_transvection_same _ _ r.row_lt_col.ne, add_neg_cancel,
          transvection_zero])
    rw [inverseBlock, det_of_isUpperTriangular fun i k hik => ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [hMi, Matrix.transvection, show ¬(r.row = i.succ ∧ r.col = i.succ) from
        fun e => r.row_lt_col.ne (e.1.trans e.2.symm)]
    · rw [submatrix_apply, hMi]
      simp only [id_eq] at hik
      simp [Matrix.transvection, (Fin.succ_lt_succ_iff.2 hik).ne',
        show ¬(r.row = i.succ ∧ r.col = k.succ) from fun e =>
          lt_asymm (Fin.succ_lt_succ_iff.2 hik) (e.1 ▸ e.2 ▸ r.row_lt_col)]
  have h1 := classFunction_smul g K z
  rw [det_rowLinear, translationChange, det_smul, hdet] at h1
  simpa [hc, hp, show (g.2.2.1 : ℂ) = 1 from rfl,
    show ∀ w : ChartIndex (n + 2), chartWeight (ofLex w.1) g = 1 from
      fun w => chartWeight_rootSubgroup _ r t] using h1

/-- **The numerators as invariant functions.** -/
def classFn (K : Finset (ChartIndex (n + 2))) : (rowSpace n).rootInvariants :=
  ⟨classFunction K, ⟨classFunction_mem K, fun g z => by
    rw [show ((g, 1, 1) : EquivGroup Unit (n + 2) 1) = 1 from rfl, one_smul]⟩,
    fun r t z => classFunction_rootSubgroup K r t z⟩

/-- Numerators of other than `n + 2` members vanish. -/
theorem classFn_eq_zero {K : Finset (ChartIndex (n + 2))} (hK : K.card ≠ n + 2) :
    classFn K = 0 := by
  refine Subtype.ext (funext fun z => ?_)
  show classFunction K z = 0
  rw [classFunction, dif_neg hK]

/-- **The cocycle relation.** -/
theorem sum_classFn {J : Finset (ChartIndex (n + 2))} (hJ : J.card = n + 2 + 1) :
    ∑ b ∈ J, (-1 : ℂ) ^ (J.filter (· < b)).card •
      ((rowCover n).fn b * classFn (J.erase b)) = 0 := by
  classical
  set e := J.orderEmbOfFin hJ with he
  rw [show J = Finset.univ.map e.toEmbedding from (Finset.map_orderEmbOfFin_univ J hJ).symm,
    Finset.sum_map, ← show J = Finset.univ.map e.toEmbedding from
      (Finset.map_orderEmbOfFin_univ J hJ).symm]
  refine Subtype.ext (funext fun z => ?_)
  have hfilter : ∀ i, (J.filter (· < e i)).card = i.val := fun i => by
    rw [← Finset.map_orderEmbOfFin_univ J hJ, Finset.filter_map, Finset.card_map,
      show Finset.univ.filter ((· < e i) ∘ ⇑(J.orderEmbOfFin hJ).toEmbedding) = Finset.Iio i by
        ext k; simp [he],
      Fin.card_Iio]
  have herase : ∀ i, classFunction (J.erase (e i)) z =
      baseEval n z.drop (classNumerator fun k => ofLex (e (i.succAbove k)).1) := fun i => by
    have hcard : (J.erase (e i)).card = n + 2 := by
      rw [Finset.card_erase_of_mem (J.orderEmbOfFin_mem hJ i), hJ]
      rfl
    rw [classFunction, dif_pos hcard]
    congr 2
    funext k
    congr 2
    refine (congrFun (Finset.orderEmbOfFin_unique hcard (f := fun k => e (i.succAbove k))
      (fun k => Finset.mem_erase.2 ⟨fun he' => Fin.succAbove_ne i k (e.injective he'),
        J.orderEmbOfFin_mem hJ _⟩)
      (e.strictMono.comp (Fin.strictMono_succAbove i))) k).symm
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply]
  show ∑ i, (-1 : ℂ) ^ (J.filter (· < e i)).card *
    (((rowCover n).fn (e i)).1 z * classFunction (J.erase (e i)) z) = 0
  simp only [hfilter, herase, rowCover_fn_apply]
  have hs := congrArg (· ⬝ᵥ z.entries) (sum_classNumerator_smul z.drop e)
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The weights of the numerators.** -/
theorem classFn_smul (K : Finset (ChartIndex (n + 2)))
    (s : ScaledTorus (n + 2) 1) (z : RowPoint n) :
    (classFn K).1 ((torusIncl Unit (n + 2) 1 s)⁻¹ • z) =
      (classWeight s * ∏ w ∈ K, (rowCover n).weight w s : ℂˣ) *
        (classFn K).1 z := by
  have h1 := classFunction_smul (torusIncl Unit (n + 2) 1 s)⁻¹ K z
  show classFunction K _ = _ * classFunction K z
  set g := (torusIncl Unit (n + 2) 1 s)⁻¹
  have hg : g = torusIncl Unit (n + 2) 1 s⁻¹ := (map_inv _ s).symm
  have hm : (matrixPart g).val = Matrix.diagonal fun i => ((s⁻¹).1 0 i : ℂ) := by
    ext i k
    simp [hg, matrixPart, torusIncl, strongIncl, borelDiag]
  have hm' : ((matrixPart g)⁻¹).val = Matrix.diagonal fun i => (s.1 0 i : ℂ) := by
    rw [Matrix.coe_units_inv, hm]
    exact Matrix.inv_eq_right_inv (by simp)
  have hb : inverseBlock g = Matrix.diagonal fun i => (s.1 0 i.succ : ℂ) := by
    rw [inverseBlock, hm', submatrix_diagonal _ _ (Fin.succ_injective _)]
    rfl
  have hc : cornerEntry g = ((s⁻¹).1 0 0 : ℂ) := by
    rw [cornerEntry, hm, Matrix.diagonal_apply_eq]
  have hw : ∀ w, chartWeight (ofLex w.1) g = ((rowCover n).weight w s : ℂ) := fun w => by
    show _ = ((closureCover (n + 2)).weight w s : ℂ)
    rw [coe_closureCover_weight, inv_eq_of_mul_eq_one_right (coverWeight_mul_inv {w} _),
      coverWeight, Finset.prod_singleton]
  have hp : ∀ a, pairFactor g a = (entryScale a s⁻¹ : ℂ) := fun a => by
    fin_cases a <;> simp [hg, pairFactor, entryScale, torusIncl, strongIncl]
  rw [det_rowLinear, translationChange, det_smul, hb, det_diagonal, Fintype.card_fin, hc,
    Finset.prod_congr rfl fun w _ => hw w] at h1
  have hl : (g.2.2.1 : ℂ) = (s.2.1⁻¹ : ℂˣ) := rfl
  simp only [hp, hl] at h1
  rw [Units.val_mul, Units.coe_prod, mul_assoc]
  refine mul_right_cancel₀ ?_ (h1.trans ?_)
  · simp [Finset.prod_ne_zero_iff]
  · simp [classWeight, entryWeight, entryScale, Fintype.prod_option, Fintype.prod_prod_type,
      Finset.prod_mul_distrib, Finset.prod_const]
    field_simp
    simp only [mul_pow, div_pow, one_pow, ← pow_mul]
    field_simp
    ring

end OblomkovRozansky.Markov
