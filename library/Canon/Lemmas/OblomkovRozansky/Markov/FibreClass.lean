/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.FibreDeterminant
import Canon.Lemmas.OblomkovRozansky.Markov.RowLocalisation

/-!
# The numerator of the class of the fibres of the projection forgetting a row

The members of the cover of the row space are linear forms in the free entries and kill the
translations of the roots of the first row.  For `n + 2` of them the determinant completed by duals
of the translations has, although the duals exist only over a chart of one rank less, a
representative without division: the chart of the first member has the first entries of its word
vectors as multiples of duals.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.chartForm`: the form of a member.
* `OblomkovRozansky.Markov.classNumerator`: the determinant of `n + 2` members.

## Main results

* `OblomkovRozansky.Markov.rowPolynomial_chartForm`: a member is its form.
* `OblomkovRozansky.Markov.map_classNumerator_eq`: its value over the chart of the first member,
  with any duals.
* `OblomkovRozansky.Markov.isUnit_classNumerator`: a unit at the free members of a chart.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky.Markov

variable {n : ℕ}

section FormDet

variable {R : Type*} [CommRing R] {ι μ τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
  [Fintype τ] (e : ι ≃ μ ⊕ τ)

/-- Replacing one form by a multiple of a form and a combination of the completing ones multiplies
the determinant. -/
theorem formDet_update (g : μ → ι → R) (φ : τ → ι → R) (b : μ) (r : R) (x : ι → R) (c : τ → R) :
    formDet e (Function.update g b (r • x + ∑ k, c k • φ k)) φ =
      r * formDet e (Function.update g b x) φ := by
  classical
  have key : ∀ y, (Matrix.of fun o => Sum.elim (Function.update g b y) φ (e o)) =
      (Matrix.of fun o => Sum.elim g φ (e o)).updateRow (e.symm (.inl b)) y := fun y => by
    refine Matrix.ext fun o o' => ?_
    rcases eq_or_ne o (e.symm (.inl b)) with rfl | h
    · simp only [Matrix.updateRow_self, Matrix.of_apply, Equiv.apply_symm_apply, Sum.elim_inl,
        Function.update_self]
    · rw [Matrix.updateRow_ne h]
      cases ho : e o with
      | inl b' =>
        have hb : b' ≠ b := fun hb => h (e.eq_symm_apply.2 (hb ▸ ho))
        simp only [Matrix.of_apply, ho, Sum.elim_inl, Function.update_of_ne hb]
      | inr k => simp only [Matrix.of_apply, ho, Sum.elim_inr]
  rw [formDet, formDet, key, key, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    add_eq_left]
  refine Finset.induction_on Finset.univ ?_ fun k s hk ih => ?_
  · rw [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero (e.symm (.inl b)) fun o => by simp
  · rw [Finset.sum_insert hk, Matrix.det_updateRow_add, ih, Matrix.det_updateRow_smul, add_zero,
      show ((Matrix.of fun o => Sum.elim g φ (e o)).updateRow (e.symm (.inl b)) (φ k)).det = 0 from
        det_zero_of_row_eq (i := e.symm (.inl b)) (j := e.symm (.inr k))
          (fun h => by simpa using congrArg e h) (by
          rw [Matrix.updateRow_self, Matrix.updateRow_ne fun h => by simpa using congrArg e h]
          ext o
          simp), mul_zero]

end FormDet

variable (n) in
/-- The free entries as those of a homogeneous and of a translation part of the same sizes. -/
def rowIndexEquiv : RowIndex n ≃ Fin (n + 2) ⊕ Fin (n + 1) where
  toFun o := o.elim (.inl 0) fun p => if p.1 = 0 then .inl p.2.succ else .inr p.2
  invFun := Sum.elim (Fin.cases none fun j => some (0, j)) fun j => some (1, j)
  left_inv := by
    rintro (_ | ⟨a, j⟩)
    · simp
    · fin_cases a <;> simp
  right_inv := by
    rintro (i | j)
    · cases i using Fin.cases <;> simp
    · simp

/-- The first entry of a word vector as a form in the free entries. -/
def headForm (l : List (Fin 2)) (o : RowIndex n) : restrictedRing (n + 1) :=
  headVal (baseFamily n) (baseVec n) (baseCorner n) l (rowEquiv (Pi.single o 1))

/-- The product of the corner minors of the lower words of a member. -/
def lowerMinors (W : Fin (n + 2) → List (Fin 2)) : restrictedRing (n + 1) :=
  cornerMinors (wordMatrix (baseFamily n) (baseVec n) (W ∘ Fin.succ))

/-- The form of a member of the cover. -/
def chartForm (W : Fin (n + 2) → List (Fin 2)) : RowIndex n → restrictedRing (n + 1) :=
  lowerMinors W • ∑ j, rowCofactor (baseFamily n) (baseVec n) W j • headForm (W j)

/-- **A member is the linear form of its coefficients.** -/
theorem rowPolynomial_chartForm (w : ChartIndex (n + 2)) :
    ((rowCover n).fn w).1 =
      (rowPolynomial n (∑ o, C (chartForm (ofLex w.1) o) * X o)).1 := by
  obtain ⟨w', a, j, hw⟩ := exists_chart_eq_cons w
  rw [rowCover_fn_eq hw, closureCover_fn_eq_cornerMinors]
  congr 2
  rw [memberPolynomial, det_extend_eq_sum]
  have hcof : ∀ W j, rowCofactor (fun a => (baseFamily n a).map (C (σ := RowIndex n)))
      (C ∘ baseVec n) W j = C (rowCofactor (baseFamily n) (baseVec n) W j) := fun W j => by
    rw [rowCofactor, rowCofactor, wordMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  simp only [hcof, headVal_universalRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum]
  congr 2
  rw [chartForm, lowerMinors, hw]
  simp [headForm, Finset.sum_apply, Finset.mul_sum, mul_assoc]

/-- The forms of the word vectors take the values of the word vectors at the translations. -/
theorem headForm_dotProduct (l : List (Fin 2)) (j : Fin (n + 1)) :
    headForm l ⬝ᵥ translationVector j = wordVec (baseFamily n) (baseVec n) l j := by
  have h : headVal (baseFamily n) (baseVec n) (baseCorner n) l
      (rowEquiv (translationVector (n := n) j)) = headForm l ⬝ᵥ translationVector j := by
    conv_lhs => rw [pi_eq_sum_univ' (translationVector j)]
    simp only [dotProduct, headForm, map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [← h, translationVector, LinearEquiv.apply_symm_apply, headVal_translate, map_zero, zero_add,
    single_dotProduct, one_mul]

/-- The forms of the members kill the translations. -/
theorem chartForm_dotProduct (W : Fin (n + 2) → List (Fin 2)) (j : Fin (n + 1)) :
    chartForm W ⬝ᵥ translationVector j = 0 := by
  rw [chartForm, smul_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, headForm_dotProduct]
  rw [show ∑ i, rowCofactor (baseFamily n) (baseVec n) W i •
      wordVec (baseFamily n) (baseVec n) (W i) j = 0 by
    simpa [Finset.sum_apply] using
      congrFun (sum_rowCofactor_smul_wordVec (Z := baseFamily n) (v := baseVec n) W) j, smul_zero]

/-- The determinant of `n + 2` members, with the first one replaced by its new word and completed
by the other words of its own chart. -/
def classNumerator (g : Fin (n + 2) → Fin (n + 2) → List (Fin 2)) : restrictedRing (n + 1) :=
  lowerMinors (g 0) * formDet (rowIndexEquiv n)
    (Function.update (fun b => chartForm (g b)) 0 (headForm (g 0 0)))
    fun j => headForm (g 0 j.succ)

variable {A : Type*} [CommRing A] {φ : restrictedRing (n + 1) →+* A}

variable (φ) in
/-- The translations of the roots of the first row over `A`. -/
abbrev mappedTranslation : Fin (n + 1) → RowIndex n → A :=
  fun j o => φ (translationVector j o)

theorem comp_dotProduct (x y : RowIndex n → restrictedRing (n + 1)) :
    (φ ∘ x) ⬝ᵥ (φ ∘ y) = φ (x ⬝ᵥ y) :=
  (RingHom.map_dotProduct φ x y).symm

theorem comp_chartForm_dotProduct (W : Fin (n + 2) → List (Fin 2)) (j : Fin (n + 1)) :
    (φ ∘ chartForm W) ⬝ᵥ mappedTranslation φ j = 0 := by
  rw [show mappedTranslation φ j = φ ∘ translationVector j from rfl, comp_dotProduct,
    chartForm_dotProduct, map_zero]

variable {w₀ : Fin (n + 1) → List (Fin 2)}

/-- The translation and the homogeneous coordinates over a chart, as forms. -/
def chartCoordinate (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (t : Fin (n + 1) ⊕ FreeWord w₀) (o : RowIndex n) : A :=
  fibreEquiv (φ ∘ baseCorner n) hw hsuf (Pi.single o 1) t

theorem chartCoordinate_dotProduct (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (t : Fin (n + 1) ⊕ FreeWord w₀) (j : Fin (n + 1)) :
    chartCoordinate hw hsuf t ⬝ᵥ mappedTranslation φ j =
      Sum.elim (Pi.single j 1) (0 : FreeWord w₀ → A) t := by
  have hdot : ∀ x : RowIndex n → A, chartCoordinate hw hsuf t ⬝ᵥ x =
      fibreEquiv (φ ∘ baseCorner n) hw hsuf x t := fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [dotProduct, chartCoordinate, map_sum, mul_comm]
  rw [hdot, show mappedTranslation φ j = fun o => φ (translationVector j o) from rfl,
    comp_translationVector, fibreEquiv_apply, LinearEquiv.apply_symm_apply,
    coordMap_translate hw, map_zero]
  rcases t with i | p
  · simp only [Sum.elim_inl, Prod.fst_zero, zero_add, vecMul_vecMul, mul_nonsing_inv _ hw,
      vecMul_one]
  · simp

/-- The translation coordinates are duals of the translations. -/
theorem isDualFamily_chartCoordinate (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀) :
    IsDualFamily (mappedTranslation φ) fun i => chartCoordinate hw hsuf (.inl i) := fun i j => by
  rw [chartCoordinate_dotProduct, Sum.elim_inl, Matrix.one_apply, Pi.single_apply]

/-- **Over a chart the coordinates are a frame.** -/
theorem exists_frame (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀) [Nontrivial A] :
    ∃ e : Fin (n + 2) ≃ FreeWord w₀, IsUnit (formDet (rowIndexEquiv n)
      (fun b => chartCoordinate hw hsuf (.inr (e b)))
      fun i => chartCoordinate hw hsuf (.inl i)) := by
  classical
  have hcard : Fintype.card (FreeWord w₀) = n + 2 := by
    have h := natCard_freeWord (Z := fun a => (baseFamily n a).map φ) (v := φ ∘ baseVec n) hw hsuf
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  refine ⟨(Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  set e := (Fintype.equivFinOfCardEq hcard).symm
  set L := fibreEquiv (φ ∘ baseCorner n) hw hsuf
  let e' : RowIndex n ≃ Fin (n + 1) ⊕ FreeWord w₀ :=
    (rowIndexEquiv n).trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) e))
  refine (Matrix.isUnit_iff_isUnit_det _).1
    (IsUnit.of_mul_eq_one ((LinearMap.toMatrix' L.symm.toLinearMap).submatrix id e') ?_)
  rw [show (Matrix.of fun o => Sum.elim (fun b => chartCoordinate hw hsuf (.inr (e b)))
      (fun i => chartCoordinate hw hsuf (.inl i)) (rowIndexEquiv n o)) =
      (LinearMap.toMatrix' L.toLinearMap).submatrix e' id by
    ext o o'
    cases h : rowIndexEquiv n o <;> simp [e', L, h, chartCoordinate, LinearMap.toMatrix'_apply],
    ← submatrix_mul _ _ e' id e' Function.bijective_id, ← LinearMap.toMatrix'_comp,
    LinearEquiv.comp_symm, LinearMap.toMatrix'_id, submatrix_one_equiv]

/-- The member of a free word of a chart is a multiple of its coordinate. -/
theorem comp_chartForm_free (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀) (p : FreeWord w₀) :
    φ ∘ chartForm (Fin.cons (p.1.1 :: w₀ p.1.2) w₀) =
      (φ (cornerMinors (wordMatrix (baseFamily n) (baseVec n) w₀)) *
        (wordMatrix (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) w₀).det) •
          chartCoordinate hw hsuf (.inr p) := by
  funext o
  have hhead : ∀ l, φ (headForm l o) = headVal (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n)
      (φ ∘ baseCorner n) l (rowEquiv (Pi.single o 1)) := fun l => by
    have h := headVal_map (Z := baseFamily n) (v := baseVec n) (z := baseCorner n) φ l
      (rowEquiv (Pi.single o 1))
    rw [headForm, ← h]
    congr 1
    refine Prod.ext ?_ (funext fun a => funext fun i => ?_) <;>
      simp [Pi.single_apply, apply_ite φ]
  have hcof : ∀ W j, φ (rowCofactor (baseFamily n) (baseVec n) W j) =
      rowCofactor (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) W j := fun W j => by
    rw [rowCofactor, rowCofactor, wordMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  simp only [Function.comp_apply, chartForm, lowerMinors, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, map_mul, map_sum, hhead, hcof]
  rw [← det_extend_eq_sum, det_wordMatrix_extend hw, mul_assoc]
  congr 2

/-- The determinant of forms of members does not depend on the duals over a chart. -/
theorem formDet_chartForm_congr (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (g : Fin (n + 2) → Fin (n + 2) → List (Fin 2)) {ψ ψ' : Fin (n + 1) → RowIndex n → A}
    (hψ : IsDualFamily (mappedTranslation φ) ψ) (hψ' : IsDualFamily (mappedTranslation φ) ψ') :
    formDet (rowIndexEquiv n) (fun b => φ ∘ chartForm (g b)) ψ =
      formDet (rowIndexEquiv n) (fun b => φ ∘ chartForm (g b)) ψ' := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  obtain ⟨e, he⟩ := exists_frame hw hsuf
  exact formDet_congr (fun b j => chartCoordinate_dotProduct hw hsuf _ j)
    (isDualFamily_chartCoordinate hw hsuf) he (fun b => comp_chartForm_dotProduct _) hψ hψ'

/-- **The value of the numerator over the chart of the first member, with any duals.** -/
theorem map_classNumerator_eq (g : Fin (n + 2) → Fin (n + 2) → List (Fin 2))
    (hu : IsUnit (φ (lowerMinors (g 0)))) (hsuf : IsSuffixClosed (g 0 ∘ Fin.succ))
    {ψ : Fin (n + 1) → RowIndex n → A} (hψ : IsDualFamily (mappedTranslation φ) ψ) :
    φ (classNumerator g) = formDet (rowIndexEquiv n) (fun b => φ ∘ chartForm (g b)) ψ := by
  set w := g 0 ∘ Fin.succ
  set W := wordMatrix (baseFamily n) (baseVec n) w
  have hW : IsUnit (W.map φ).det := by
    refine isUnit_det_of_cornerMinors ?_
    rwa [show cornerMinors (W.map φ) = φ (lowerMinors (g 0)) from by
      rw [← wordMatrix_map, cornerMinors_wordMatrix_map]; rfl]
  have hw : IsChartRing φ w := by
    rw [IsChartRing, wordMatrix_map]
    exact hW
  let h : Fin (n + 1) → RowIndex n → A := fun j => φ ∘ headForm (w j)
  let ψ' : Fin (n + 1) → RowIndex n → A := fun i => ∑ k, (W.map φ)⁻¹ k i • h k
  have hh : ∀ k j, h k ⬝ᵥ mappedTranslation φ j = W.map φ j k := fun k j => by
    show (φ ∘ headForm (w k)) ⬝ᵥ (φ ∘ translationVector j) = _
    rw [comp_dotProduct, headForm_dotProduct]
    rfl
  have hψ' : IsDualFamily (mappedTranslation φ) ψ' := fun i j => by
    simp only [ψ', sum_dotProduct, smul_dotProduct, smul_eq_mul, hh]
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, ← Matrix.mul_apply, mul_nonsing_inv _ hW,
      Matrix.one_apply, Matrix.one_apply]
    simp [eq_comm]
  have hdet : ((W.map φ).det) * formDet (rowIndexEquiv n) (fun b => φ ∘ chartForm (g b)) ψ' =
      formDet (rowIndexEquiv n) (fun b => φ ∘ chartForm (g b)) h := by
    have hd := formDet_combination (rowIndexEquiv n) 1 0 (W.map φ)ᵀ
      (fun b => φ ∘ chartForm (g b)) ψ'
    rw [det_one, one_mul, det_transpose] at hd
    rw [← hd]
    congr 1
    · funext b; simp [Matrix.one_apply]
    · funext k
      rw [show ∑ c, (0 : Matrix (Fin (n + 1)) (Fin (n + 2)) A) k c • (φ ∘ chartForm (g c)) = 0 by
        simp, zero_add]
      simp only [ψ', Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, transpose_apply,
        fun k' => Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n + 1)))) rfl
          fun i (_ : i ∈ Finset.univ) => mul_comm (W.map φ i k) ((W.map φ)⁻¹ k' i),
        ← Matrix.mul_apply, nonsing_inv_mul _ hW, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₀ : φ ∘ chartForm (g 0) =
      (φ (lowerMinors (g 0)) * (W.map φ).det) • (φ ∘ headForm (g 0 0)) +
        ∑ k : Fin (n + 1), (φ (lowerMinors (g 0)) *
          φ (rowCofactor (baseFamily n) (baseVec n) (g 0) k.succ)) • h k := by
    funext o
    simp only [chartForm, Function.comp_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := n + 1), mul_add, Finset.mul_sum, map_add, map_mul,
      map_sum, mul_assoc, h, w]
    congr 3
    rw [rowCofactor, show (g 0) ∘ (0 : Fin (n + 2)).succAbove = w from rfl,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp [W]
  rw [formDet_chartForm_congr hw hsuf g hψ hψ']
  refine hW.mul_left_cancel ?_
  rw [hdet, ← Function.update_eq_self 0 (fun b => φ ∘ chartForm (g b)), h₀, formDet_update,
    classNumerator, map_mul, map_formDet, mul_comm (φ (lowerMinors (g 0))) (W.map φ).det,
    mul_assoc]
  congr 4
  funext b
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · simp [hb]

/-- **At the free members of a chart the numerator is a unit.** -/
theorem isUnit_classNumerator (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (hu : IsUnit (φ (cornerMinors (wordMatrix (baseFamily n) (baseVec n) w₀))))
    (g : Fin (n + 2) ≃ FreeWord w₀) :
    IsUnit (φ (classNumerator fun b => Fin.cons ((g b).1.1 :: w₀ (g b).1.2) w₀)) := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact isUnit_of_subsingleton _
  obtain ⟨e, he⟩ := exists_frame hw hsuf
  set r := φ (cornerMinors (wordMatrix (baseFamily n) (baseVec n) w₀)) *
    (wordMatrix (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) w₀).det
  rw [map_classNumerator_eq (φ := φ) _
    (by simpa [lowerMinors, Function.comp_def] using hu)
    (by simpa [Function.comp_def] using hsuf) (isDualFamily_chartCoordinate hw hsuf),
    formDet_eq_mul (fun b j => chartCoordinate_dotProduct hw hsuf _ j)
      (isDualFamily_chartCoordinate hw hsuf) he
      (C := (Matrix.diagonal fun _ => r).submatrix (g.trans e.symm) id)
      (fun b => ?_) (isDualFamily_chartCoordinate hw hsuf)]
  · refine IsUnit.mul ?_ he
    rw [det_permute, det_diagonal, Finset.prod_const]
    exact ((Equiv.Perm.sign _).isUnit.map (Int.castRingHom A)).mul ((hu.mul hw).pow _)
  · rw [comp_chartForm_free hw hsuf, Finset.sum_eq_single (e.symm (g b))]
    · simp [Matrix.submatrix, r]
    · intro c _ hc
      simp [Matrix.submatrix, Matrix.diagonal, hc.symm]
    · simp

end OblomkovRozansky.Markov
