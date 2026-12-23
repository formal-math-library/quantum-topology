/-
The determinant of hooks is fixed by its recursion.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson
import Mathlib.Order.Fin.Basic

/-!
# The determinant of hooks is fixed by its recursion

A family of symmetric functions of pairs of decreasing sequences satisfies the recursion of the
determinant of hooks, vanishes at ties and has the same constant terms: it is that determinant.
The values in `N` variables agree by induction on `N` and on the number of cells.

## Main results

* `SkeinStructure.PlaneCurve.eq_of_toVariables_eq`: the values in all numbers of variables fix
  a symmetric function.
* `SkeinStructure.PlaneCurve.eq_hookDet_of_recursion`.
-/

open Finset MvPolynomial JacobiTrudi
open TopologicalVertex (toVariables)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- Symmetric functions with the same values in any number of variables are equal. -/
theorem eq_of_toVariables_eq {f g : MvPolynomial ℕ ℤ}
    (h : ∀ n, toVariables ℤ n f = toVariables ℤ n g) : f = g := by
  refine sub_eq_zero.1 ((SymmetricFunction.schurBasis ℤ).repr.map_eq_zero_iff.1 ?_)
  refine Finsupp.ext fun a => ?_
  have hf : ((SymmetricFunction.schurBasis ℤ).repr (f - g)).sum
      (fun μ r => r • SymmetricFunction.schur ℤ μ) = f - g := by
    conv_rhs => rw [← (SymmetricFunction.schurBasis ℤ).linearCombination_repr (f - g)]
    simp [Finsupp.linearCombination_apply]
  rw [← TopologicalVertex.coeff_toVariables_sum_mul_alternantPoly _ a le_rfl, hf, map_sub,
    h, sub_self, zero_mul, coeff_zero, Finsupp.zero_apply]

/-- In no variables only the constant term is left. -/
theorem toVariables_zero (f : MvPolynomial ℕ ℤ) :
    toVariables ℤ 0 f = C (constantCoeff f) := by
  refine RingHom.congr_fun (g := C.comp constantCoeff)
    (MvPolynomial.ringHom_ext (fun r => by simp [toVariables]) fun m => ?_) f
  simp [toVariables, completeHom]

/-- The last of `N + 1` variables separated from the others. -/
def lastVariable (N : ℕ) : Polynomial (MvPolynomial ℕ ℤ) →+* MvPolynomial (Fin (N + 1)) ℤ :=
  Polynomial.eval₂RingHom ((rename Fin.castSucc).toRingHom.comp (toVariables ℤ N))
    (X (Fin.last N))

/-- One variable more, then its value, is the value in one variable more. -/
theorem lastVariable_shiftHom (N : ℕ) (f : MvPolynomial ℕ ℤ) :
    lastVariable N (shiftHom f) = toVariables ℤ (N + 1) f := by
  refine RingHom.congr_fun (f := (lastVariable N).comp shiftHom)
    (MvPolynomial.ringHom_ext (fun r => by simp [shiftHom, lastVariable, toVariables])
      fun m => ?_) f
  suffices h : ∀ k : ℕ, lastVariable N (shiftHom (SymmetricFunction.complete ℤ (k : ℤ))) =
      completeHom (X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℤ) k by
    rw [RingHom.comp_apply, ← complete_natCast_succ, h, complete_natCast_succ]
    simp [toVariables]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [shiftHom_complete_succ, map_add, map_mul, ih, completeHom_succ_eq_add,
      complete_natCast_succ]
    congr 1
    · have h := map_completeHom (rename Fin.castSucc).toRingHom
        (X : Fin N → MvPolynomial (Fin N) ℤ) (k + 1)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] at h
      simp [lastVariable, toVariables, h]
    · simp [lastVariable]

variable {d : ℕ}

/-- The number of cells of a family of bars. -/
def cellTotal (A b : Fin d → ℕ) : ℕ :=
  ∑ i, A i + ∑ i, b i

/-- Taking a cell away lowers the number of cells. -/
theorem sum_lowerOn_lt (f : Fin d → ℕ) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hf : ∀ i ∈ S, 0 < f i) : ∑ i, lowerOn f S i < ∑ i, f i := by
  obtain ⟨j, hj⟩ := hS
  refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
  · unfold lowerOn
    split_ifs <;> omega
  · have := hf j hj
    simp only [lowerOn, if_pos hj]
    omega

/-- Taking cells away keeps a decreasing sequence from increasing. -/
theorem antitone_lowerOn {f : Fin d → ℕ} (hf : StrictAnti f) (S : Finset (Fin d)) :
    Antitone (lowerOn f S) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · have := hf h
    unfold lowerOn
    split_ifs <;> omega

/-- A non-increasing sequence which is not decreasing has two equal neighbours. -/
theorem exists_tie {f : Fin (d + 1) → ℕ} (hf : Antitone f) (h : ¬ StrictAnti f) :
    ∃ i : Fin d, f i.castSucc = f i.succ := by
  rw [Fin.strictAnti_iff_succ_lt] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, le_antisymm hi (hf Fin.castSucc_lt_succ.le)⟩

/-- A hook determinant with a row of no upper cells and no column with no lower cell vanishes. -/
theorem hookDet_eq_zero_of_free {A b : Fin (d + 1) → ℕ} (hA : A (Fin.last d) = 0)
    (hb : ∀ j, 0 < b j) : hookDet A b = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (Fin.last d) fun j => by
    simp [hookValue_zero, hA, (hb j).ne']

/-- An empty bar drops out of the determinant of hooks. -/
theorem hookDet_drop {A b : Fin (d + 1) → ℕ} (hA : A (Fin.last d) = 0) (hb : StrictAnti b)
    (hb0 : b (Fin.last d) = 0) :
    hookDet A b = hookDet (A ∘ Fin.castSucc) (b ∘ Fin.castSucc) := by
  rw [hookDet, Matrix.det_succ_row _ (Fin.last d), sum_eq_single (Fin.last d)]
  · simp only [Matrix.of_apply, hA, hookValue_zero, hb0, Fin.val_last, if_true, mul_one,
      Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rfl
  · intro j _ hj
    have := hb (lt_of_le_of_ne (Fin.le_last j) hj)
    simp [hA, hookValue_zero, show b j ≠ 0 by omega]
  · simp

section

variable (Φ : ∀ d : ℕ, (Fin d → ℕ) → (Fin d → ℕ) → MvPolynomial ℕ ℤ)
  (hzero : ∀ A b : Fin 0 → ℕ, Φ 0 A b = 1)
  (hconst : ∀ d (A b : Fin (d + 1) → ℕ), StrictAnti A → StrictAnti b → (∀ i, 0 < A i) →
    constantCoeff (Φ _ A b) = 0)
  (htieA : ∀ d (A b : Fin (d + 1) → ℕ) (i : Fin d), Antitone A → StrictAnti b →
    A i.castSucc = A i.succ → 0 < A i.succ → Φ _ A b = 0)
  (htieb : ∀ d (A b : Fin (d + 1) → ℕ) (i : Fin d), StrictAnti A → (∀ k, 0 < A k) → Antitone b →
    b i.castSucc = b i.succ → Φ _ A b = 0)
  (hfree : ∀ d (A b : Fin (d + 1) → ℕ), StrictAnti A → StrictAnti b → A (Fin.last d) = 0 →
    0 < b (Fin.last d) → Φ _ A b = 0)
  (hdrop : ∀ d (A b : Fin (d + 1) → ℕ), StrictAnti A → StrictAnti b → A (Fin.last d) = 0 →
    b (Fin.last d) = 0 → Φ _ A b = Φ d (A ∘ Fin.castSucc) (b ∘ Fin.castSucc))

include hzero htieA hfree hdrop in
/-- With one cell less in some rows the values agree, if they agree for fewer cells. -/
theorem toVariables_lowerOn_upper {N : ℕ} (A b : Fin d → ℕ) (hA : StrictAnti A)
    (hb : StrictAnti b) (hpos : ∀ i, 0 < A i) {T : Finset (Fin d)} (hT : T.Nonempty)
    (ih : ∀ d' (A' b' : Fin d' → ℕ), StrictAnti A' → StrictAnti b' → (∀ i, 0 < A' i) →
      cellTotal A' b' < cellTotal A b →
      toVariables ℤ N (Φ d' A' b') = toVariables ℤ N (hookDet A' b')) :
    toVariables ℤ N (Φ d (lowerOn A T) b) = toVariables ℤ N (hookDet (lowerOn A T) b) := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by
    obtain ⟨j, -⟩ := hT
    have := j.isLt
    omega⟩
  have hlt : cellTotal (lowerOn A T) b < cellTotal A b :=
    Nat.add_lt_add_right (sum_lowerOn_lt A hT fun i _ => hpos i) _
  set A' := lowerOn A T with hA'
  have hanti : Antitone A' := antitone_lowerOn hA T
  by_cases hs : StrictAnti A'
  · by_cases h0 : 0 < A' (Fin.last d)
    · exact ih _ A' b hs hb (fun i => h0.trans_le (hanti (Fin.le_last i))) hlt
    · replace h0 : A' (Fin.last d) = 0 := by omega
      rcases Nat.eq_zero_or_pos (b (Fin.last d)) with hb0 | hbpos
      · rw [hdrop d A' b hs hb h0 hb0, hookDet_drop h0 hb hb0]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · rw [hzero]
          simp [hookDet]
        · refine ih _ _ _ (hs.comp_strictMono Fin.strictMono_castSucc)
            (hb.comp_strictMono Fin.strictMono_castSucc)
            (fun i => (Nat.zero_le _).trans_lt (hs (Fin.castSucc_lt_last i))) ?_
          refine lt_of_eq_of_lt ?_ hlt
          simp only [cellTotal, Fin.sum_univ_castSucc, Function.comp_apply, h0, hb0, add_zero]
      · rw [hfree d A' b hs hb h0 hbpos,
          hookDet_eq_zero_of_free h0 fun j => hbpos.trans_le (hb.antitone (Fin.le_last j))]
  · obtain ⟨i, hi⟩ := exists_tie hanti hs
    have hp : 0 < A' i.succ := by
      have h1 := hA (Fin.castSucc_lt_succ (i := i))
      have h2 := hpos i.succ
      simp only [hA', lowerOn] at hi ⊢
      split_ifs at hi ⊢ <;> omega
    rw [htieA d A' b i hanti hb hi hp, hookDet,
      Matrix.det_zero_of_row_eq (Fin.castSucc_lt_succ (i := i)).ne (funext fun _ => by simp [hi])]

include htieb in
/-- With one cell less in some columns the values agree, if they agree for fewer cells. -/
theorem toVariables_lowerOn_lower {N : ℕ} (A b : Fin d → ℕ) (hA : StrictAnti A)
    (hb : StrictAnti b) (hpos : ∀ i, 0 < A i) (S : Finset (Fin d))
    (ih : ∀ b' : Fin d → ℕ, StrictAnti b' →
      toVariables ℤ N (Φ d A b') = toVariables ℤ N (hookDet A b')) :
    toVariables ℤ N (Φ d A (lowerOn b S)) = toVariables ℤ N (hookDet A (lowerOn b S)) := by
  by_cases hs : StrictAnti (lowerOn b S)
  · exact ih _ hs
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := by
      cases d with
      | zero => exact absurd (fun i => i.elim0) hs
      | succ e => exact ⟨e, rfl⟩
    obtain ⟨i, hi⟩ := exists_tie (antitone_lowerOn hb S) hs
    rw [htieb d A _ i hA hpos (antitone_lowerOn hb S) hi, hookDet,
      Matrix.det_zero_of_column_eq (Fin.castSucc_lt_succ (i := i)).ne fun k => by simp [hi]]

variable (hrec : ∀ d (A b : Fin d → ℕ), StrictAnti A → StrictAnti b → (∀ i, 0 < A i) →
    ∑ T : Finset (Fin d), (-Polynomial.X) ^ T.card * shiftHom (Φ d (lowerOn A T) b) =
      ∑ S ∈ (univ.filter fun j => 0 < b j).powerset,
        (-Polynomial.X) ^ S.card * Polynomial.C (Φ d A (lowerOn b S)))

include hzero hconst htieA htieb hfree hdrop hrec in
/-- **The determinant of hooks is fixed by its recursion.** -/
theorem eq_hookDet_of_recursion (A b : Fin d → ℕ) (hA : StrictAnti A) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < A i) : Φ d A b = hookDet A b := by
  refine eq_of_toVariables_eq fun N => ?_
  induction N generalizing d with
  | zero =>
    cases d with
    | zero => simp [hzero, hookDet]
    | succ d =>
      have h : constantCoeff (hookDet A b) = 0 := by
        rw [hookDet, RingHom.map_det]
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hookValue, map_sum,
          map_mul]
        refine sum_eq_zero fun k hk => ?_
        have := mem_range.1 hk
        have := hpos 0
        obtain ⟨m, hm⟩ : ∃ m, A 0 + b j - k = m + 1 := ⟨A 0 + b j - k - 1, by omega⟩
        rw [hm, complete_natCast_succ, constantCoeff_X, mul_zero]
      rw [toVariables_zero, toVariables_zero, hconst d A b hA hb hpos, h]
  | succ N ihN =>
    obtain ⟨s, hs⟩ : ∃ s, cellTotal A b = s := ⟨_, rfl⟩
    induction s using Nat.strong_induction_on generalizing d with
    | _ s ihs =>
      have hΦ := congrArg (lastVariable N) (hrec d A b hA hb hpos)
      have hD := congrArg (lastVariable N) (sum_shiftHom_hookDet A b hpos)
      simp only [map_sum, map_mul, map_pow, map_neg, lastVariable_shiftHom] at hΦ hD
      have hR : ∀ S : Finset (Fin d), lastVariable N (Polynomial.C (Φ d A (lowerOn b S))) =
          lastVariable N (Polynomial.C (hookDet A (lowerOn b S))) := fun S => by
        simp only [lastVariable, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          RingHom.comp_apply]
        rw [toVariables_lowerOn_lower Φ htieb A b hA hb hpos S fun b' hb' =>
          ihN A b' hA hb' hpos]
      simp only [hR] at hΦ
      rw [← hD, ← sum_erase_add _ _ (mem_univ (∅ : Finset (Fin d))),
        ← sum_erase_add _ _ (mem_univ (∅ : Finset (Fin d))),
        sum_congr rfl fun T hT => by
          rw [toVariables_lowerOn_upper Φ hzero htieA hfree hdrop A b hA hb hpos
            (nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT))
            fun d' A' b' h1 h2 h3 h4 => ihs _ (hs ▸ h4) A' b' h1 h2 h3 rfl],
        add_left_cancel_iff] at hΦ
      have hAe : lowerOn A ∅ = A := funext fun i => if_neg (notMem_empty i)
      simpa [hAe] using hΦ

end

end SkeinStructure.PlaneCurve

end
