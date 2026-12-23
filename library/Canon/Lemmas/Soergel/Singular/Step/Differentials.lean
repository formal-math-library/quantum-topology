import Canon.Lemmas.Soergel.Singular.Step.Assembly
import Canon.Lemmas.Soergel.Singular.Step.PhiChain
import Canon.Lemmas.Soergel.Singular.Step.NegativeChain
import Canon.Lemmas.Soergel.Singular.Step.SourceDifferential

/-!
# The assembled maps of the step commute with the differentials

With the signs `(-1) ^ i` on `Ψ2` and `Φ2` the identities between the maps of the step and the
differentials of both signs make `Soergel.Singular.intoSource` and `Soergel.Singular.ontoTarget`
maps of complexes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.intoSource_d`, `Soergel.Singular.ontoTarget_d`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {a c : ℕ}

/-- The sign of a term. -/
theorem termSign_eq_stepSign (e : Bool) (i : ℕ) : termSign k e i = stepSign k i := by
  have h : (termDegree e i).negOnePow = ((i : ℤ)).negOnePow := by
    cases e
    · rfl
    · exact Int.negOnePow_neg _
  rw [termSign, h, stepSign, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-! ### The differentials on terms with indices as numbers -/

theorem d_targetTerm_succ {i : ℕ} (hi : i < min a (c + 1)) (t : StepTarget k a c (i + 1)) :
    (targetComplex k true a c).d
        (targetSingle k true (⟨i + 1, by omega⟩ : Fin (min a (c + 1) + 1)) t) =
      targetSingle k true (⟨i, by omega⟩ : Fin (min a (c + 1) + 1))
        (targetDown (show i < a by omega) (show i ≤ c by omega) t) :=
  d_targetSingle_succ ⟨i, hi⟩ t

theorem d_targetTerm_up {i : ℕ} (hi : i < min a (c + 1)) (t : StepTarget k a c i) :
    (targetComplex k false a c).d
        (targetSingle k false (⟨i, by omega⟩ : Fin (min a (c + 1) + 1)) t) =
      targetSingle k false (⟨i + 1, by omega⟩ : Fin (min a (c + 1) + 1))
        (targetUp (show i < a by omega) (show i ≤ c by omega) t) :=
  d_targetSingle_castSucc ⟨i, hi⟩ t

theorem d_targetTerm_last {i : ℕ} (hi : i = min a (c + 1)) (t : StepTarget k a c i) :
    (targetComplex k false a c).d
        (targetSingle k false (⟨i, by omega⟩ : Fin (min a (c + 1) + 1)) t) = 0 := by
  subst hi
  exact d_targetSingle_last t

theorem d_zeroTerm_succ {i : ℕ} (hi : i < min a c) (t : StepZero k a c (i + 1)) :
    (sourceComplex k true a c).d
        (sourceSingleZero k true a c (⟨i + 1, by omega⟩ : Fin (min a c + 1)) t) =
      sourceSingleZero k true a c (⟨i, by omega⟩ : Fin (min a c + 1))
        (zeroDown (show i < a by omega) (show i < c by omega) t) :=
  d_sourceSingleZero_succ ⟨i, hi⟩ t

theorem d_oneTerm_succ (ha : 0 < a) {i : ℕ} (hi : i < min a c) (t : StepOne k a c (i + 1)) :
    (sourceComplex k true a c).d
        (sourceSingleOne k true a c (⟨i + 1, by omega⟩ : Fin (min a c + 1)) ha t) =
      sourceSingleOne k true a c (⟨i, by omega⟩ : Fin (min a c + 1)) ha
          (oneDown (show i < a by omega) (show i < c by omega) t) +
        stepSign k (i + 1) •
          sourceSingleZero k true a c (⟨i + 1, by omega⟩ : Fin (min a c + 1)) (stepVertical t) := by
  rw [← termSign_eq_stepSign true (i + 1)]
  exact d_sourceSingleOne_succ ha ⟨i, hi⟩ t

theorem d_zeroTerm_up (ha : 0 < a) {i : ℕ} (hi : i < min a c) (t : StepZero k a c i) :
    (sourceComplex k false a c).d
        (sourceSingleZero k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) t) =
      sourceSingleZero k false a c (⟨i + 1, by omega⟩ : Fin (min a c + 1))
          (zeroUp (show i < a by omega) (show i < c by omega) t) +
        stepSign k i •
          sourceSingleOne k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) ha (stepQuot t) := by
  rw [← termSign_eq_stepSign false i]
  exact d_sourceSingleZero_castSucc ha ⟨i, hi⟩ t

theorem d_zeroTerm_last (ha : 0 < a) {i : ℕ} (hi : i = min a c) (t : StepZero k a c i) :
    (sourceComplex k false a c).d
        (sourceSingleZero k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) t) =
      stepSign k i •
        sourceSingleOne k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) ha (stepQuot t) := by
  subst hi
  rw [← termSign_eq_stepSign false (min a c)]
  exact d_sourceSingleZero_last ha t

theorem d_oneTerm_up (ha : 0 < a) {i : ℕ} (hi : i < min a c) (t : StepOne k a c i) :
    (sourceComplex k false a c).d
        (sourceSingleOne k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) ha t) =
      sourceSingleOne k false a c (⟨i + 1, by omega⟩ : Fin (min a c + 1)) ha
        (oneUp (show i < a by omega) (show i < c by omega) t) :=
  d_sourceSingleOne_castSucc ha ⟨i, hi⟩ t

theorem d_oneTerm_last (ha : 0 < a) {i : ℕ} (hi : i = min a c) (t : StepOne k a c i) :
    (sourceComplex k false a c).d
        (sourceSingleOne k false a c (⟨i, by omega⟩ : Fin (min a c + 1)) ha t) = 0 := by
  subst hi
  exact d_sourceSingleOne_last ha t

/-! ### Into the composite -/

theorem intoZero_targetDown {i : ℕ} (ha : i < a) (hc : i ≤ c) (t : StepTarget k a c (i + 1)) :
    intoZero k true a c i (targetDown ha hc t) =
      (sourceComplex k true a c).d (intoZero k true a c (i + 1) t) +
        sourceSingleZero k true a c (⟨i, by omega⟩ : Fin (min a c + 1))
          (stepVertical (psiTwo ha hc t)) := by
  rw [intoZero_apply (show i ≤ min a c by omega)]
  rcases lt_or_eq_of_le hc with h | h
  · rw [intoZero_apply (show i + 1 ≤ min a c by omega),
      d_zeroTerm_succ (show i < min a c by omega), psiOne_targetDown ha h, map_add]
  · subst h
    rw [intoZero_eq_zero (show min a i < i + 1 by omega), map_zero, zero_add,
      psiOne_targetDown_top ha]

theorem intoSource_d_true (m : (targetComplex k true a c).carrier) :
    intoSource k true a c ((targetComplex k true a c).d m) =
      (sourceComplex k true a c).d (intoSource k true a c m) := by
  refine LinearMap.congr_fun (f := intoSource k true a c ∘ₗ (targetComplex k true a c).d)
    (g := (sourceComplex k true a c).d ∘ₗ intoSource k true a c) (target_ext fun i t => ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, intoSource_single]
  obtain ⟨i, hi⟩ := i
  rcases i with _ | i
  · rw [intoTerm, intoZero_apply (Nat.zero_le _)]
    exact (congrArg _ (d_targetSingle_zero t)).trans
      ((map_zero _).trans (d_sourceSingleZero_zero _).symm)
  have hia : i < a := by omega
  have hic : i ≤ c := by omega
  rw [d_targetTerm_succ (show i < min a (c + 1) by omega), intoSource_single]
  show intoTerm k true a c i (targetDown hia hic t) = _
  rw [show intoTerm k true a c (i + 1) = intoZero k true a c (i + 1) + intoOne k true a c i from
    rfl, LinearMap.add_apply, map_add, intoOne_apply hia hic, map_smul]
  rcases i with _ | i
  · rw [intoTerm, intoZero_targetDown hia hic, stepSign, pow_zero, one_smul]
    exact congrArg _ (d_sourceSingleOne_zero _ _).symm
  have hneg : psiTwo (show i < a by omega) (show i ≤ c by omega) (targetDown hia hic t) =
      -oneDown (show i < a by omega) (show i < c by omega) (psiTwo hia hic t) :=
    eq_neg_of_add_eq_zero_left (psiTwo_targetDown hia hic t)
  rw [intoTerm, LinearMap.add_apply, intoZero_targetDown hia hic,
    intoOne_apply (show i < a by omega) (show i ≤ c by omega), hneg, map_neg,
    d_oneTerm_succ (show 0 < a by omega) (show i < min a c by omega), smul_add, smul_smul,
    stepSign_mul_self, one_smul, stepSign_succ, neg_smul, smul_neg]
  abel

theorem intoZero_d_up {i : ℕ} (ha : i < a) (hc : i ≤ c) (t : StepTarget k a c i) :
    (sourceComplex k false a c).d (intoZero k false a c i t) =
      intoZero k false a c (i + 1) (targetUp ha hc t) +
        stepSign k i • sourceSingleOne k false a c (⟨i, by omega⟩ : Fin (min a c + 1))
          (Nat.zero_lt_of_lt ha) (stepQuot (psiOne hc t)) := by
  rw [intoZero_apply (show i ≤ min a c by omega)]
  rcases lt_or_eq_of_le hc with h | h
  · rw [intoZero_apply (show i + 1 ≤ min a c by omega), psiOne_targetUp ha h,
      d_zeroTerm_up (Nat.zero_lt_of_lt ha) (show i < min a c by omega)]
  · rw [intoZero_eq_zero (show min a c < i + 1 by omega), zero_add,
      d_zeroTerm_last (Nat.zero_lt_of_lt ha) (show i = min a c by omega)]

theorem intoSource_d_false (ha : 0 < a) (m : (targetComplex k false a c).carrier) :
    intoSource k false a c ((targetComplex k false a c).d m) =
      (sourceComplex k false a c).d (intoSource k false a c m) := by
  refine LinearMap.congr_fun (f := intoSource k false a c ∘ₗ (targetComplex k false a c).d)
    (g := (sourceComplex k false a c).d ∘ₗ intoSource k false a c) (target_ext fun i t => ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, intoSource_single]
  obtain ⟨i, hi⟩ := i
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · have hia : i < a := by omega
    have hic : i ≤ c := by omega
    rw [d_targetTerm_up h, intoSource_single]
    show intoTerm k false a c (i + 1) (targetUp hia hic t) = _
    rw [intoTerm, LinearMap.add_apply, intoOne_apply hia hic]
    rcases i with _ | i
    · rw [intoTerm, intoZero_d_up hia hic, psiTwo_targetUp_zero hia]
    have hsum : psiTwo hia hic (targetUp hia hic t) =
        stepQuot (psiOne hic t) -
          oneUp (show i < a by omega) (show i < c by omega)
            (psiTwo (show i < a by omega) (show i ≤ c by omega) t) :=
      eq_sub_of_add_eq (psiTwo_targetUp hia (show i < c by omega) t)
    rw [intoTerm, LinearMap.add_apply, map_add, intoZero_d_up hia hic,
      intoOne_apply (show i < a by omega) (show i ≤ c by omega), map_smul,
      d_oneTerm_up ha (show i < min a c by omega), hsum, map_sub, smul_sub, stepSign_succ,
      neg_smul, neg_smul]
    abel
  · rw [d_targetTerm_last h, map_zero]
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hia : i < a := by omega
    have hic : i ≤ c := by omega
    rw [intoTerm, LinearMap.add_apply, map_add, intoOne_apply hia hic, map_smul]
    rcases lt_or_eq_of_le hic with hlt | heq
    · rw [intoZero_apply (show i + 1 ≤ min a c by omega),
        d_zeroTerm_last ha (show i + 1 = min a c by omega),
        d_oneTerm_up ha (show i < min a c by omega),
        oneUp_psiTwo_top (show i + 1 = a by omega) hlt, stepSign_succ, neg_smul, neg_add_cancel]
    · rw [intoZero_eq_zero (show min a c < i + 1 by omega), map_zero,
        d_oneTerm_last ha (show i = min a c by omega), smul_zero, add_zero]

/-- **The inclusion commutes with the differentials.** -/
theorem intoSource_d (e : Bool) (ha : 0 < a) (m : (targetComplex k e a c).carrier) :
    intoSource k e a c ((targetComplex k e a c).d m) =
      (sourceComplex k e a c).d (intoSource k e a c m) := by
  cases e
  exacts [intoSource_d_false ha m, intoSource_d_true m]

/-! ### Onto the single crossing -/

theorem ontoTarget_d_true (ha : 0 < a) (m : (sourceComplex k true a c).carrier) :
    ontoTarget k true a c ha ((sourceComplex k true a c).d m) =
      (targetComplex k true a c).d (ontoTarget k true a c ha m) := by
  refine LinearMap.congr_fun (f := ontoTarget k true a c ha ∘ₗ (sourceComplex k true a c).d)
    (g := (targetComplex k true a c).d ∘ₗ ontoTarget k true a c ha)
    (source_ext ha (fun i t => ?_) fun i t => ?_) m <;>
    rw [LinearMap.comp_apply, LinearMap.comp_apply] <;>
    obtain ⟨i, hi⟩ := i <;> rcases i with _ | i
  · rw [ontoTarget_zero, ontoZero, LinearMap.comp_apply]
    exact (congrArg _ (d_sourceSingleZero_zero t)).trans
      ((map_zero _).trans (d_targetSingle_zero _).symm)
  · rw [d_zeroTerm_succ (show i < min a c by omega), ontoTarget_zero, ontoTarget_zero, ontoZero,
      ontoZero, LinearMap.comp_apply, LinearMap.comp_apply,
      d_targetTerm_succ (show i < min a (c + 1) by omega)]
    exact congrArg _ (targetDown_phiOne (show i < a by omega) (show i < c by omega) t).symm
  · rw [ontoTarget_one, ontoOne_apply ha, map_smul,
      d_targetTerm_succ (show 0 < min a (c + 1) by omega), stepSign, pow_zero, one_smul,
      targetDown_phiTwo_zero ha]
    exact (congrArg _ (d_sourceSingleOne_zero ha t)).trans (ontoTarget_zero ha _ _)
  · have hia : i < a := by omega
    have hic : i < c := by omega
    rw [d_oneTerm_succ ha (show i < min a c by omega), map_add, map_smul, ontoTarget_zero,
      ontoTarget_one, ontoTarget_one, ontoZero, LinearMap.comp_apply, ontoOne_apply hia]
    rcases lt_or_eq_of_le (show i + 1 ≤ a from hia) with h | h
    · rw [ontoOne_apply h, map_smul, d_targetTerm_succ (show i + 1 < min a (c + 1) by omega),
        ← targetDown_phiTwo h hic, stepSign_succ, map_add, neg_smul, smul_add, neg_smul]
      abel
    · subst h
      rw [ontoOne_eq_zero le_rfl, map_zero, phiTwo_oneDown_top hic, stepSign_succ, neg_smul,
        add_neg_cancel]

theorem ontoTarget_d_false (ha : 0 < a) (m : (sourceComplex k false a c).carrier) :
    ontoTarget k false a c ha ((sourceComplex k false a c).d m) =
      (targetComplex k false a c).d (ontoTarget k false a c ha m) := by
  refine LinearMap.congr_fun (f := ontoTarget k false a c ha ∘ₗ (sourceComplex k false a c).d)
    (g := (targetComplex k false a c).d ∘ₗ ontoTarget k false a c ha)
    (source_ext ha (fun i t => ?_) fun i t => ?_) m <;>
    rw [LinearMap.comp_apply, LinearMap.comp_apply] <;>
    obtain ⟨i, hi⟩ := i <;> rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · rw [d_zeroTerm_up ha h, map_add, map_smul, ontoTarget_zero, ontoTarget_zero, ontoTarget_one,
      ontoZero, ontoZero, LinearMap.comp_apply, LinearMap.comp_apply,
      ontoOne_apply (show i < a by omega), d_targetTerm_up (show i < min a (c + 1) by omega),
      smul_smul, stepSign_mul_self, one_smul,
      targetUp_phiOne (show i < a by omega) (show i < c by omega), map_add]
  · rw [d_zeroTerm_last ha h, map_smul, ontoTarget_zero, ontoTarget_one, ontoZero,
      LinearMap.comp_apply]
    by_cases hia : i < a
    · obtain rfl : i = c := by omega
      rw [ontoOne_apply hia, smul_smul, stepSign_mul_self, one_smul,
        d_targetTerm_up (show i < min a (i + 1) by omega), targetUp_phiOne_top hia]
    · rw [ontoOne_eq_zero (i := ⟨i, hi⟩) (show a ≤ i by omega), smul_zero,
        d_targetTerm_last (show i = min a (c + 1) by omega)]
  · rw [d_oneTerm_up ha h, ontoTarget_one, ontoTarget_one,
      ontoOne_apply (i := ⟨i, hi⟩) (show i < a by omega), map_smul]
    rcases lt_or_eq_of_le (show i + 1 ≤ a by omega) with h' | h'
    · rw [ontoOne_apply h', d_targetTerm_up (show i + 1 < min a (c + 1) by omega),
        eq_neg_of_add_eq_zero_left (targetUp_phiTwo h' (show i < c by omega) t), map_neg,
        stepSign_succ, neg_smul, smul_neg]
    · rw [ontoOne_eq_zero h'.ge, d_targetTerm_last (show i + 1 = min a (c + 1) by omega),
        smul_zero]
  · rw [d_oneTerm_last ha h, map_zero, ontoTarget_one]
    by_cases hia : i < a
    · rw [ontoOne_apply hia, map_smul,
        d_targetTerm_last (show i + 1 = min a (c + 1) by omega), smul_zero]
    · rw [ontoOne_eq_zero (i := ⟨i, hi⟩) (show a ≤ i by omega), map_zero]

/-- **The projection commutes with the differentials.** -/
theorem ontoTarget_d (e : Bool) (ha : 0 < a) (m : (sourceComplex k e a c).carrier) :
    ontoTarget k e a c ha ((sourceComplex k e a c).d m) =
      (targetComplex k e a c).d (ontoTarget k e a c ha m) := by
  cases e
  exacts [ontoTarget_d_false ha m, ontoTarget_d_true ha m]

end Soergel.Singular
