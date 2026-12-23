import Canon.Lemmas.Soergel.Singular.Split.Retract
import Canon.Lemmas.Soergel.Singular.Step.Degrees
import Canon.Lemmas.Soergel.Singular.Step.Differentials

/-!
# The crossing of colours `a` and `c + 1` as a retract of two crossings

The complex of a crossing of colours `a` and `c + 1`, over the blocks of sizes `c`, one and `a` at
the end, is a strict retract of the composite of the crossings of colours `a`, `c` and `a`, one,
restricted on the left to the variables of the crossing of colours `a` and `c + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.isStrictRetract_hi`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {e : Bool} {a c : ℕ}

theorem intoZero_targetGen_mem {i : ℕ} {d : ℤ} {ξ : MvPolynomial (Fin i) k}
    (hξ : MvPolynomial.IsWeightedHomogeneous (commonWeight i) ξ d) :
    intoZero k e a c i (commonValue k (targetPoly k SquareGen.common) ξ) ∈
      (sourceComplex k e a c).piece (d - termShift a (c + 1) e i) (termDegree e i) := by
  by_cases h : i ≤ min a c
  · rw [intoZero_apply h]
    have hm := sourceSingleZero_mem (e := e) (⟨i, by omega⟩ : Fin (min a c + 1))
      (psiOne_free_mem (show i ≤ c by omega) hξ)
    convert hm using 2 <;> cases e <;> simp [termShift, termDegree] <;> ring
  · rw [intoZero_eq_zero (by omega)]
    exact zero_mem _

theorem intoOne_targetGen_mem {i : ℕ} (hia : i < a) (hic : i ≤ c) {d : ℤ}
    {ξ : MvPolynomial (Fin (i + 1)) k}
    (hξ : MvPolynomial.IsWeightedHomogeneous (commonWeight (i + 1)) ξ d) :
    intoOne k e a c i (commonValue k (targetPoly k SquareGen.common) ξ) ∈
      (sourceComplex k e a c).piece (d - termShift a (c + 1) e (i + 1))
        (termDegree e (i + 1)) := by
  rw [intoOne_apply hia hic]
  refine Submodule.smul_mem _ _ ?_
  have hm := sourceSingleOne_mem (e := e) (⟨i, by omega⟩ : Fin (min a c + 1))
    (Nat.zero_lt_of_lt hia) (psiTwo_free_mem hia hic hξ)
  convert hm using 2 <;> cases e <;> simp [termShift, termDegree] <;> ring

theorem intoSource_targetGen_mem (v : TargetIndex a c) :
    intoSource k e a c (targetGen k e v) ∈
      (sourceComplex k e a c).piece (targetGenDegree e v) (termDegree e v.1) := by
  obtain ⟨⟨i, hi⟩, ν⟩ := v
  rw [targetGen, intoSource_single]
  have hξ := MvPolynomial.isWeightedHomogeneous_monomial (commonWeight i) ν (1 : k)
    (rfl : Finsupp.weight (commonWeight i) ν = _)
  cases i with
  | zero => exact intoZero_targetGen_mem hξ
  | succ i =>
    exact add_mem (intoZero_targetGen_mem hξ) (intoOne_targetGen_mem (by omega) (by omega) hξ)

theorem ontoTarget_sourceGenerator_mem (ha : 0 < a) (v : SourceIndex a c) :
    ontoTarget k e a c ha (sourceGenerator k e a c ha v) ∈ (targetComplex k e a c).piece
      (2 * v.2.2.1 + Finsupp.weight (commonWeight (v.1 : ℕ)) v.2.2.2 - termShift a c e v.1 -
        termShift a 1 e v.2.1.toNat)
      (termDegree e v.1 + termDegree e v.2.1.toNat) := by
  obtain ⟨i, b, m, ν⟩ := v
  have hξ := MvPolynomial.isWeightedHomogeneous_monomial (commonWeight (i : ℕ)) ν (1 : k)
    (rfl : Finsupp.weight (commonWeight (i : ℕ)) ν = _)
  cases b
  · rw [sourceGenerator, cond_false, ontoTarget_zero, ontoZero, LinearMap.comp_apply]
    have hm := targetSingle_mem (e := e) (i := (⟨i, by omega⟩ : Fin (min a (c + 1) + 1)))
      (phiOne_free_mem (show (i : ℕ) ≤ c by omega) m hξ)
    convert hm using 2 <;> cases e <;> simp [termShift, termDegree] <;> ring
  · rw [sourceGenerator, cond_true, ontoTarget_one]
    by_cases h : (i : ℕ) < a
    · rw [ontoOne_apply h]
      refine Submodule.smul_mem _ _ ?_
      have hm := targetSingle_mem (e := e) (i := (⟨i + 1, by omega⟩ : Fin (min a (c + 1) + 1)))
        (phiTwo_free_mem h (show (i : ℕ) ≤ c by omega) m hξ)
      convert hm using 2 <;> cases e <;> simp [termShift, termDegree] <;> ring
    · rw [ontoOne_eq_zero (i := i) (show a ≤ (i : ℕ) by omega)]
      exact zero_mem _

/-- **The crossing of colours `a` and `c + 1` is a strict retract of two crossings in a row.** -/
theorem isStrictRetract_hi (e : Bool) (a c : ℕ) (ha : 1 ≤ a) (_hc : 1 ≤ c) :
    IsStrictRetract (Split.targetHi k e a c 1) (Split.sourceHi k e a c 1) := by
  rw [targetHi_eq, sourceHi_eq]
  refine ⟨ontoTarget k e a c ha, intoSource k e a c, ?_, ?_, ontoTarget_d e ha,
    intoSource_d e ha, ontoTarget_intoSource ha⟩
  · exact IsBimodHom.of_generators (ontoTarget_xl ha) (ontoTarget_xr ha)
      (sourceGenerator k e a c ha) _ _ (sourceGenerator_mem ha)
      (ontoTarget_sourceGenerator_mem ha) (mem_span_sourceGenerator ha)
  · exact IsBimodHom.of_generators intoSource_xl intoSource_xr (targetGen k e) _ _
      targetGen_mem intoSource_targetGen_mem target_spanning

end Soergel.Singular
