/-
Exact witnesses that words are not trivial, and parities of words.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Representation

/-!
# Gaps of words

A word that acts nontrivially moves one of the sixteen coordinates of the images of the unit
vectors; the square of that difference is a positive exact number.  The parity of a word for
listed parities of the generators is a sum modulo two.

## Main definitions

* `LowDimensionalTopology.Exact.wordGap`, `LowDimensionalTopology.Exact.wordParity`.

## Main results

* `LowDimensionalTopology.Exact.Realizes.ne_one_of_wordGap`,
  `LowDimensionalTopology.Exact.Realizes.exists_wordGap_pos`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The sixteen differences of a word and the identity on the unit vectors. -/
def wordDiffs (P : Presentation) (Ms : List Mat) (w : GenWord) : List Num :=
  (columns unitMat).flatMap fun a => eqObligations (applyWord Ms (trim P.1 w) a.1) a.1

/-- The square of one of the differences. -/
def wordGap (P : Presentation) (Ms : List Mat) (w : GenWord) (i : ℕ) : Num :=
  numMul ((wordDiffs P Ms w).getD i (numConst 0 0)) ((wordDiffs P Ms w).getD i (numConst 0 0))

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}
    {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- The differences of a word vanish exactly when it acts trivially. -/
theorem Realizes.wordDiffs_eq_zero_iff (h : Realizes θ P Ms ρ) (w : GenWord) :
    (∀ x ∈ wordDiffs P Ms w, numVal θ x = 0) ↔ ρ (listedVal P w) = 1 := by
  have hcol : (∀ x ∈ wordDiffs P Ms w, numVal θ x = 0) ↔
      ∀ a ∈ columns unitMat, linearRep (ρ (listedVal P w)) (vecVal θ a.1) = vecVal θ a.1 := by
    simp only [wordDiffs, List.mem_flatMap]
    refine ⟨fun hz a ha => ?_, fun hv x ⟨a, ha, hx⟩ => ?_⟩
    · rw [h.linearRep_word]
      exact eqObligations_iff.1 fun x hx => hz x ⟨a, ha, hx⟩
    · exact eqObligations_iff.2 (by rw [← h.linearRep_word]; exact hv a ha) x hx
  rw [hcol]
  refine ⟨fun hv => linearRep_injective ?_, fun h1 a _ => by
    rw [h1, map_one, one_apply_eq_self]⟩
  simp only [columns, unitMat, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true] at hv
  obtain ⟨u₀, u₁, u₂, u₃⟩ := vecVal_unitVecs θ
  rw [u₀, u₁, u₂, u₃] at hv
  rw [map_one]
  exact ext_unit hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

/-- **A positive gap shows that a word is not trivial.** -/
theorem Realizes.ne_one_of_wordGap (h : Realizes θ P Ms ρ) {w : GenWord} {i : ℕ}
    (hi : 0 < numVal θ (wordGap P Ms w i)) : listedVal P w ≠ 1 := fun h1 => by
  have hz := (h.wordDiffs_eq_zero_iff w).2 (by rw [h1, map_one])
  have h0 : numVal θ ((wordDiffs P Ms w).getD i (numConst 0 0)) = 0 := by
    rcases lt_or_ge i (wordDiffs P Ms w).length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hz _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ hge]
      simp
  rw [wordGap, numVal_mul, h0, mul_zero] at hi
  exact lt_irrefl _ hi

/-- **A word that is not trivial has a positive gap** under a faithful representation. -/
theorem Realizes.exists_wordGap_pos (h : Realizes θ P Ms ρ) (hρ : Function.Injective ρ)
    {w : GenWord} (hw : listedVal P w ≠ 1) : ∃ i, 0 < numVal θ (wordGap P Ms w i) := by
  by_contra hall
  push Not at hall
  refine hw (hρ (((h.wordDiffs_eq_zero_iff w).1 fun x hx => ?_).trans (map_one ρ).symm))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := hall i
  rw [wordGap, numVal_mul, List.getD_eq_getElem _ _ hi] at this
  exact mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))

/-- The parity of a word for listed parities of the generators. -/
def wordParity (s : List Bool) (w : GenWord) : Bool :=
  w.foldr (fun p b => xor (s.getD p.1 false) b) false

/-- Parities add over concatenations. -/
theorem wordParity_append (s : List Bool) (u v : GenWord) :
    wordParity s (u ++ v) = xor (wordParity s u) (wordParity s v) := by
  induction u with
  | nil => simp [wordParity]
  | cons p u ih =>
    rw [show wordParity s (p :: u ++ v) = xor (s.getD p.1 false) (wordParity s (u ++ v)) from rfl,
      ih, show wordParity s (p :: u) = xor (s.getD p.1 false) (wordParity s u) from rfl,
      Bool.xor_assoc]

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The differences are primitive recursive. -/
theorem primrec_wordDiffs :
    Primrec fun z : (Presentation × List Mat) × GenWord => wordDiffs z.1.1 z.1.2 z.2 :=
  primrec_relatorObligations

/-- The gaps are primitive recursive. -/
theorem primrec_wordGap :
    Primrec fun z : ((Presentation × List Mat) × GenWord) × ℕ =>
      wordGap z.1.1.1 z.1.1.2 z.1.2 z.2 :=
  have h : Primrec fun z : ((Presentation × List Mat) × GenWord) × ℕ =>
      (wordDiffs z.1.1.1 z.1.1.2 z.1.2).getD z.2 (numConst 0 0) :=
    (list_getD (numConst 0 0)).comp (primrec_wordDiffs.comp fst) snd
  primrec_numMul.comp h h

/-- The parity is primitive recursive. -/
theorem primrec_wordParity : Primrec₂ wordParity :=
  (list_foldr snd (Primrec.const false)
    ((Primrec.dom_bool₂ xor).comp
      ((list_getD false).comp (fst.comp fst) (fst.comp (fst.comp snd))) (snd.comp snd)).to₂).to₂

end Computability

end LowDimensionalTopology.Exact
