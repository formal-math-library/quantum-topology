/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.StepObjects
import Canon.Lemmas.OblomkovRozansky.MarkovBraid
import Canon.OblomkovRozansky.BraidFactorization

/-!
# The induction over the letters of a word on the last strands

A word on the last `n` of `n + 1` strands behaves against every factorisation as the word of rank
`n` on the locus of the last strands, once the unit does, the closure of a convolution can be
rotated, a convolution unfolds to three copies on either side and the two sides of one crossing
agree there: the first letter is rotated to the other factor, and comes back in rank `n`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.isBlockInduced_word`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- A convolution with a factorisation of rank `n + 1` can be moved to the other factor. -/
def CanRotate (n : ℕ) : Prop :=
  ∀ (X Y Z : MixedFactorization (configurationSpace n 2) (potential n)) (q t : ℤ)
    (ε : ZMod 2),
    Nonempty (((cyclicObj (convolutionObj X Y) Z).cechModule (frameCover 1)).Homology Finset.univ
        (cochainDegree n 2 q t ε) ≃ₗ[ℂ]
      ((cyclicObj Y (convolutionObj Z X)).cechModule (frameCover 1)).Homology Finset.univ
        (cochainDegree n 2 q t ε))

/-- A convolution on the side of rank `n + 1` unfolds to three copies. -/
def CanUnfoldRight (n : ℕ) : Prop :=
  ∀ (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E G : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (q t : ℤ)
    (ε : ZMod 2),
    Nonempty (((blockTrace X (convolutionObj E G)).cechModule (strandsCover n)).Homology
        Finset.univ (cochainDegree (n + 1) 2 q t ε) ≃ₗ[ℂ]
      ((blockThree X E G).cechModule (threeCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε))

/-- A convolution on the side of rank `n` unfolds to a middle frame. -/
def CanUnfoldLeft (n : ℕ) : Prop :=
  ∀ (G X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (q t : ℤ)
    (ε : ZMod 2),
    Nonempty (((blockTrace (convolutionObj G X) E).cechModule (strandsCover n)).Homology
        Finset.univ (cochainDegree (n + 1) 2 q t ε) ≃ₗ[ℂ]
      ((blockMid G X E).cechModule (midCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε))

/-- A crossing of rank `n` and the crossing of rank `n + 1` one strand further agree on three
copies. -/
def Agree (G : MixedFactorization (configurationSpace n 2) (potential n))
    (G' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) : Prop :=
  ∀ (X : MixedFactorization (configurationSpace n 2) (potential n))
    (E : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (q t : ℤ)
    (ε : ZMod 2),
    Nonempty (((blockMid G X E).cechModule (midCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε) ≃ₗ[ℂ]
      ((blockThree X E G').cechModule (threeCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε))

/-- The first letter of a word. -/
theorem IsBlockInduced.convolution (hR : CanRotate (n + 1)) (hr : CanUnfoldRight n)
    (hl : CanUnfoldLeft n) {X' G' : MixedFactorization (configurationSpace (n + 1) 2)
      (potential (n + 1))}
    {X G : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : IsBlockInduced X' X) (hG : Agree G G') :
    IsBlockInduced (convolutionObj G' X') (convolutionObj G X) := fun E q t ε => by
  obtain ⟨e₁⟩ := hR G' X' E q t ε
  obtain ⟨e₂⟩ := h (convolutionObj E G') q t ε
  obtain ⟨e₃⟩ := hr X E G' q t (ε + n)
  obtain ⟨e₄⟩ := hG X E q t (ε + n)
  obtain ⟨e₅⟩ := hl G X E q t (ε + n)
  exact ⟨(e₁.trans e₂).trans (e₃.trans (e₄.symm.trans e₅.symm))⟩

/-- **A word on the last strands.** -/
theorem isBlockInduced_word (hR : CanRotate (n + 1)) (hr : CanUnfoldRight n)
    (hl : CanUnfoldLeft n)
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    {U' : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
    {P' N' : Fin n → MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}
    (hU : IsBlockInduced U' U)
    (hP : ∀ i : Fin (n - 1), Agree (P i) (P' ⟨i.val + 1, by omega⟩))
    (hN : ∀ i : Fin (n - 1), Agree (N i) (N' ⟨i.val + 1, by omega⟩))
    (v : List (Fin (n - 1) × Bool)) :
    IsBlockInduced (braidFactorization (n := n + 1) U' P' N' (lastStrandsWord v))
      (braidFactorization U P N v) := by
  induction v with
  | nil => exact hU
  | cons a v ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · exact ih.convolution hR hr hl (hN i)
    · exact ih.convolution hR hr hl (hP i)

end OblomkovRozansky.Markov
