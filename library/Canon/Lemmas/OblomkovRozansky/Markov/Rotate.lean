/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.OblomkovRozansky.CyclicSwap
import Canon.Lemmas.OblomkovRozansky.Markov.Induction
import Canon.Lemmas.OblomkovRozansky.TraceInvariance

/-!
# A convolution moved around the closure

The cyclic product of a convolution and a third factorisation is the closure of the convolution of
all three, so by associativity the cyclic product of the second factor and the convolution of the
other two.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.canRotate`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The closure of a convolution is the cyclic product seen from the first frame. -/
theorem nonempty_closureCech_convolution
    (A B : MixedFactorization (configurationSpace n 2) (potential n)) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (((restrictToClosureObj (convolutionObj A B)).cechModule (closureCover n)).Homology
        Finset.univ (cochainDegree n 1 q t ε) ≃ₗ[ℂ]
      ((cyclicObj A B).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  obtain ⟨e₁⟩ := nonempty_closureSwitch (convolutionObj A B) (frameCover 1) q t ε
  obtain ⟨e₂⟩ := nonempty_convolutionClosure A B q t ε
  exact ⟨e₁.trans e₂⟩

/-- **A convolution can be moved around the closure.** -/
theorem canRotate (n : ℕ) : CanRotate n := fun X Y Z q t ε => by
  obtain ⟨e₁⟩ := nonempty_cyclicObj_exchange (convolutionObj X Y) Z q t ε
  obtain ⟨e₂⟩ := nonempty_closureCech_convolution Z (convolutionObj X Y) q t ε
  let a : (homotopyClass n).obj (convolutionObj (convolutionObj Z X) Y) ≅
      (homotopyClass n).obj (convolutionObj Z (convolutionObj X Y)) :=
    (homotopyClass n).mapIso (associatorConstant Z X Y).iso
  obtain ⟨e₃⟩ := EquivariantFactorization.nonempty_cechHomology_of_iso
    ((restrictToClosure n).mapIso a) (closureCover n) (cochainDegree n 1 q t ε)
  obtain ⟨e₄⟩ := nonempty_closureCech_convolution (convolutionObj Z X) Y q t ε
  obtain ⟨e₅⟩ := nonempty_cyclicObj_exchange Y (convolutionObj Z X) q t ε
  exact ⟨(e₁.trans e₂.symm).trans ((e₃.symm.trans e₄).trans e₅.symm)⟩

end OblomkovRozansky.Markov
