/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidConjugation
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.ConvolutionClosure
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.FrameChange
import Canon.Lemmas.OblomkovRozansky.HyperTensorIso
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch

/-!
# The trace property of the homology of a closure

The homology of the closure of a convolution, with coefficients in an exterior power of the dual
of the tautological bundle, is the same for both orders of the two factors: it is computed on the
space of two framed factors glued cyclically, where the two frames can be exchanged.

## Main results

* `OblomkovRozansky.nonempty_closureHomology_convolution_comm`: the trace property.
* `OblomkovRozansky.nonempty_closureHomology_of_iso`: invariance under isomorphisms in the
  homotopy category.
* `OblomkovRozansky.braidHomology_conj_of_multiplicative`: conjugate braids have the same homology
  and writhe, when the factorization of a word is multiplicative and depends only on the braid.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace Braid

namespace OblomkovRozansky

variable {n : ℕ} (X Y : MixedFactorization (configurationSpace n 2) (potential n))

/-- The homology of the closure of a convolution, computed on the cyclically glued space. -/
theorem nonempty_closureHomology_convolution (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((invariantComplex (restrictToClosureObj (convolutionObj X Y))).tensorExteriorDual
        k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((cyclicObj (exteriorTwist k X) Y).cechModule (frameCover 0)).Homology Finset.univ
        (cochainDegree n 2 q t ε)) := by
  obtain ⟨e₁⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv
    (restrictToClosureObj (convolutionObj X Y)) q t ε k
  obtain ⟨e₂⟩ := nonempty_exteriorDual_twist (convolutionObj X Y) k (cochainDegree n 1 q t ε)
  obtain ⟨e₃⟩ := nonempty_projection X Y k (closureCover n) (cochainDegree n 1 q t ε)
  obtain ⟨e₄⟩ := nonempty_closureSwitch (convolutionObj (exteriorTwist k X) Y) (frameCover 1) q t ε
  obtain ⟨e₅⟩ := nonempty_convolutionClosure (exteriorTwist k X) Y q t ε
  exact ⟨((e₁.trans e₂).trans (e₃.trans e₄)).trans e₅⟩

/-- The homology of the closure of a convolution does not depend on the order of the factors. -/
theorem nonempty_closureHomology_convolution_comm (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((invariantComplex (restrictToClosureObj (convolutionObj X Y))).tensorExteriorDual
        k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj (convolutionObj Y X))).tensorExteriorDual
        k).Hypercohomology q t ε) := by
  obtain ⟨e₁⟩ := nonempty_closureHomology_convolution X Y k q t ε
  obtain ⟨e₂⟩ := nonempty_frameChange (exteriorTwist k X) Y q t ε
  obtain ⟨e₃⟩ := nonempty_cyclicSwap X Y k q t ε
  obtain ⟨e₄⟩ := nonempty_closureHomology_convolution Y X k q t ε
  exact ⟨(e₁.trans e₂).trans (e₃.trans e₄.symm)⟩

variable {X Y} in
/-- Isomorphic objects of the homotopy category have closures with the same homology. -/
theorem nonempty_closureHomology_of_iso
    (e : (homotopyClass n).obj X ≅ (homotopyClass n).obj Y) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology
        q t ε ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj Y)).tensorExteriorDual k).Hypercohomology q t ε) :=
  (nonempty_closureComplex_iso e).elim fun i => nonempty_hypercohomology_of_iso i k q t ε

/-- A factorization of words that is multiplicative and depends only on the braid gives conjugate
braids the same homology, with all the gradings and normalised by the writhe. -/
theorem braidHomology_conj_of_multiplicative
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (happ : ∀ w w', Nonempty ((homotopyClass n).obj (braidFactorization U P N (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (braidFactorization U P N w),
        (homotopyClass n).obj (braidFactorization U P N w'))))
    (heq : ∀ w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
        (homotopyClass n).obj (braidFactorization U P N w')))
    {β γ : BraidGroup n} {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = β)
    (hw' : BraidGroup.mk n (FreeGroup.mk w') = γ * β * γ⁻¹) :
    (∀ k ≤ n, ∀ (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U P N w' k q t ε)) ∧
    BraidGroup.exponentSum n (γ * β * γ⁻¹) = BraidGroup.exponentSum n β ∧
    let e := Multiplicative.toAdd (BraidGroup.exponentSum n β)
    let e' := Multiplicative.toAdd (BraidGroup.exponentSum n (γ * β * γ⁻¹))
    ∀ (j q t : ℤ) (ε : ZMod 2) (k k' : ℕ), k ≤ n → k' ≤ n →
      2 * (k : ℤ) = j - e + n - 1 → 2 * (k' : ℤ) = j - e' + n - 1 →
      Nonempty (BraidHomology U P N w k (q - e + n) t ε ≃ₗ[ℂ]
        BraidHomology U P N w' k' (q - e' + n) t ε) := by
  have h : ∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2),
      Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U P N w' k q t ε) :=
    fun k q t ε => nonempty_braidHomology_conj happ heq
      (fun A B => nonempty_closureHomology_convolution_comm A B k q t ε)
      (fun e => nonempty_closureHomology_of_iso e k q t ε) hw hw'
  refine ⟨fun k _ => h k, exponentSum_conj β γ, ?_⟩
  intro e e' j q t ε k k' _ _ hk hk'
  have he : e' = e := by simp only [e, e', exponentSum_conj]
  obtain rfl : k' = k := by omega
  rw [he]
  exact h k' (q - e + n) t ε

end OblomkovRozansky
