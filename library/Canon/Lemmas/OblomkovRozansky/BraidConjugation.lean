/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.BraidFactorization
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Braid.ExponentSum

/-!
# Conjugation of braids, from the trace property

If the factorization of a word is multiplicative and depends only on the braid, up to isomorphism
in the homotopy category, then any function of an object that takes equal values on isomorphic
objects and on the two orders of a convolution takes equal values on conjugate braids.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.nonempty_braidHomology_conj`: conjugate braids have the same homology.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}

/-- Conjugate braids have the same homology, given the multiplicativity, the trace property and
invariance under isomorphisms. -/
theorem nonempty_braidHomology_conj
    (happ : ∀ w w', Nonempty ((homotopyClass n).obj (braidFactorization U P N (w ++ w')) ≅
      (convolution n).obj ((homotopyClass n).obj (braidFactorization U P N w),
        (homotopyClass n).obj (braidFactorization U P N w'))))
    (heq : ∀ w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      Nonempty ((homotopyClass n).obj (braidFactorization U P N w) ≅
        (homotopyClass n).obj (braidFactorization U P N w')))
    {k : ℕ} {q t : ℤ} {ε : ZMod 2}
    (htrace : ∀ A B : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (((invariantComplex (restrictToClosureObj (convolutionObj A B))).tensorExteriorDual
          k).Hypercohomology q t ε ≃ₗ[ℂ]
        ((invariantComplex (restrictToClosureObj (convolutionObj B A))).tensorExteriorDual
          k).Hypercohomology q t ε))
    (hiso : ∀ {A B : MixedFactorization (configurationSpace n 2) (potential n)},
      ((homotopyClass n).obj A ≅ (homotopyClass n).obj B) → Nonempty
        (((invariantComplex (restrictToClosureObj A)).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
          ((invariantComplex (restrictToClosureObj B)).tensorExteriorDual k).Hypercohomology q t ε))
    {β γ : BraidGroup n} {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = β)
    (hw' : BraidGroup.mk n (FreeGroup.mk w') = γ * β * γ⁻¹) :
    Nonempty (BraidHomology U P N w k q t ε ≃ₗ[ℂ] BraidHomology U P N w' k q t ε) := by
  obtain ⟨g, rfl⟩ : ∃ g, BraidGroup.mk n (FreeGroup.mk g) = γ := by
    obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective n γ
    obtain ⟨g, rfl⟩ := Quot.exists_rep y
    exact ⟨g, rfl⟩
  obtain ⟨a⟩ := happ g (w ++ FreeGroup.invRev g)
  obtain ⟨b⟩ := happ (w ++ FreeGroup.invRev g) g
  obtain ⟨c⟩ := heq w' (g ++ (w ++ FreeGroup.invRev g)) (by
    rw [hw', ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, hw, ← mul_assoc,
      ← FreeGroup.inv_mk, map_inv])
  obtain ⟨d⟩ := heq w ((w ++ FreeGroup.invRev g) ++ g) (by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, ← FreeGroup.inv_mk, map_inv,
      inv_mul_cancel_right])
  obtain ⟨h₁⟩ := hiso (c ≪≫ a)
  obtain ⟨h₂⟩ := hiso (d ≪≫ b)
  obtain ⟨h₃⟩ := htrace (braidFactorization U P N g)
    (braidFactorization U P N (w ++ FreeGroup.invRev g))
  exact ⟨h₂.trans (h₃.symm.trans h₁.symm)⟩

/-- Conjugation keeps the exponent sum. -/
theorem exponentSum_conj (β γ : BraidGroup n) :
    BraidGroup.exponentSum n (γ * β * γ⁻¹) = BraidGroup.exponentSum n β := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

end OblomkovRozansky
