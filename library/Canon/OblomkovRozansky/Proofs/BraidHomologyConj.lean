/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BraidWeights
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CommutingSupport
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordProduct
import Canon.OblomkovRozansky.Statements

/-!
# Proof that conjugate braids have the same homology

The homology of a closure is supported on the commuting locus, the product of the letters of a word
is multiplicative and depends only on the braid, and the homology of the closure of a convolution
of two factorizations does not depend on their order.

## Main results

* `OblomkovRozansky.braidHomology_conj_proved`
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

/-- Conjugate braids have the same homology `braidHypercohomology`. -/
theorem nonempty_braidHypercohomology_conj {n : ℕ} (β γ : BraidGroup n) (k : ℕ) (q t : ℤ)
    (ε : ZMod 2) : Nonempty (braidHypercohomology β k q t ε ≃ₗ[ℂ]
      braidHypercohomology (γ * β * γ⁻¹) k q t ε) := by
  obtain ⟨w, rfl⟩ := exists_braidWord β
  obtain ⟨w', hw'⟩ := exists_braidWord (γ * BraidGroup.mk n (FreeGroup.mk w) * γ⁻¹)
  obtain ⟨-, -, -, -, happ, hwd⟩ :=
    braidFactorization_relations (isUnitFactorization_unitMatrixFactorization n)
      isPositiveCrossing_positiveCrossingFactorization
      isNegativeCrossing_negativeCrossingFactorization
  obtain ⟨a⟩ := nonempty_braidHypercohomology_mk w k q t ε
  obtain ⟨b⟩ := nonempty_braidHomology_conj happ (fun v v' h => (hwd v v' h).1)
    (fun A B => nonempty_closureHomology_convolution_comm A B k q t ε)
    (fun e => nonempty_closureHomology_of_iso e k q t ε) rfl hw'
  obtain ⟨c⟩ := nonempty_braidHypercohomology_mk w' k q t ε
  rw [← hw']
  exact ⟨(a.trans b).trans c.symm⟩

/-- **The homology of a braid is supported on the commuting locus, and conjugate braids have the
same homology.**

Route: the homology of a braid is that of the braid factorization of any of its words
(`FurtherNotions.OblomkovRozansky.nonempty_weight_equiv`,
`OblomkovRozansky.nonempty_braidHypercohomology_mk`), which depends only on the braid by
`OblomkovRozansky.braidFactorization_relations`, from
`OblomkovRozansky.nonempty_iso_convolutionObj_positive_negative`,
`OblomkovRozansky.nonempty_iso_convolutionObj_negative_positive` and, for the inverse crossings,
`OblomkovRozansky.nonempty_iso_far` and `OblomkovRozansky.nonempty_iso_cubic`.  The passage of the
source from the reduced space to framed configurations is
`OblomkovRozansky.nonempty_closureSwitch` and `OblomkovRozansky.nonempty_convolutionClosure`, its
cyclic symmetry `OblomkovRozansky.nonempty_cyclicSwap`, and its identification of the bundles of
the frames `OblomkovRozansky.nonempty_exteriorDual_twist` and
`OblomkovRozansky.nonempty_projection`.  Either frame gives the same homology, as the conditions on
the two agree where the null-homotopic functions vanish (pp. 96, 97 and 99 of the source):
`OblomkovRozansky.nonempty_frameChange`.
Departure: the cyclic symmetry is used for two factors only, a conjugate being the convolution of
`γ` and `β γ⁻¹` in either order.  The support is
`OblomkovRozansky.isSupportedOnCommutingLocus_closureComplex`: the entries of `[X, Y]` have null
homotopies (`OblomkovRozansky.isNullScalar_commutator`), so their powers kill the homology; no
Koszul resolution of the commuting locus is used. -/
theorem braidHomology_conj_proved (n : ℕ) (β γ : BraidGroup n) :
    (FurtherTheory.braidSheafComplex β).IsSupportedOnCommutingLocus ∧
    (∀ k ≤ n, ∀ (i : ℤ × ℤ) (ε : ZMod 2),
      Nonempty (FurtherTheory.unshiftedHypercohomology β k ε i ≃ₗ[ℂ]
        FurtherTheory.unshiftedHypercohomology (γ * β * γ⁻¹) k ε i)) ∧
    BraidGroup.exponentSum n (γ * β * γ⁻¹) = BraidGroup.exponentSum n β ∧
    ∀ (k q t : ℤ) (ε : ZMod 2),
      Nonempty (FurtherTheory.normalisedBraidHomology β k q t ε ≃ₗ[ℂ]
        FurtherTheory.normalisedBraidHomology (γ * β * γ⁻¹) k q t ε) := by
  have hexp := exponentSum_conj β γ
  have key : ∀ (m : ℕ) (ε : ZMod 2) (i : ℤ × ℤ), Nonempty
      (FurtherTheory.unshiftedHypercohomology β m ε i ≃ₗ[ℂ]
        FurtherTheory.unshiftedHypercohomology (γ * β * γ⁻¹) m ε i) := by
    intro m ε i
    obtain ⟨a⟩ := FurtherNotions.OblomkovRozansky.nonempty_weight_equiv β m ε i.1 i.2
    obtain ⟨b⟩ := FurtherNotions.OblomkovRozansky.nonempty_weight_equiv (γ * β * γ⁻¹) m ε
      i.1 i.2
    rw [hexp] at b
    obtain ⟨c⟩ := nonempty_braidHypercohomology_conj β γ m _ _ ε
    exact ⟨(a.trans c).trans b.symm⟩
  obtain ⟨s⟩ := FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_iso β
  refine ⟨(isSupportedOnCommutingLocus_closureComplex _).of_iso s, fun k _ i ε => key k ε i, hexp,
    fun k q t ε => ?_⟩
  unfold FurtherTheory.normalisedBraidHomology
  rw [hexp]
  dsimp only
  have step : ∀ (c : Prop) [Decidable c] (A B Z : ModuleCat.{0} ℂ), (c → Nonempty (A ≃ₗ[ℂ] B)) →
      Nonempty ((if c then A else Z : ModuleCat.{0} ℂ) ≃ₗ[ℂ]
        (if c then B else Z : ModuleCat.{0} ℂ)) := by
    intro c _ A B Z h
    by_cases hc : c
    · rw [if_pos hc, if_pos hc]; exact h hc
    · rw [if_neg hc, if_neg hc]; exact ⟨LinearEquiv.refl ℂ _⟩
  exact step _ _ _ _ fun _ => key _ ε _

end OblomkovRozansky
