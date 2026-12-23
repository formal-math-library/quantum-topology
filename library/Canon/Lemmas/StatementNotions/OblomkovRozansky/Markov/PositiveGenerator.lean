/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.FactorizationRelations
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology

/-!
# The generator of two strands has no homology in exterior degree two

By the positive kink it is the homology of one strand in exterior degree two, where the bundle has
nothing.

## Main results

* `OblomkovRozansky.Markov.subsingleton_homology_positiveGenerator`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid
open scoped TensorProduct

namespace OblomkovRozansky.Markov

/-- The hypercohomology of a complex without sections vanishes. -/
theorem subsingleton_hypercohomology_of_carrier {n : ℕ} (Q : PeriodicComplex n)
    [Subsingleton Q.carrier] (q t : ℤ) (ε : ZMod 2) : Subsingleton (Q.Hypercohomology q t ε) := by
  have : ∀ J, Subsingleton (Q.Local J) := fun J => ⟨fun x y => by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      induction y using LocalizedModule.induction_on with
      | h m' s' => exact (LocalizedModule.mk_eq).2 ⟨1, Subsingleton.elim _ _⟩⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- Every word of `σ` on two strands has no homology in exterior degree two. -/
theorem subsingleton_homology_positiveGenerator
    {U : MixedFactorization (configurationSpace 2 2) (potential 2)}
    {P N : Fin (2 - 1) → MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hU : IsUnitFactorization U) (hP : ∀ i, IsPositiveCrossing i (P i))
    (hN : ∀ i, IsNegativeCrossing i (N i)) {w : List (Fin (2 - 1) × Bool)}
    (hw : BraidGroup.mk 2 (FreeGroup.mk w) = BraidGroup.σ (n := 2) (0 : Fin 1))
    (q t : ℤ) (ε : ZMod 2) : Subsingleton (BraidHomology U P N w 2 q t ε) := by
  obtain ⟨-, -, -, -, -, hwd⟩ := braidFactorization_relations hU hP hN
  obtain ⟨a⟩ := (hwd w [((0 : Fin 1), true)] hw).1
  obtain ⟨b⟩ := nonempty_closureHomology_of_iso a 2 q t ε
  obtain ⟨c⟩ := homology_positiveKink (m := 0) (isUnitFactorization_unitMatrixFactorization 1)
    (isPositiveCrossing_positiveCrossingFactorization (n := 1))
    (isNegativeCrossing_negativeCrossingFactorization (n := 1)) hU hP hN [] 2 (q - 3) (t - 1) ε
  rw [show q - 3 + (2 * ((0 : ℕ) : ℤ) + 3) = q by simp, sub_add_cancel, add_zero] at c
  let R := (closureComplex (braidFactorization (n := 1) (unitMatrixFactorization 1)
    positiveCrossingFactorization negativeCrossingFactorization [])).tensorExteriorDual 2
  have : Subsingleton (⋀[ℂ]^2 (Module.Dual ℂ (Fin 1 → ℂ))) :=
    Module.finrank_zero_iff.1 (by
      rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
      rfl)
  have : Subsingleton R.carrier := inferInstanceAs (Subsingleton
    ((closureComplex (braidFactorization (n := 1) (unitMatrixFactorization 1)
      positiveCrossingFactorization negativeCrossingFactorization [])).carrier ⊗[ℂ] _))
  have := subsingleton_hypercohomology_of_carrier R (q - 3) (t - 1) ε
  have h1 : Subsingleton (BraidHomology (n := 1) (unitMatrixFactorization 1)
      positiveCrossingFactorization negativeCrossingFactorization [] 2 (q - 3) (t - 1) ε) := this
  have h2 := c.toEquiv.subsingleton
  simp only [List.map_nil, List.nil_append, add_zero] at h2
  have h3 : Subsingleton (BraidHomology (n := 2) U P N [((0 : Fin 1), true)] 2 q t ε) := h2
  exact @Equiv.subsingleton _ _ b.toEquiv h3

end OblomkovRozansky.Markov

end
