/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingRelations
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations

/-!
# Products of two negative crossings

A product of two negative crossings resolves the forms on its image, given the presentation of the
fibre by the equation of the second and a transfer. Two products resolving the forms on images with
the same vanishing functions and the same action are isomorphic up to homotopy.

## Main results

* `OblomkovRozansky.exists_isResolvedBy_crossings`.
-/

noncomputable section

open MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

/-- The equations of a crossing do not depend on the `Y`'s. -/
theorem crossingRow_eq_of_eq (i : Fin (n - 1)) (a : Root n 2)
    ⦃w w' : (configurationSpace n 2).Point⦄ (hX : w.X = w'.X) (hg : w.g = w'.g) :
    crossingRow i a w = crossingRow i a w' := by
  simp [crossingRow, unitRow, framedX, transition, hX, hg]

/-- The graph closure of a crossing does not depend on the `Y`'s. -/
theorem mem_crossingLocus_of_eq {i : Fin (n - 1)} ⦃w w' : (configurationSpace n 2).Point⦄
    (hX : w.X = w'.X) (hg : w.g = w'.g) (h : w ∈ crossingLocus i) : w' ∈ crossingLocus i :=
  fun a => (crossingRow_eq_of_eq i a hX hg).symm.trans (h a)

/-- On the graph closure of a crossing `X` is upper triangular in the first frame. -/
theorem framedX_eq_zero_of_mem_crossingLocus {i : Fin (n - 1)}
    {w : (configurationSpace n 2).Point} (hw : w ∈ crossingLocus i) {k l : Fin n} (h : l < k) :
    framedX w k l = 0 :=
  (forall_crossingRow_eq_zero_iff.1 hw).1 k l h

/-- On the graph closure of a crossing `X` is upper triangular in the second frame. -/
theorem conj_eq_zero_of_mem_crossingLocus {i : Fin (n - 1)}
    {w : (configurationSpace n 2).Point} (hw : w ∈ crossingLocus i) {k l : Fin n} (h : l < k) :
    (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0 := by
  obtain ⟨hX, hlow, hf⟩ := forall_crossingRow_eq_zero_iff.1 hw
  have e : ((w.g 1)⁻¹).val * w.X * (w.g 1).val =
      transitionInv w * framedX w * transition w := by
    simp [transitionInv, transition, framedX, Matrix.mul_assoc]
  rw [e]
  exact crossing_conj_apply_eq_zero (leftStrand_covBy_rightStrand i) hX hlow hf
    (transitionInv_mul_transition w) h

/-- **A product of two negative crossings resolves the forms on its image.** -/
theorem exists_isResolvedBy_crossings {i j : Fin (n - 1)}
    {P Q : MixedFactorization (configurationSpace n 2) (potential n)}
    (hP : IsNegativeCrossing i P) (hQ : IsNegativeCrossing j Q)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus (crossingLocus i) j)
      (equationLocus (crossingLocus i) j) fun _ : Fin 1 => fibreEquation j)
    {W : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hW : ∀ w ∈ W, potential n w = 0) {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
    (htransfer : ∀ ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ,
      (∀ x v, ρ x v =
        (crossingBottomCharacter i
            ((1 : GL (Fin n) ℂ), restrictTorus n (proj12 n).copies x.1) : ℂ) *
          ((x.2 : ℤ) : ℂ) ^ (lowerCount n + 1) * ((x.1.2.2 * x.1.2.1 : ℂˣ) : ℂ) *
          (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v) →
      ∃ f : (configurationSpace n 2).LocusForms W ℂ →ₗ[ℂ]
          (proj13 n).locusInvariants (equationLocus (crossingLocus i) j) ρ,
        IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction W ψ)
          ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) j) ρ)
          ((configurationSpace n 2).locusOperator W 0)
          ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f) :
    ∃ C : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty (C ≅ convolutionObj P Q) ∧
      C.IsResolvedBy ((configurationSpace n 2).locusAction W ψ)
        ((configurationSpace n 2).locusOperator W 0) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_crossingRow (i := i)
  have hP' : IsKoszulStabilisation
      (fun a => ((⟨crossingRow i a, crossingRow_mem i a⟩ :
        (configurationSpace n 2).leftInvariants) : (configurationSpace n 2).Point → ℂ))
      (crossingRowWeight i) (fun s => crossingBottomCharacter i s) (lowerCount n + 1) P := by
    rw [coe_crossingBottomCharacter]
    exact hP
  exact exists_isResolvedBy_step hP' (crossingRowWeight_scalingElement i)
    (fun a g => (congrFun (coe_crossingRowCharacter i a) _).symm.trans
      ((crossingRowCharacter_mem i a).1 g))
    (crossingBottomCharacter_mem i).1 hl (crossingRow_eq_of_eq i) hQ mem_crossingLocus_of_eq
    (fun _ hw _ _ h => framedX_eq_zero_of_mem_crossingLocus hw h)
    (fun _ hw _ _ h => conj_eq_zero_of_mem_crossingLocus hw h) hPe hW htransfer

end OblomkovRozansky
