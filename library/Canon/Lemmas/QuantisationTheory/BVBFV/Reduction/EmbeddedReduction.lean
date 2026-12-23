/-
Embeddings of complexes of residual fields that keep the classes are reductions.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.EmbeddingLaws

/-!
# Embeddings of residual fields that keep the classes

If the map of residual fields that a matrix gives keeps the degree and the odd symplectic form,
commutes with the differentials and sends closed `A`-fields to closed fields of the same class, then
the matrix exhibits a smaller space of residual fields.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_of_vecMul`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  {M : Bool → W'.Res → W.Res → ℝ}

/-- **Embeddings of complexes of residual fields that keep the classes are reductions.** -/
theorem isResidualReduction_of_vecMul [Nonempty ι]
    (hmem : ∀ g, ∀ x ∈ residualPart W' ι g, x ᵥ* reductionMatrix W W' ι M ∈ residualPart W ι g)
    (hform : ∀ g h, ∀ x ∈ residualPart W' ι g, ∀ y ∈ residualPart W' ι h,
      coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M) (y ᵥ* reductionMatrix W W' ι M) =
        coordinatePairing n W'.deg x y)
    (hd : ∀ g, ∀ x ∈ residualPart W' ι g,
      x ᵥ* reductionMatrix W W' ι M ᵥ* differentialMatrix W ι =
        x ᵥ* differentialMatrix W' ι ᵥ* reductionMatrix W W' ι M)
    (hA : ∀ (q : ℕ) (i : ι), ∀ x ∈ residualPart W' ι (1 - q), ∀ α α' : P.closedA q,
      α.1 = formA W q (fun r => (x ᵥ* reductionMatrix W W' ι M) (true, i, r)) →
        α'.1 = formA W' q (fun t => x (true, i, t)) → P.classA q α = P.classA q α') :
    IsResidualReduction W W' M := by
  obtain ⟨hdeg, hpair, hD, hD'⟩ := reduction_laws_of_vecMul hmem hform hd
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hclass : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β' := fun q a β' β ha h => by
    refine hA q i (componentVector true i a)
      (fun y hy => componentVector_eq_zero true i ha y hy) β β'
      (relativeForms_ext fun x w => (h x w).2.trans ?_)
      (relativeForms_ext fun x w => (h x w).1.trans ?_)
    · rw [formA_apply, componentVector_vecMul]
      exact Finset.sum_congr rfl fun r _ => by rw [componentVector_apply, if_pos ⟨rfl, rfl⟩]
    · rw [formA_apply]
      exact Finset.sum_congr rfl fun t _ => by rw [componentVector_apply, if_pos ⟨rfl, rfl⟩]
  exact ⟨hdeg, hpair, hD, hD', hclass, fun q b β' β _ h =>
    classB_eq_of_classA_eq M (hdeg true) hpair hD hclass q b β' β h⟩

end QuantisationTheory.BVBFV
