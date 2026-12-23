/-
The index of a Dirac operator is at most zero when closed self-dual two-forms vanish.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.Index
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.SelfDualRange

/-!
# The index bound over a manifold without closed self-dual forms

Without nonzero closed self-dual two-forms the coexact one-forms satisfy both hypotheses of the
index bound of the monopole map, for any cut-off frames.

## Main result

* `Manifold.SpincStructureFour.DeterminantConnection.finrank_ker_le_finrank_coker`.
-/

open Bundle Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

attribute [local instance] SeibergWitten.holderTriple_four SeibergWitten.fact_one_le_four

/-- **The Seiberg–Witten bound on the index.**  On a closed oriented Riemannian four-manifold
without nonzero closed self-dual two-forms the kernel of a Dirac operator is no bigger than its
cokernel. -/
theorem finrank_ker_le_finrank_coker {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)}
    {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D)
    [Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D)]
    (h0 : ∀ η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 4) η → extDeriv (𝓡 4) η = 0 → IsSelfDual g o η → η = 0) :
    finrank ℂ (LinearMap.ker D) ≤ finrank ℂ (S.minusSections ⧸ LinearMap.range D) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := Riemannian.isFiniteMeasure_volumeMeasure g
  have := Riemannian.isOpenPosMeasure_volumeMeasure g
  obtain ⟨𝔄⟩ := exists_spinorAtlas S
  obtain ⟨C, hC⟩ := 𝔄.exists_norm_formField_le
  exact 𝔄.finrank_ker_le_finrank_coker_of_range hD (SpinorAtlas.coexactForms g o) hC
    (𝔄.truncation_mem_closure h0)

end Manifold.SpincStructureFour.DeterminantConnection
