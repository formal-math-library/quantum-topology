/-
The irreducible part of the moduli space as a quotient of the irreducible zeros on the slice.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.OpenQuotient
import Canon.Lemmas.SeibergWitten.Four.Gauge.Limit
import Canon.Lemmas.SeibergWitten.Four.Slice.Solutions

/-!
# The quotient map from the slice

If every sequence of monopoles subconverges after gauge transformations to the slice and gauge
equivalent irreducible zeros are carried to each other by local maps of the slice, the map from
the irreducible zeros to the irreducible part of the moduli space is an open quotient map.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.isOpenQuotientMap_toModuli`.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)
  [T2Space M] [CompactSpace M] {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
  (hη : IsSmoothForm (𝓡 4) η) (hsd : IsSelfDual g o η)

/-- Solutions converging in every order have converging configurations. -/
theorem tendsto_sliceConfiguration {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {p : α → S.sliceCharts.sections} {p₀ : S.sliceCharts.sections}
    (hp : ∀ a, (A.equationAt hη hsd).IsSolution (p a))
    (hp₀ : (A.equationAt hη hsd).IsSolution p₀)
    (h : ∀ m, Tendsto (fun a => A.solvable_sliceOperator.embed m (p a)) l
      (𝓝 (A.solvable_sliceOperator.embed m p₀))) :
    Tendsto (fun a => A.sliceConfiguration (p a)) l (𝓝 (A.sliceConfiguration p₀)) := by
  refine A.tendsto_addForm_of_embed (fun a => S.isSmoothForm_sliceForm (p a))
    (S.isSmoothForm_sliceForm p₀) fun m => ?_
  simp only [← A.eq_slicePoint_of_isSolution hη hsd (hp _),
    ← A.eq_slicePoint_of_isSolution hη hsd hp₀]
  exact h m

/-- **The map from the irreducible zeros to the moduli space is an open quotient map.** -/
theorem isOpenQuotientMap_toModuli [PreconnectedSpace M]
    (hcompact : ∀ c : ℕ → {c : Configuration S // c.IsMonopole η},
      ∃ (φ : ℕ → ℕ) (p : ℕ → S.sliceCharts.sections) (p₀ : S.sliceCharts.sections),
        StrictMono φ ∧ (∀ n, (A.equationAt hη hsd).IsSolution (p n)) ∧
          (A.equationAt hη hsd).IsSolution p₀ ∧
          (∀ n, Configuration.GaugeEquivalent (c (φ n)).1 (A.sliceConfiguration (p n))) ∧
          ∀ m, Tendsto (fun n => A.solvable_sliceOperator.embed m (p n)) atTop
            (𝓝 (A.solvable_sliceOperator.embed m p₀)))
    (hdeck : ∀ y z : A.IrreducibleZero hη hsd, A.toModuli hη hsd y = A.toModuli hη hsd z →
      ∃ F : A.IrreducibleZero hη hsd → A.IrreducibleZero hη hsd, ContinuousAt F y ∧ F y = z ∧
        ∀ᶠ w in 𝓝 y, A.toModuli hη hsd (F w) = A.toModuli hη hsd w) :
    IsOpenQuotientMap (A.toModuli hη hsd) := by
  have := Configuration.secondCountableTopology (S := S)
  have : SecondCountableTopology {c : Configuration S // c.IsMonopole η} :=
    IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology
      {c : {c : Configuration S // c.IsMonopole η} // c.1.IsIrreducible} :=
    IsInducing.subtypeVal.secondCountableTopology
  refine ParametrisedTransversality.isOpenQuotientMap_of_subseq_lift
    (S.isOpenQuotientMap_irreducibleMk η) (A.continuous_toModuli hη hsd)
    (fun c c₀ hlim => ?_) hdeck
  refine (hcompact fun n => (c n).1).elim fun φ h => h.elim fun p h => h.elim fun p₀ h => ?_
  have hφ := h.1
  have hp := h.2.1
  have hp₀ := h.2.2.1
  have hge := h.2.2.2.1
  have htend := h.2.2.2.2
  have hc : Tendsto (fun n => (c (φ n)).1.1) atTop (𝓝 c₀.1.1) :=
    (((continuous_subtype_val.comp continuous_subtype_val).tendsto c₀).comp hlim).comp
      hφ.tendsto_atTop
  have h₀ : Configuration.GaugeEquivalent c₀.1.1 (A.sliceConfiguration p₀) :=
    Configuration.GaugeEquivalent.of_tendsto hge hc
      (A.tendsto_sliceConfiguration hη hsd hp hp₀ htend)
  have hirr : ∀ n, (A.sliceConfiguration (p n)).IsIrreducible := fun n =>
    (hge n).isIrreducible_iff.1 (c (φ n)).2
  refine ⟨φ, fun n => SpectralFlow.SemilinearEquation.ZerosWith.ofSolution (hp n) (hirr n),
    SpectralFlow.SemilinearEquation.ZerosWith.ofSolution hp₀ (h₀.isIrreducible_iff.1 c₀.2),
    hφ, fun n => ?_, ?_, ?_⟩
  · refine Subtype.ext (Configuration.quot_mk_eq_iff.2 ?_)
    simpa [toMonopole] using (hge n).symm
  · rw [SpectralFlow.SemilinearEquation.ZerosWith.tendsto_iff]
    simpa using htend 4
  · refine Subtype.ext (Configuration.quot_mk_eq_iff.2 ?_)
    simpa [toMonopole] using h₀.symm

end Manifold.SpincStructureFour.DeterminantConnection

end
