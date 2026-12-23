/-
Monopole Floer cohomology is embedded contact homology.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.Regular.Generic
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.MonopoleFloer.Opposite.IntegralComplexes
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurrentHomology
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.LineSigns

/-!
# Monopole Floer cohomology and embedded contact homology

The flow lines have the signs of the currents. So the homology of the currents over the integers is
the “from” cohomology.

## Main results

* `SeibergWitten.VortexSurface.nonempty_homology_iso`: the homology of the currents of a regular
  structure is the “from” cohomology.
* `SeibergWitten.VortexSurface.isEmbeddedContactHomology_of_isHatCohomology`
-/

open EmbeddedContact FarFloer.Taubes MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}
  {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The homology of the curves** of a regular structure. -/
theorem nonempty_homology_iso (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (d : FarFloer.Taubes.OrientationData α J) (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) {W : ModuleCat.{0} ℤ}
    (hW : IsHatCohomology o t W) :
    differential d Γ ∘ₗ differential d Γ = 0 ∧ Nonempty (homology d Γ ≅ W) := by
  obtain ⟨N, K, ⟨e₀⟩, h, ⟨e⟩⟩ := exists_matrixHomology_equiv
    (hasLineCounts_int (d := d) (Γ := Γ) hα hn hJ)
      FurtherProofs.MonopoleKnot.SliceDatum.hasOppositeCounts_int hα hn hJ hs₀ ht hW
  rw [K.map_castRingHom] at e
  exact ⟨h, ⟨(e.trans e₀).toModuleIso⟩⟩

/-- **Monopole Floer cohomology is embedded contact homology.** -/
theorem isEmbeddedContactHomology_of_isHatCohomology (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) {W : ModuleCat.{0} ℤ}
    (hW : IsHatCohomology o t W) :
    IsEmbeddedContactHomology α Γ o W := by
  obtain ⟨f⟩ := FurtherProofs.SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨G, hG, hGd, hreg⟩ := EmbeddedContact.exists_isGδ_clauses hα hn f.isFrame
  obtain ⟨J₀, hJ₀⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  refine ⟨inferInstance, inferInstance, hα, hn, ⟨J₀, hJ₀⟩, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨h, hd, hΓ⟩ := hreg J hJ
  exact ⟨(hΓ Γ).1, hd, fun d => ⟨(hΓ Γ).2 d, nonempty_homology_iso hα hn h d hs₀ ht hW⟩⟩

end SeibergWitten.VortexSurface
