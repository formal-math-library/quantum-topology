/-
The means and the energies of gauge transforms.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans

/-!
# Gauge transforms of solutions

A solution and its gauge transforms have the same means over the pages of a plug, and the same
energy.
-/

open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The means over the pages do not see gauge transformations. -/
theorem PlugField.pageMeans_gaugeField {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {u : (x : M) → TangentSpace (𝓡 3) x} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction hf u))
    (hu : ∀ x, u x ≠ 0) {γ : M → ℂ} (hγ : γ ∈ gaugeGroup M) {z : ℝ → MonopoleFloer.Field M}
    (hz : ∀ t, IsSmoothField (z t)) :
    F.pageMeans hf u (fun t => gaugeField hf u γ (z t)) = F.pageMeans hf u z := by
  simp only [pageMeans, starCurvature_gaugeField hdir
    (fun x => SeibergWitten.dotProduct_direction_self hf u (hu x)) hγ (hz _)]

/-- Gauge transforms of solutions have the same energy. -/
theorem integral_gaugeField_eq {D : SliceDatum} {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    (a b : ℝ) : ∫ t in a..b, fieldNorm D.frame 0
        (timeDeriv 1 (fun t => gaugeField D.isLocalFrameOn D.field γ (z t)) t) ^ 2 =
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 := by
  simp only [timeDeriv_gaugeField D.isLocalFrameOn _ hz,
    fieldNorm_zero_turnField D.field_ne_zero hγ]

end SeibergWitten.HeegaardPlug
