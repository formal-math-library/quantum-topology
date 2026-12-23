/-
A vertical lift of an embedded diagram is a thickening.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Lemmas.Links5.Proofs.StatedTangle.Side

/-!
# Vertical lifts of embedded diagrams

* `Links5.thickens_of_isDiagramLift`: the vertical bands over the shadow of a tangle of framed
  curves with a vertical framing and no double points thicken this tangle.
-/

noncomputable section

open Set Topology Skein
open Canon.Skein (FramedPoint thickeningModel)
open scoped Manifold ContDiff

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A vertical band is on the side of an upward vector. -/
theorem isBeside_verticalBand {u v : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hu : LinearIndependent ℝ ![u, v]) (hv : ∃ c > (0 : ℝ), v = (0, c)) (γ : ℝ → F) (h : ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : IsBeside u v (bandWidth (verticalBand γ h ρ) t) := by
  obtain ⟨c, hc, rfl⟩ := hv
  have hd : HasDerivAt (fun s => (verticalBand γ h ρ (t, s)).2) ρ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add (h t)
  have e : bandWidth (verticalBand γ h ρ) t = (ρ / c) • ((0 : EuclideanSpace ℝ (Fin 2)), c) := by
    rw [bandWidth_of_vertical (fun s => rfl) hd.differentiableAt, hd.deriv, Prod.smul_mk,
      smul_zero, smul_eq_mul, div_mul_cancel₀ _ hc.ne']
  rw [e]
  exact (isBeside_self.2 hu).smul_right (div_pos hρ hc)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **A vertical lift is a thickening.** -/
theorem thickens_of_isDiagramLift {α : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Export.IsDiagramLift α T) : Thickens α T := by
  obtain ⟨ρ, hρ, h, rfl⟩ := hT
  refine ⟨_, _, h, ⟨fun i t => ?_, fun j t ht => ?_, fun i t => ?_, fun j t ht => ?_⟩, rfl⟩
  · exact Prod.ext rfl (by simp [verticalBand, FramedPoint.height])
  · exact Prod.ext rfl (by simp [verticalBand, FramedPoint.height])
  · exact isBeside_verticalBand (α.isTangleBand.loops.independent i t) (hα.1 i t) _ _ hρ t
  · exact isBeside_verticalBand (α.isTangleBand.independent j t ht) (hα.2.1 j t ht) _ _ hρ t

end Links5
