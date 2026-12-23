/-
The functional along flow lines between the monopoles of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Generators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionalDrop

/-!
# The functional along flow lines

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.functional_le_apply_of_isFlowLine`: along a flow line the
  functional is not smaller than at its end.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_functional_le`: between the monopoles of a contact
  form it drops by at most a multiple of the perturbation.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

/-- **The functional at the end of a flow line** is not larger than before. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.functional_le_apply_of_isFlowLine {D : SliceDatum}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hy : IsSmoothField y) (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (t : ℝ) :
    D.functional y ≤ D.functional (z t) := by
  have hs := isSmoothField_slice hz.smooth
  refine le_of_tendsto (D.tendsto_functional hs hy
    ((tendsToField_iff D.isLocalFrameOn hs hy).1 hz.tendsto_atTop)) ?_
  filter_upwards [eventually_ge_atTop t] with s ht
  exact SliceDatum.functional_le_of_isFlowOn ht ⟨hz.smooth, fun s _ => hz.flow s⟩

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type}
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **Along flow lines** between the monopoles the functional drops by at most a multiple of `r`. -/
theorem IsFlatPath.exists_functional_le (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T)
    (hx : IsVortexFamily P α' v c T g x k) :
    ∃ D : ℝ, ∀ᶠ r in atTop, ∀ (p m : GeneratorBelow α Γ L) (f : ℤ), 0 ≤ f →
      ∀ y : ℝ → MonopoleFloer.Field Y, IsLineBetween P r (x r m) (x r p) f y → ∀ t,
        (P.datum r).functional (x r m) ≤ (P.datum r).functional (y t) + D * r := by
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  obtain ⟨D, hD⟩ := hP.exists_functional_lt hα hn hx
  refine ⟨D, ?_⟩
  filter_upwards [hD, eventually_all.2 hx.eventually_isMonopole] with r h1 h2 p m f hf y
    ⟨g, hg, h3, h4⟩ t
  have h5 := SliceDatum.functional_le_apply_of_isFlowLine (D := P.datum r)
    ((h2 p).1.gaugeField (P.datum r).isTame (P.datum r).field_ne_zero
      (SeibergWitten.contMDiff_direction _ _ (P.datum r).contMDiff_field
        (P.datum r).field_ne_zero) hg).smooth h3 t
  exact (h1 m p g hg (h4.symm ▸ hf)).le.trans (by gcongr)

end SeibergWitten.VortexSurface
