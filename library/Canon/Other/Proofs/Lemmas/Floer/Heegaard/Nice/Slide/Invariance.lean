import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscSystemPush
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Move
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SlideInvariance

/-!
# The slid system of a site defines the same manifold

The slid circle is first set aside by a push of the surface and then slid, and both keep the
manifold.

## Main results

* `Floer.Heegaard.PointedHeegaardDiagram.DefinesManifold.of_slideSite`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The diagram of the slid system at a site defines the manifold of the diagram it comes from. -/
theorem DefinesManifold.of_slideSite {H H' : PointedHeegaardDiagram} (hM : H.DefinesManifold M)
    (site : H.curves.SlideSite H.orientation) (hc : H.IsCurveChange site.slidSystem H') :
    H'.DefinesManifold M := by
  obtain ⟨δ, hδ, -, Φ, hΦ, h0, hw, ho, ha, hβ⟩ := site.exists_push H.beta_disjoint
  obtain ⟨H₁, hc₁, -⟩ := H.exists_betaMove_of_push (d := site.parallelSystem δ) hΦ h0 hw
    (by rw [hβ]; rfl) (by
      have h := H.isTransverse.image_beta (Φ 1) ho ha
      rwa [hβ] at h)
  have hM₁ : H₁.DefinesManifold M := hM.of_push hΦ.continuous h0 (d := site.parallelSystem δ)
    rfl (fun i => (congrFun hβ i).symm) hc₁
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hc₁
  obtain ⟨hα, hβ', hαd, hβd, ht, hw', hwα, hwβ, rfl⟩ := hc
  exact hM₁.of_slide (site.isHandleslide_parallel H.beta_disjoint hδ)
    ⟨hα, hβ', hαd, hβd, ht, hw', hwα, hwβ, rfl⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
