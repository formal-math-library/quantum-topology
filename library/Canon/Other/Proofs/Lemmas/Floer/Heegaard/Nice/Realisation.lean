import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.CurveChange
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerStep
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.AddBases
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Invariance

/-!
# Fingers and slides of systems of a diagram with further base points

A finger of the map of polygons of a system on the surface of a diagram, with further base
points, is realised in a chart. A slide at a site free of the further points, on a system reached
from the diagram by beta moves, gives another one which defines the same manifold.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_fingerChart_iso_addBases`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_slideMove_addBases`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- A finger of the map of polygons of a system of a diagram, with further base points, is
realised in a chart. -/
theorem exists_fingerChart_iso_addBases
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') (hz : ∀ i, z i ∈ c.complement)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation)
    (F : (c.addBases z).CurveFrame H.orientation) {t a : (c.addBases z).Dart}
    (h : F.toSquareMap.CanFinger t a) :
    ∃ χ : (c.addBases z).FingerChart H.orientation,
      ∀ c' (_ : CurveFrame c' H.orientation), χ.IsFingered c' →
        c'.HasPolygonRegions H.orientation ∧ ∃ F' : CurveFrame c' H.orientation,
          Nonempty ((F.toSquareMap.finger t a h).Iso F'.toSquareMap) := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have : Finite (c.addBases z).Region := this
  exact F.exists_fingerChart_iso hpoly
    (closure_complement (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
      fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (Fin.addCases
      (fun i => show Fin.append c.base z _ ∈ c.complement by rw [Fin.append_left]; exact hw i)
      fun i => show Fin.append c.base z _ ∈ c.complement by rw [Fin.append_right]; exact hz i) h

variable {H z}

/-- A slide at a site free of further points, on a system reached from a diagram by beta moves
which define a manifold, gives another one. -/
theorem exists_slideMove_addBases {M : Type*} [TopologicalSpace M] [T2Space M]
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hz : ∀ i, z i ∈ c.complement) (hc : H.IsCurveChange c H')
    (site : (c.addBases z).SlideSite H.orientation) :
    ∃ (d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
      (H'' : PointedHeegaardDiagram), (∀ i, z i ∈ d.complement) ∧ H.IsCurveChange d H'' ∧
      (Relation.ReflTransGen IsBetaMove H H' → Relation.ReflTransGen IsBetaMove H H'') ∧
      (H'.DefinesManifold M → H''.DefinesManifold M) ∧ d.addBases z = site.slidSystem ∧
      d.alpha = c.alpha ∧ d.base = c.base ∧
      d.beta = Function.update c.beta site.src site.slidCircle := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩ := hc
  let s := site.ofAddBases
  obtain ⟨H'', ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩, hr⟩ :=
    exists_slideMove_of_site { H with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := ht
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ } s
  refine ⟨s.slidSystem, H'', fun i => ?_, ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩,
    fun h => h.trans hr,
    fun h => h.of_slideSite s ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩, rfl, rfl, rfl, rfl⟩
  exact site.mem_complement_slidSystem_ofAddBases (hz i)

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
