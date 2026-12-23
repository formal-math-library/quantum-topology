import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Finite
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BasedComponent
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.AddBases
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Map
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Named

/-!
# A slide of the map realised on a system of a diagram

A slide of the map of polygons of a system on the surface of a diagram, with further base points,
is the map of the system slid at a site, whose regions are again polygons.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_slideSite_iso_addBases`.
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

/-- A slide of the map of polygons of a system of a diagram, with further base points, is realised
at a site. -/
theorem exists_slideSite_iso_addBases
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') (hz : ∀ i, z i ∈ c.complement)
    (hm : 0 < H.genus + H.numBasepoints - 1)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation)
    (F : (c.addBases z).CurveFrame H.orientation) {t e : (c.addBases z).Dart}
    (h : F.toSquareMap.CanSlide t e) :
    ∃ site : (c.addBases z).SlideSite H.orientation,
      site.slidSystem.HasPolygonRegions H.orientation ∧
      ∃ F' : CurveFrame site.slidSystem H.orientation,
        Nonempty ((F.toSquareMap.slide t e h).Iso F'.toSquareMap) := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have hdense : closure c.complement = univ := closure_complement
    (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
  have hwz := base_addBases_mem_complement hw hz
  obtain ⟨site, G, t', e', h', hends, ⟨I⟩⟩ := F.exists_namedSlide hpoly hwz h
  obtain ⟨J⟩ := SlideSite.nonempty_iso_slide hends h' hpoly hwz
  -- the polygons are counted with the base points of the diagram alone
  let G₀ : c.CurveFrame H.orientation :=
    ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
  have hends₀ : site.ofAddBases.AreEnds G₀ t' e' :=
    ⟨hends.band_src, hends.band_over, hends.onEdge_src, hends.onEdge_over, hends.mod_two_src,
      hends.mod_two_over⟩
  have hmark : ∀ d, G₀.toSquareMap.marked d → G.toSquareMap.marked d := fun d ⟨i, hi⟩ =>
    ⟨Fin.castAdd l i, show Fin.append c.base z _ ∈ c.regionSet (dartRegion G₀.isTransverse d) by
      rw [Fin.append_left]; exact hi⟩
  have h₀ : G₀.toSquareMap.CanSlide t' e' :=
    { parity_eq := h'.parity_eq
      sameFace := h'.sameFace
      not_marked := fun hd => h'.not_marked (hmark _ hd)
      not_marked_side := fun x hx hd => h'.not_marked_side x hx (hmark _ hd)
      ne_beyond_beta := h'.ne_beyond_beta
      notMem_side := h'.notMem_side }
  have hpoly₀ : site.ofAddBases.slidSystem.HasPolygonRegions H.orientation :=
    SlideSite.hasPolygonRegions_slidSystem (H := c) (site := site.ofAddBases) (F := G₀) hends₀ h₀
      hpoly hdense H.isSurfaceOfGenus (by have := H.numBasepoints_pos; omega) hm
      fun y hy => (hwα y hy).exists
  exact ⟨site, hpoly₀, site.slidFrame G, ⟨I.trans J⟩⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
