import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelField
import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelMotion
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Projection
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness

/-!
# Directed motions between drawings of one link

The polygons of a path drawing have level directions. So when two drawn codes represent one link,
one directed motion carries the polygons of one drawing onto those of the other, between their
level directions.

## Main results

* `Canon.LinkDiagram.PathDrawing.isLevelDirection_levelField`
* `Canon.LinkDiagram.PathDrawing.exists_isDirectedMotion`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.LinkDiagram.PathDrawing

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- **The level fields of the polygons of a drawing are level directions.** -/
theorem isLevelDirection_levelField (i : Fin P.numPolygons) :
    Polygon.IsLevelDirection (P.size i) (P.polygon i)
      (Polygon.levelField (P.size i) (P.polygon i)) := by
  have hm := P.size_pos i
  -- the shadow of an edge
  have hstep : ∀ k, planar (P.polygon i (k + 1) - P.polygon i k) = P.step (P.place i k) :=
    fun k => by rw [map_sub, step, polygon, polygon, place_succ]
  refine Polygon.isLevelDirection_levelField hm (fun j _ h => P.step_ne_zero (P.place i j) ?_)
    fun j _ c hc h => P.step_next_ne (P.place i ((j + (P.size i - 1)) % P.size i)) hc ?_
  · rw [← hstep]
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [(planar_apply _).1] using h.1
    · simpa [(planar_apply _).2] using h.2
  · rw [← P.place_succ, ← P.place_mod, Nat.mod_add_mod,
      show j + (P.size i - 1) + 1 = j + P.size i by omega, P.place_mod, P.place_add_size,
      ← hstep, ← hstep]
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [(planar_apply _).1] using h.1
    · simpa [(planar_apply _).2] using h.2

/-- The polygons of a drawing have level directions. -/
theorem exists_isLevelDirection (i : Fin P.numPolygons) :
    ∃ v, Polygon.IsLevelDirection (P.size i) (P.polygon i) v :=
  ⟨_, P.isLevelDirection_levelField i⟩

/-- **Drawings of codes of one link are joined by a directed motion** of their polygons that
starts and ends with given level directions. -/
theorem exists_isDirectedMotion {D' : LinkDiagram} (P' : D'.PathDrawing) {L : Link}
    (hL : D.Represents L) (hL' : D'.Represents L) (hfree : D.numFreeCircles = 0)
    (hfree' : D'.numFreeCircles = 0)
    {v : Fin P.numPolygons → ℝ → Space} {v' : Fin P'.numPolygons → ℝ → Space}
    (hv : ∀ i, Polygon.IsLevelDirection (P.size i) (P.polygon i) (v i))
    (hv' : ∀ i, Polygon.IsLevelDirection (P'.size i) (P'.polygon i) (v' i)) :
    ∃ (σ : Fin P.numPolygons ≃ Fin P'.numPolygons)
      (H V : ℝ → Fin P.numPolygons → ℝ → Space), IsDirectedMotion H V ∧
      H 0 = (fun i => Polygon.curve (P.size i) (P.polygon i)
        (Polygon.uniformTime (P.size i)) (max · 0)) ∧ V 0 = v ∧
      H 1 = (fun i => Polygon.curve (P'.size (σ i)) (P'.polygon (σ i))
        (Polygon.uniformTime (P'.size (σ i))) (max · 0)) ∧ V 1 = fun i => v' (σ i) := by
  have hd := fun i j (h : i ≠ j) => P.disjoint_pointSet h
  have hd' := fun i j (h : i ≠ j) => P'.disjoint_pointSet h
  obtain ⟨a, ha, hA⟩ := Polygon.exists_isDirectedMotion_of_isIsotopic P.isEmbedded_polygon hd hv
    P'.isEmbedded_polygon hd' hv'
  obtain ⟨b, hb, hB⟩ := P.exists_isProjectionOf hfree
  obtain ⟨b', hb', hB'⟩ := P'.exists_isProjectionOf hfree'
  obtain ⟨c, hc, hC⟩ := Polygon.exists_link_rounding P.isEmbedded_polygon hd
  obtain ⟨c', hc', hC'⟩ := Polygon.exists_link_rounding P'.isEmbedded_polygon hd'
  obtain ⟨δ, ⟨⟨⟨⟨hδa, hδb⟩, hδb'⟩, hδc⟩, hδc'⟩⟩ :=
    (Eventually.and (Eventually.and (Eventually.and (Eventually.and (Ioo_mem_nhdsGT ha)
      (Ioo_mem_nhdsGT hb)) (Ioo_mem_nhdsGT hb')) (Ioo_mem_nhdsGT hc))
      (Ioo_mem_nhdsGT hc') : ∀ᶠ δ in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨K, hk, hK⟩ := hC δ hδc
  obtain ⟨K', hk', hK'⟩ := hC' δ hδc'
  have hproj := hB δ hδb K hk hK
  have hproj' := hB' δ hδb' K' hk' hK'
  exact hA δ hδa δ hδa K K' hk hk' hK hK'
    ((Represents.isIsotopic ⟨K, Link.isIsotopic_refl K, hproj⟩ hL).trans
      (hL'.isIsotopic ⟨K', Link.isIsotopic_refl K', hproj'⟩))

end Canon.LinkDiagram.PathDrawing
