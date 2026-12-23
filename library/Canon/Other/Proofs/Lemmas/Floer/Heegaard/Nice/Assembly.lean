import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.MapIso
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Termination
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Planar

/-!
# The algorithm on diagrams

If all regions are polygons and fingers and slides of the combinatorial map can be realised in a
class of systems of curves on the surface of a pointed diagram, then a system of the class is
nice. Further base points may be given, as the second family of a knot diagram; planarity needs
only those of the diagram, one in each part off the beta circles.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.addBases`: a system with further base points.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.isNice_of_half_le_two`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_of_realised`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

namespace CurveSystem

variable {S : Type} {m k l : ℕ}

/-- The system with further base points. -/
def addBases (H : CurveSystem S m k) (z : Fin l → S) : CurveSystem S m (k + l) :=
  ⟨H.alpha, H.beta, Fin.append H.base z⟩

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [T2Space S] [CompactSpace S] {o : ManifoldOrientation (𝓡 2) S}

/-- A system of polygons is nice if the unmarked faces of its map have at most four darts. -/
theorem CurveFrame.isNice_of_half_le_two {H : CurveSystem S m k} (F : H.CurveFrame o)
    (hpoly : H.HasPolygonRegions o)
    (h : ∀ x, ¬F.toSquareMap.marked x → F.toSquareMap.half x ≤ 2) : H.IsNice o := by
  classical
  intro R hR
  obtain ⟨n, hn, hp⟩ := hpoly R
  obtain ⟨d, rfl⟩ := exists_dartRegion_eq (F := F) hpoly R
  have := F.finite_crossings.fintype
  have hface : {y | F.toSquareMap.SameFace d y}.ncard = 2 * n := by
    rw [← F.card_dartRegion_eq hp, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
    exact congrArg Set.ncard
      (Set.ext fun (y : H.Dart) => (sameFace_toSquareMap_iff hpoly).trans eq_comm)
  replace hface := (SquareMap.ncard_face (M := F.toSquareMap) d).symm.trans hface
  have hle := h d (fun ⟨i, hi⟩ => hR i hi)
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  exacts [Or.inl hp, Or.inr hp]

end CurveSystem

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- The map of polygons cut out on the surface of a diagram by a system of it, with further base
points, is planar off beta and covered. -/
theorem isPlanar_and_isCovered {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1)
      H.numBasepoints} {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H')
    (hz : ∀ i, z i ∈ c.complement) (F : (c.addBases z).CurveFrame H.orientation)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation) :
    F.toSquareMap.IsPlanar ∧ F.toSquareMap.IsCovered := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have : Finite (c.addBases z).Region := this
  have hdense : closure c.complement = univ := closure_complement
    (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
  have hw' : ∀ i, (c.addBases z).base i ∈ (c.addBases z).complement :=
    Fin.addCases
      (fun i => show Fin.append c.base z _ ∈ c.complement by rw [Fin.append_left]; exact hw i)
      fun i => show Fin.append c.base z _ ∈ c.complement by rw [Fin.append_right]; exact hz i
  refine ⟨?_, F.isCovered_toSquareMap hpoly hdense hw' fun p hp => ?_⟩
  · let F₀ : c.CurveFrame H.orientation :=
      ⟨F.isTransverse, F.band, F.isOrientedBand, F.range_core, F.disjoint⟩
    exact F₀.isPlanar_toSquareMap hpoly hdense H.isSurfaceOfGenus
      (by have := H.numBasepoints_pos; omega) hw fun p hp => (hwβ p hp).exists
  · obtain ⟨i, hi⟩ := (hwα p hp).exists
    exact ⟨Fin.castAdd l i,
      show Fin.append c.base z _ ∈ connectedComponentIn c.alphaUnionᶜ p by
        rwa [Fin.append_left]⟩

/-- If in a class of systems of a diagram each finger and each slide of the map of polygons is
realised by a system of polygons of the class, then one system of the class is nice. -/
theorem exists_isNice_of_realised
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hfinger : ∀ c, Good c → (c.addBases z).HasPolygonRegions H.orientation →
      ∀ (F : (c.addBases z).CurveFrame H.orientation) (t a : (c.addBases z).Dart)
        (h : F.toSquareMap.CanFinger t a),
        ∃ c', Good c' ∧ (c'.addBases z).HasPolygonRegions H.orientation ∧
          ∃ F' : (c'.addBases z).CurveFrame H.orientation,
            Nonempty ((F.toSquareMap.finger t a h).Iso F'.toSquareMap))
    (hslide : ∀ c, Good c → (c.addBases z).HasPolygonRegions H.orientation →
      ∀ (F : (c.addBases z).CurveFrame H.orientation) (t e : (c.addBases z).Dart)
        (h : F.toSquareMap.CanSlide t e),
        ∃ c', Good c' ∧ (c'.addBases z).HasPolygonRegions H.orientation ∧
          ∃ F' : (c'.addBases z).CurveFrame H.orientation,
            Nonempty ((F.toSquareMap.slide t e h).Iso F'.toSquareMap))
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints} (hc : Good c)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation) :
    ∃ c', Good c' ∧ (c'.addBases z).IsNice H.orientation := by
  let P : SquareMap → Prop := fun M => ∃ (c : CurveSystem H.surface
      (H.genus + H.numBasepoints - 1) H.numBasepoints)
      (F : (c.addBases z).CurveFrame H.orientation),
    Good c ∧ (c.addBases z).HasPolygonRegions H.orientation ∧ Nonempty (F.toSquareMap.Iso M)
  obtain ⟨-, H', hH'⟩ := hgood c hc
  obtain ⟨F⟩ : Nonempty ((c.addBases z).CurveFrame H.orientation) := by
    obtain ⟨hα, hβ, hαd, hβd, ht, -⟩ := hH'
    exact exists_frame ht hα hβ hαd hβd
  have hstep : ∀ M N, P M → M.Step N → P N := by
    intro M N hM hMN
    obtain ⟨c, F, hc, hpoly, ⟨I⟩⟩ := hM
    rcases hMN with ⟨t, a, h, ⟨J⟩⟩ | ⟨t, e, h, ⟨J⟩⟩
    · obtain ⟨c', hc', hpoly', F', ⟨K⟩⟩ :=
        hfinger c hc hpoly F _ _ (I.symm.canFinger h)
      exact ⟨c', F', hc', hpoly', ⟨K.symm.trans ((I.symm.finger h).symm.trans J)⟩⟩
    · obtain ⟨c', hc', hpoly', F', ⟨K⟩⟩ :=
        hslide c hc hpoly F _ _ (I.symm.canSlide h)
      exact ⟨c', F', hc', hpoly', ⟨K.symm.trans ((I.symm.slide h).symm.trans J)⟩⟩
  have hreg : ∀ M, P M → M.IsPlanar ∧ M.IsCovered := by
    intro M hM
    obtain ⟨c, F, hc, hpoly, ⟨I⟩⟩ := hM
    obtain ⟨hz, H', hH'⟩ := hgood c hc
    obtain ⟨hpl, hcov⟩ := H.isPlanar_and_isCovered z hH' hz F hpoly
    exact ⟨I.isPlanar hpl, I.isCovered hcov⟩
  obtain ⟨N, ⟨c', F', hc', hpoly', ⟨I⟩⟩, -, hN⟩ :=
    SquareMap.exists_reflTransGen_half_le_two P hstep hreg F.toSquareMap
      ⟨c, F, hc, hpoly, ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => .rfl⟩⟩⟩
  exact ⟨c', hc', F'.isNice_of_half_le_two hpoly' fun x hx => by
    rw [← I.half_eq]
    exact hN _ (by simpa using hx)⟩

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
