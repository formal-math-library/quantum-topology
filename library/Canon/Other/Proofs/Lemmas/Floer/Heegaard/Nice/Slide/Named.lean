import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.MapIso
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.SlideSwap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.SiteExists

/-!
# A slide named by the ends at its site

Each slide of the map is, up to isomorphism, the slide named by the ends of a site, in a frame
with the bands of the site.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_namedSlide`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- The maps in two frames are isomorphic by the identity of the darts. -/
def changeIso (F G : H.CurveFrame o) : F.toSquareMap.Iso G.toSquareMap where
  toEquiv := Equiv.refl H.Dart
  map_sA x := congrFun (edgeStep_congr F G true) x
  map_sB x := congrFun (edgeStep_congr F G false) x
  map_fA _ := rfl
  map_fB _ := rfl
  map_marked _ := Iff.rfl

variable [CompactSpace S] (F : H.CurveFrame o)

/-- A slide of the map is isomorphic to the slide named by the ends of a site. -/
theorem exists_namedSlide (hpoly : H.HasPolygonRegions o) (hw : ∀ i, H.base i ∈ H.complement)
    {t e : H.Dart} (h : F.toSquareMap.CanSlide t e) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart)
      (h' : G.toSquareMap.CanSlide t' e'), site.AreEnds G t' e' ∧
        Nonempty ((F.toSquareMap.slide t e h).Iso (G.toSquareMap.slide t' e' h')) := by
  obtain ⟨site, G, t', e', hte, hends⟩ := F.exists_slideSite hpoly hw h
  let I := changeIso F G
  rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨site, G, _, _, I.canSlide h, hends, ⟨I.slide h⟩⟩
  · exact ⟨site, G, _, _, I.canSlide h.sB, hends,
      ⟨(SquareMap.slideSwapIso h).trans (I.slide h.sB)⟩⟩

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
