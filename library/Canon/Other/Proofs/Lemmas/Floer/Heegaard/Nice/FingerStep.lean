import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerFrame
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap

/-!
# A finger of the map is realised in a chart

If all regions are polygons and the map allows a finger, a chart runs between the two edges; in
every system fingered in it the regions are polygons and the map is the finger of the map.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_fingerChart_iso`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- A finger of the map of polygons is realised in a chart. -/
theorem exists_fingerChart_iso (hpoly : H.HasPolygonRegions o) [Finite H.Region]
    (hdense : closure H.complement = univ) (hw : ∀ l, H.base l ∈ H.complement) {t a : H.Dart}
    (h : F.toSquareMap.CanFinger t a) :
    ∃ c : H.FingerChart o, ∀ H' (_ : CurveFrame H' o), c.IsFingered H' →
      H'.HasPolygonRegions o ∧ ∃ F' : CurveFrame H' o,
        Nonempty ((F.toSquareMap.finger t a h).Iso F'.toSquareMap) := by
  have key : ∀ b d, ∃ i u v, F.OnEdge b i u v d := fun b d => by
    obtain ⟨i, t₀, σ, v, hd⟩ := F.exists_dartAt b d
    obtain ⟨w, hw', hpos⟩ :=
      (((tendsto_sgn_mul σ).eventually hd.eventually_onEdge).and
        (eventually_sgn_mul_pos σ)).exists
    exact ⟨i, _, v, hw' hpos⟩
  obtain ⟨i, u, v, ht⟩ := key false t
  obtain ⟨j, u', v', ha⟩ := key true a
  have hR : dartRegion F.isTransverse a = dartRegion F.isTransverse t :=
    ((sameFace_toSquareMap_iff hpoly).1 h.sameFace).symm
  have hb : ∀ l, H.base l ∉ H.regionSet (dartRegion F.isTransverse t) := fun l hl =>
    h.not_marked ⟨l, hl⟩
  obtain ⟨c, u₁, u₂, hs, hu₁, hu₂, h0, h1, hv, hv'⟩ :=
    F.exists_fingerChart ht.1 ha.1 ht.dartRegion (hR ▸ ha.dartRegion) hw
  refine ⟨c, fun H' F' hf => ?_⟩
  obtain ⟨FF⟩ := hf.nonempty_fingerFrame F F' h0 h1 hv hv'
  exact ⟨FF.hasPolygonRegions hf hpoly (times_nonempty hpoly hdense), FF.frame,
    FF.nonempty_iso hf hw h (ht.congr hu₁) (ha.congr hu₂) (hs ▸ hb)⟩

end Canon.Floer.Heegaard.CurveSystem.CurveFrame
