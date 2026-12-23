/-
A triangle that settles at its vertices does so rotated.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedLinearization
import Canon.Lemmas.Supplements.TriangleRatio.OneFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.ChartCoefficients

/-!
# Rotated triangles settle

A triangle in a symmetric product that converges at its vertices exponentially with all derivatives
has a framed representative.  Its rotation frames the rotated triangle, which so converges at its
vertices as well.

## Main results

* `RefinedNotions.settles_rotateTriangle`: the rotated triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip)
open FloerTheory.RectangleSigns
open Supplements.TriangleRatio

noncomputable section

namespace RefinedNotions

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
  {x y v : SymmetricProductSpace D.Surface D.d}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
include Δ hij hjl hil hJ

/-- **A rotated triangle settles** at its vertices. -/
theorem settles_rotateTriangle
    (hK : IsSettledTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K)
    (hKc : HasChartCoefficients (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u) (hs : Settles (E := Fin D.d → ℂ) x y v u) :
    Settles (E := Fin D.d → ℂ) v x y (rotateTriangle u) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, f, hf⟩ := exists_chart_of_settles Δ hij hjl hil hJ hu hs
  obtain ⟨g, hg, ⟨r, hr, hle⟩, hform⟩ :=
    (eventually_exists_section hΦ (he i j hij) hf).self_of_nhds hu hs
  obtain ⟨mx, my, mv⟩ := hu.vertices_mem_inter
  obtain ⟨M, γ, Z, hE⟩ := hΦ.exists_isEndReduction 0
  have hr := hK.isOverTriangle_of_section (p := 3) (by norm_num) (by norm_num) hΦ
    (hKc.isPuncturedCoeff hΦ hE) mx my mv hu hf hg hr hle
  have hA := hK.hasStructureEnds hr
  have hmap : ∀ p ∈ triangleStrip, diskExtension (rotateTriangle u) (stripPoint p) =
      (triangleRep Φ K g).map (cornerCoord p) := fun p hp => by
    have hq := mapsTo_cornerCoord hp
    rw [map_triangleRep, ← hform _ hq, ← Orientation.diskExtension_stripPoint_eq,
      stripPoint_cornerCoord hp]
    refine diskExtension_rotateTriangle u ?_
    rw [Orientation.stripPoint_eq_stripMap]
    exact (trianglePoint_mem hp).1
  exact settles_of_isOverTriangle (isOverTriangle_rotatedRep hr (isRotatedFamily_rotateFamily K)
    hA.contDiffOn hA.sq hA.endLimit hA.corner _ hu.rotate hmap) fun p hp =>
      ((hmap p hp).symm.trans (Orientation.diskExtension_stripPoint_eq _ p))

end RefinedNotions

end
