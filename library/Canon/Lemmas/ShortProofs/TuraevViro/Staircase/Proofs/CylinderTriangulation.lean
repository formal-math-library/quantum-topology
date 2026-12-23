/-
The staircase as a triangulation of the cylinder relative to its two ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.CollapsedCylinder

/-!
# The staircase as a triangulated cylinder

Over a triangulation of a surface without chords the collapsed staircase is a triangulation of
the cylinder relative to that triangulation at both ends.

## Main results

* `ShortProofs.TuraevViroExtended.exists_cylinderTriangulation`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)

/-- **The staircase triangulates the cylinder relative to its ends.**  With the relative complex
`R` it is the `CobordismTriangulation` `⟨TriangulationB.ofHomeomorph _ h, R, hsp, htp⟩`. -/
theorem exists_cylinderTriangulation (hT : T.IsChordFree) :
    ∃ (h : (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization ≃ₜ
        (TwoBordism.cylinder S).Collapsed)
      (R : RelativeComplex T.closure T.closure
        (TriangulationB.ofHomeomorph _ h).complex.toPreAbstractSimplicialComplex
        {s | (TriangulationB.ofHomeomorph _ h).IsPositiveOrderingOver
          (orientBy reversed (TwoBordism.cylinder S).orientation) (Quot.mk _) s}),
      R.source = bottomCopy (circleVertices T) ∧ R.target = topCopy (circleVertices T) ∧
      (∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map R.source x : Fin (collapseCount (circleVertices T)) → ℝ) ∈
          (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization),
        h ⟨_, hy⟩ = Quot.mk _ ((TwoBordism.cylinder S).sourceCollar
          (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩))) ∧
      ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map R.target x : Fin (collapseCount (circleVertices T)) → ℝ) ∈
          (collapseComplex (circleVertices T) T.triangulation.complex).stdRealization),
        h ⟨_, hy⟩ = Quot.mk _ ((TwoBordism.cylinder S).targetCollar
          (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  obtain ⟨h, hU, -, -, hsp, htp⟩ := exists_collapsedCylinder T hT
  obtain ⟨R, hs, ht⟩ := exists_relativeComplex_of_points (TwoBordism.cylinder S)
    (TriangulationB.ofHomeomorph _ h) hU _ _ strictMono_bottomCopy strictMono_topCopy
    (fun _ => image_bottomCopy_mem) (fun _ => image_topCopy_mem) hsp htp
  refine ⟨h, R, hs, ht, ?_, ?_⟩
  · rw [hs]
    exact hsp
  · rw [ht]
    exact htp

end ShortProofs.TuraevViroExtended
