import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.FaceList
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.OfDiagram
import Canon.Other.Proofs.Lemmas.Manifold.RunTube.Triangulation

/-!
# Triangulating the exterior of a knot from its code

One algorithm turns the code of a planar knot diagram, in polynomial time, into the list of faces
of a triangulation of the exterior of every smooth tube about every knot it draws, with linearly
many tetrahedra in the crossings.

## Main results

* `Canon.exists_diagram_triangulation_program`
-/

noncomputable section

namespace Canon

open Complexity

/-- For an absolute constant `C` one algorithm turns the code of a planar knot diagram with `n`
crossings, in polynomial time, into the faces of a triangulation of the exterior of every smooth
tube about every knot drawn by it, with at most `C * (n + 1)` tetrahedra. The code itself is
polynomially long in `n`. -/
theorem exists_diagram_triangulation_program :
    ∃ (C : ℕ) (p : Polynomial ℕ)
      (f : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram} → ℕ × List (List ℕ)),
      PolyTimeComputableOn (fun D => D.1.code) faceListCode f ∧
        (∀ D : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram},
          D.1.code.length ≤ p.eval D.1.numCrossings) ∧
        ∀ (D : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram}) (L : Link)
          (τ : SolidTorus → SphereThree),
          D.1.Represents L → IsSmoothTube τ → tubeCore τ = L.sphereImage →
            ∃ T : Triangulation (knotExterior τ),
              T.IsListedBy (f D) ∧ T.numTetrahedra ≤ C * (D.1.numCrossings + 1) := by
  obtain ⟨p, hp⟩ := exists_length_code_le_numCrossings
  refine ⟨6000 * 1025, p, fun D => RunTube.faceList D.1.layoutRuns,
    polyTimeComputableOn_faceList_layoutRuns _, fun D => hp D.1 (numFreeCircles_le_one D.2.2),
    fun ⟨D, hD, hk⟩ L τ hL hτ hc => ?_⟩
  have hspec := (UnorientedDiagram.layoutRuns_spec hD).2
  obtain ⟨T, hlist, hnum⟩ := RunTube.exists_triangulation_exterior (R := D.layoutRuns)
    (fun r hr => (hspec r hr).1) fun r hr => (hspec r hr).2
  obtain ⟨e⟩ := hL.nonempty_homeomorph_exterior_layoutRuns hD hk hτ hc
  refine ⟨{ T with homeo := T.homeo.trans e }, hlist, hnum.trans ?_⟩
  have := UnorientedDiagram.length_meetingPairs_le hD hk
  show 6000 * (_ + 1) ≤ 6000 * 1025 * (D.numCrossings + 1)
  nlinarith

end Canon
