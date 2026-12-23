import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.Representative
import Canon.Other.Proofs.Lemmas.Knot.Tube.RunTubeExterior
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.PatternUnknot

/-!
# The exterior of a knot from the layout of its code

The exterior of every smooth tube about a knot drawn by a planar code is the exterior of the tube
of the straight runs of the layout of the code.

## Main results

* `Canon.UnorientedDiagram.Represents.nonempty_homeomorph_exterior_layoutRuns`
-/

noncomputable section

namespace Canon.UnorientedDiagram

/-- The exterior of the runs of the layout of a knot code is the exterior of every smooth tube
about a knot that the code draws. -/
theorem Represents.nonempty_homeomorph_exterior_layoutRuns {D : UnorientedDiagram} {L : Link}
    (hL : D.Represents L) (hD : D.IsPlanar) (hk : D.IsKnotDiagram)
    {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ) (hc : tubeCore τ = L.sphereImage) :
    Nonempty (RunTube.exterior (layoutRuns D) ≃ₜ knotExterior τ) := by
  obtain ⟨P, hP, hbody, hrep⟩ : ∃ (P : List (ℤ × ℤ × ℤ)) (hP : IsLatticePolygon P),
      (RunTube.body (layoutRuns D) = ⋃ k ∈ Finset.range P.length,
        segment ℝ (GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P k)))
          (GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point P (k + 1))))) ∧
      ∀ K : Knot, K.type = Polygon.type _ hP.isEmbedded_polygon → D.Represents K.1 := by
    rcases Nat.eq_zero_or_pos D.numCrossings with h | h
    · exact ⟨unitSquare, isLatticePolygon_unitSquare, body_layoutRuns_of_numCrossings_eq_zero h,
        fun K hK => represents_of_type_eq_unitSquare hk h _ hK⟩
    · obtain ⟨Q, hQ, hbody⟩ := exists_layout_runs hD hk h
      exact ⟨Q.latticePolygon, hQ.isLatticePolygon_latticePolygon hk h, hbody,
        fun K hK => hQ.represents_of_type_eq hk h _ hK⟩
  obtain ⟨a, ha, H⟩ := Polygon.exists_knot_type hP.isEmbedded_polygon
    (Polygon.isTimed_uniformTime hP.isEmbedded_polygon.pos hP.isEmbedded_polygon.closed)
  obtain ⟨K, -, hK⟩ := H (a / 2) ⟨half_pos ha, half_lt_self ha⟩
  obtain ⟨τ', hτ', hc', ⟨e⟩⟩ := hL.exists_smoothTube (hrep K hK) hk hτ hc
  obtain ⟨g⟩ := RunTube.nonempty_homeomorph_knotExterior
    (fun r hr => ((layoutRuns_spec hD).2 r hr).1) hP
    hP.isEmbedded_polygon hbody K hK hτ' hc'
  exact ⟨g.symm.trans e⟩

end Canon.UnorientedDiagram
