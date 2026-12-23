import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Represents
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Runs
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Planar
import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeIsotopy
import Canon.Other.Proofs.Lemmas.Knot.UnknottedCode

/-!
# Exteriors of the knots drawn by one code

The knots drawn by one knot code are isotopic up to direction, so a smooth tube about one of them
is carried to one about any other, with homeomorphic exterior. A code without crossings draws
every knot of the type of a lattice square.

## Main results

* `Canon.UnorientedDiagram.Represents.exists_smoothTube`
* `Canon.UnorientedDiagram.represents_of_type_eq_unitSquare`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A smooth tube about a knot drawn by a code is carried to one about any other knot drawn by
it, with homeomorphic exterior. -/
theorem Represents.exists_smoothTube {L L' : Link} (h : D.Represents L) (h' : D.Represents L')
    (hk : D.IsKnotDiagram) {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ)
    (hc : tubeCore τ = L.sphereImage) :
    ∃ τ', IsSmoothTube τ' ∧ tubeCore τ' = L'.sphereImage ∧
      Nonempty (knotExterior τ' ≃ₜ knotExterior τ) := by
  have hL : L.IsKnot := h.numComponents_eq.symm.trans hk
  obtain ⟨g, -, hg⟩ := (h.isIsotopicUnoriented h' hL).exists_diffeomorph
  refine ⟨g ∘ τ, hτ.diffeomorph_comp g, ?_, ⟨(knotExteriorHomeomorph g.toHomeomorph τ).symm⟩⟩
  exact (tubeCore_homeomorph_comp τ g.toHomeomorph).trans (by rw [hc]; exact hg)

/-- A knot code without crossings draws every knot of the type of the unit square. -/
theorem represents_of_type_eq_unitSquare (hk : D.IsKnotDiagram) (hn : D.numCrossings = 0)
    (hp : Polygon.IsEmbedded unitSquare.length fun k =>
      GridExterior.latticePoint (GridPoint.coord (LatticePolygon.point unitSquare k)))
    {K : Knot} (hK : K.type = Polygon.type _ hp) : D.Represents K.1 := by
  obtain ⟨-, L, hL, hu⟩ := isUnknotted_of_numCrossings_eq_zero hk hn
  refine hL.of_isIsotopicUnoriented (hu.trans (Link.IsIsotopicUnoriented.symm
    (Polygon.isUnknot_of_horizontal hp (c := 0) (fun k hk => ?_) hK)))
  simp only [unitSquare, List.length_cons, List.length_nil] at hk
  interval_cases k <;>
    simp [unitSquare, GridExterior.latticePoint, GridPoint.coord,
      LatticePolygon.point]

end UnorientedDiagram

end Canon
