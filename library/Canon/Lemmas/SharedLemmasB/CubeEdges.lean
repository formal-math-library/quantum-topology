import Canon.Khovanov.CubeOfModules
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.KhovanovR3.EdgeTransfer

/-!
# The edge values of a cube of circles are the matrix entries of the cube of modules

`KhovanovR3.edgeValue` is the coefficient of an edge in an abstract cube of circles, between two
labellings of the circles at its ends, for any structure constants in a commutative ring.
`KhovanovB.cubeOfModules` is the linear map along an edge of the cube of resolutions of a diagram.
For the circles of a planar diagram, and the structure constants of Khovanov's Frobenius algebra,
the edge values are the entries of the matrix of that map.
-/

namespace SharedLemmasB.CubeEdges

open Diagram KhovanovB

variable {D : PD} {J : D.State} {c : D.Crossing}

/-- The edge value of the cube of resolutions of `D`, on the edge that starts at the vertex `J`
and changes the crossing `c`. -/
def diagramEdgeValue (J : D.State) (c : D.Crossing) (ℓ : D.Circle J → Bool)
    (ℓ' : D.Circle (Function.update J c true) → Bool) : ℚ :=
  KhovanovR3.edgeValue (D.circleOf J) (D.circleOf (Function.update J c true)) (D.edgeOf (c, 0))
    (D.edgeOf (c, 2)) (fun a b e => (mulCoeff a b e : ℚ)) (fun a b e => (comulCoeff a b e : ℚ))
    ℓ ℓ'

/-- On an edge of the cube of a planar diagram the incidence number of two enhanced states is the
edge value. -/
theorem edgeIncidence_eq_edgeValue (hD : D.IsPlanar) (hc : J c = false) (ℓ : D.Circle J → Bool)
    (ℓ' : D.Circle (Function.update J c true) → Bool) :
    ((edgeIncidence mulCoeff comulCoeff D c ⟨J, ℓ⟩ ⟨Function.update J c true, ℓ'⟩ : ℤ) : ℚ) =
      diagramEdgeValue J c ℓ ℓ' := by
  rw [edgeIncidence_eq_edgeEntry hD]
  refine (congrArg (Int.cast (R := ℚ)) (if_pos ⟨hc, rfl⟩)).trans ?_
  rw [diagramEdgeValue, KhovanovR3.edgeValue, CubeCommutes.edgeCoeff, Int.cast_ite, Int.cast_ite,
    Int.cast_zero, mulCoeff_eq_cube, comulCoeff_eq_cube]
  rfl

/-- The map along an edge of the cube of modules of a planar diagram has the edge values as its
matrix. -/
theorem cubeOfModules_apply (hD : D.IsPlanar) (hc : J c = false) (v : (D.Circle J → Bool) → ℚ)
    (ℓ' : D.Circle (Function.update J c true) → Bool) :
    cubeOfModules D J c v ℓ' = ∑ ℓ, v ℓ * diagramEdgeValue J c ℓ ℓ' :=
  Finset.sum_congr rfl fun ℓ _ => congrArg (v ℓ * ·) (edgeIncidence_eq_edgeValue hD hc ℓ ℓ')

end SharedLemmasB.CubeEdges
