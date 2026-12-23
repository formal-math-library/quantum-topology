/-
Membrane foams: the elementary foams between webs.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEmbedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLaws
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLink

/-!
# Membrane foams

Between two webs that differ by a unit of flow around a convex quadrilateral runs the foam made of
walls over the two webs and a membrane of thickness one in the middle plane.  Zips, unzips and
their coloured forms are of this kind.

## Main definitions

* `GlFoam.FoamBetween.membrane`: this foam, with the decorations one.
-/

namespace GlFoam

open Triangulation

/-- The elementary foam from `Γ` to a web `Γ'` that has one more unit of flow around the convex
quadrilateral `P`: the product of `Γ` up to the middle of the slab, that of `Γ'` from there on,
and in the middle plane the quadrilateral, of thickness one and oriented so that its boundary
runs along the gained flow, all decorations being one.  For two strands and a thick edge
it is the zip or the unzip, and from nothing to a quadrilateral circle it is a cup.

See more: robert-wagner-closed-formula-evaluation p.39
See more: khovanov-sl3-link-homology p.27
See more: khovanov-sl3-link-homology p.4
Convention: as in `Foam`, the cyclic order is given by its predecessor map: from a side s it runs to prev (prev s) and then to prev s and follows the left-hand rule (`Foam.IsEmbedded`), so prev turns by the right hand; all decorations are one; the membrane lies in the middle plane, at height one half. -/
noncomputable def FoamBetween.membrane {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) : FoamBetween Γ Γ' where
  toFoam := {
    numTriangles := membraneSize Γ Γ'
    vertex := membraneVertex Γ Γ' P
    prev := rightHandNext (membraneVertex Γ Γ' P)
    vertex_injective := membraneVertex_injective h
    triangle_injective := membraneTriangle_injective h
    sides_le := membrane_sides_le h
    regular_opposite := membrane_regular_opposite h
    prev_of_not_binding := membrane_next_of_not_binding
    prev_of_binding := membrane_next_of_binding h
    exists_thick := membrane_exists_thick h
    thickness := Quot.lift (membraneLabel Γ Γ') (membraneLabel_eq_of_regularAdj h)
    thickness_pos f := by
      induction f using Quot.ind with
      | _ t => exact membraneLabel_pos t
    flow := membrane_flow h
    link := membrane_link h
    compatible := membrane_compatible h }
  decoration _ := 1
  embedded := ⟨membrane_injOn (Γ := Γ) (Γ' := Γ') (P := P), h.membrane_affineIndependent,
    h.membrane_inter, fun s hs => by
      dsimp only [LeftHandOrder, id] at hs ⊢
      exact membrane_rightHandOrder h s hs⟩
  mem_slab := membrane_mem_slab (Γ := Γ) (Γ' := Γ') (P := P)
  lower_collar := membrane_lower_collar (Γ := Γ) (Γ' := Γ') (P := P)
  upper_collar := membrane_upper_collar (Γ := Γ) (Γ' := Γ') (P := P)
  boundary_mem_planes := membrane_boundary_mem_planes h

/-- The foam without decorations that underlies a membrane foam. -/
noncomputable def membraneFoam {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P) :
    Foam ((ℝ × ℝ) × ℝ) :=
  (FoamBetween.membrane h).toFoam

/-- A membrane foam lies in space as drawn. -/
theorem membraneFoam_isEmbedded {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) : (membraneFoam h).IsEmbedded id :=
  (FoamBetween.membrane h).embedded

end GlFoam
