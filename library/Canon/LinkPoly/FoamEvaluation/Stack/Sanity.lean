/-
Tests for stacking.
-/
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.LinkPoly.FoamEvaluation.Membrane.Sanity
import Canon.LinkPoly.FoamEvaluation.Slab.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.SphereFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated

/-!
# Tests for stacking

* A stack has the triangles of both foams, the lower foam squeezed into the lower half and the
  upper one into the upper half, with their thicknesses.
* A facet of a foam lies in one of the stack of the same thickness, and the decorations multiply:
  the numerator of a colouring of a stack is the product of those of its two parts.
* The degrees of decorated foams add, so the decorations of neither foam are lost.
* Each foam keeps its cyclic orders, and over each segment of the middle web a lower and an upper
  triangle lie in one facet.
* Stacking empty foams gives the empty foam; two spheres stack to eight triangles, the first below.
* A cap on a cup, glued along a square circle, is a closed foam of forty triangles in which the
  walls join over each side of the square.
-/

namespace GlFoam.StackTest

open Witness Triangulation MembraneDataTest

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- A stack has the triangles of both foams. -/
theorem numTriangles_stack : (F.stack G).numTriangles = F.numTriangles + G.numTriangles := rfl

/-- The lower foam is squeezed into the lower half. -/
theorem lower_vertex (t : Fin F.numTriangles) (k : Fin 3) :
    (F.stack G).vertex (Fin.castAdd G.numTriangles t) k =
      ((F.vertex t k).1, (F.vertex t k).2 / 2) :=
  congrFun (F.stackVertex_castAdd G t) k

/-- The upper foam is squeezed into the upper half. -/
theorem upper_vertex (t : Fin G.numTriangles) (k : Fin 3) :
    (F.stack G).vertex (Fin.natAdd F.numTriangles t) k =
      ((G.vertex t k).1, ((G.vertex t k).2 + 1) / 2) :=
  congrFun (F.stackVertex_natAdd G t) k

/-- The thicknesses are kept. -/
theorem thickness_stack (t : Fin F.numTriangles) (u : Fin G.numTriangles) :
    (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.castAdd G.numTriangles t)) =
        F.thickness (F.toFoam.facet t) ∧
      (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.natAdd F.numTriangles u)) =
        G.thickness (G.toFoam.facet u) :=
  ⟨(F.stackThickness_lowerPart G (F.toFoam.facet t)).symm,
    (F.stackThickness_upperPart G (G.toFoam.facet u)).symm⟩

/-- The decorations multiply. -/
theorem numerator_mul {N : ℕ} (c : Colouring N (F.stack G).toFoam) :
    (F.stack G).numerator c =
      F.numerator (F.lowerColouring G c) * G.numerator (F.upperColouring G c) :=
  F.numerator_stack G c

/-- Empty foams stack to an empty foam. -/
theorem stack_empty (N : ℕ) :
    (emptyBetween.stack emptyBetween).numTriangles = 0 ∧
      (emptyBetween.stack emptyBetween).evaluation N = 1 :=
  ⟨rfl, evaluation_of_numTriangles_eq_zero (emptyBetween.stack emptyBetween).toDecoratedFoam rfl
    N⟩

/-- The degrees add, decorations included. -/
theorem degree_stack (N : ℕ) (hF : ∀ f, (F.decoration f).1 ≠ 0) (hG : ∀ f, (G.decoration f).1 ≠ 0) :
    (F.stack G).toDecoratedFoam.degree N =
      F.toDecoratedFoam.degree N + G.toDecoratedFoam.degree N :=
  FoamBetween.stack_decoratedDegree F G N hF hG

/-- Two spheres in the slab stack to eight triangles, the first in the lower half. -/
theorem stack_spheres :
    ((sphereBetween 1 Nat.one_pos 1).stack (sphereBetween 2 Nat.two_pos 1)).numTriangles = 8 ∧
      ((sphereBetween 1 Nat.one_pos 1).stack (sphereBetween 2 Nat.two_pos 1)).vertex
          (Fin.castAdd 4 (0 : Fin 4)) 0 = (((0 : ℝ), (0 : ℝ)), 1 / 8) := by
  refine ⟨rfl, ?_⟩
  have h := congrFun (FoamBetween.stackVertex_castAdd (sphereBetween 1 Nat.one_pos 1)
    (sphereBetween 2 Nat.two_pos 1) (0 : Fin 4)) 0
  refine h.trans ?_
  show (((slabTetra 0).1, (slabTetra 0).2 / 2) : (ℝ × ℝ) × ℝ) = _
  simp [slabTetra]
  norm_num

/-- The cyclic orders are kept. -/
theorem next_stack (s : Fin F.numTriangles × Fin 3) (u : Fin G.numTriangles × Fin 3) :
    (F.stack G).prev (F.lowerSide G s) = F.lowerSide G (F.prev s) ∧
      (F.stack G).prev (F.upperSide G u) = F.upperSide G (G.prev u) :=
  ⟨F.stackNext_lowerSide G s, F.stackNext_upperSide G u⟩

/-- Over a segment of the middle web a lower and an upper triangle lie in one facet. -/
theorem facets_glued (e : Fin Γ₁.numEdges) :
    ∃ s u, tail F.vertex s = (Γ₁.tail e, 1) ∧ head F.vertex s = (Γ₁.head e, 1) ∧
      tail G.vertex u = (Γ₁.head e, 0) ∧ head G.vertex u = (Γ₁.tail e, 0) ∧
      (F.stack G).toFoam.facet (Fin.castAdd G.numTriangles s.1) =
        (F.stack G).toFoam.facet (Fin.natAdd F.numTriangles u.1) :=
  ⟨F.topSide e, G.bottomSide e, (F.topSide_spec e).1, (F.topSide_spec e).2.1,
    (G.bottomSide_spec e).1, (G.bottomSide_spec e).2.1, Quot.sound (F.regularAdj_middle G e)⟩

/-- The cap on the square circle. -/
noncomputable def cap : FoamBetween squareCircle PlaneWeb.empty :=
  FoamBetween.membrane isSquareStep_cap

/-- The cap on the cup is a closed foam of forty triangles, and over each side of the square the
walls of the two lie in one facet. -/
theorem cap_on_cup :
    (MembraneTest.cup.stack cap).numTriangles = 40 ∧
      (MembraneTest.cup.stack cap).toFoam.IsClosed ∧
      ∀ e : Fin squareCircle.numEdges, ∃ s u,
        tail MembraneTest.cup.vertex s = (squareCircle.tail e, 1) ∧
          tail cap.vertex u = (squareCircle.head e, 0) ∧
          (MembraneTest.cup.stack cap).toFoam.facet (Fin.castAdd cap.numTriangles s.1) =
            (MembraneTest.cup.stack cap).toFoam.facet
              (Fin.natAdd MembraneTest.cup.numTriangles u.1) :=
  ⟨rfl, SlabTest.isClosed_between_empty _, fun e => by
    obtain ⟨s, u, hs, -, hu, -, h⟩ := facets_glued MembraneTest.cup cap e
    exact ⟨s, u, hs, hu, h⟩⟩

/-- The first of two spheres is the one below. -/
theorem stack_spheres_thickness :
    ∀ t : Fin ((sphereBetween 1 Nat.one_pos 1).stack (sphereBetween 2 Nat.two_pos 1)).numTriangles,
      (t : ℕ) = 0 → ((sphereBetween 1 Nat.one_pos 1).stack
        (sphereBetween 2 Nat.two_pos 1)).thickness
          (((sphereBetween 1 Nat.one_pos 1).stack
            (sphereBetween 2 Nat.two_pos 1)).toFoam.facet t) = 1 := by
  intro t ht
  obtain rfl : t = Fin.castAdd 4 (0 : Fin 4) := Fin.ext ht
  exact (thickness_stack (sphereBetween 1 Nat.one_pos 1) (sphereBetween 2 Nat.two_pos 1)
    (0 : Fin 4) (0 : Fin 4)).1

end GlFoam.StackTest
