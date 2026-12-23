/-
Tests for membrane foams.
-/
import Canon.LinkPoly.FoamEvaluation.Membrane
import Canon.LinkPoly.FoamEvaluation.MembraneData.Sanity
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.Lemmas.FurtherTheory.MembraneShape
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZipDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircleStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFaceSecond
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFaceSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces
import Mathlib.LinearAlgebra.Lagrange

/-!
# Tests for membrane foams

* The cup, from the empty web to a square circle, has twenty triangles of thickness one with
  decorations one; it is not closed.
* A membrane foam has over each segment of either web a fan of the thickness of that segment,
  and a membrane of thickness one that runs along the gained flow, and nothing else.
* The zip at a curl has a binding: a thick sheet of thickness two, met by the right-hand rule
  before the membrane and then the lower sheet, and directed against both.
* The cyclic orders of a membrane foam are the only ones by the right-hand rule on its triangles.
* The boundary runs along the upper web and against the lower one, and the triangles in the middle
  plane fill the quadrilateral and nothing else.
* For `gl_2` the foams at a curl between the thick edge and the smoothing have degree one, either
  way.
* The sphere made of a cap on the cup evaluates to `-1` for one pigment and to zero otherwise,
  and its degree for `N + 1` pigments is `-2 N`.
* At a square face the foams to and from the two reductions exist.  For three pigments there and
  back from the first reduction is minus the identity, and from either reduction to the other is
  zero: these are relations (7), (9) and (10) of Khovanov's Proposition 9.
-/

namespace GlFoam

/-- The foam in space that underlies a membrane foam. -/
noncomputable def FoamBetween.membrane.underlyingFoam {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) : Foam ((ℝ × ℝ) × ℝ) :=
  membraneFoam h

namespace MembraneTest

open Witness Triangulation MembraneDataTest

/-- The cup on the square circle. -/
noncomputable def cup : FoamBetween PlaneWeb.empty squareCircle :=
  FoamBetween.membrane isSquareStep_cup

/-- The cup has twenty triangles, all of thickness one, and the decoration one. -/
theorem cup_shape : cup.numTriangles = 20 ∧ (∀ t, cup.thickness (cup.toFoam.facet t) = 1) ∧
    ∀ f, cup.decoration f = 1 :=
  ⟨rfl, cup_label.2, fun _ => rfl⟩

/-- A triangle of a membrane lies in the middle plane. -/
theorem cup_middle_plane : ∃ t, ∀ k, (cup.vertex t k).2 = 1 / 2 := by
  refine ⟨Fin.natAdd _ (Fin.natAdd _ 0), fun k => ?_⟩
  show (membraneVertex PlaneWeb.empty squareCircle squareCorner _ k).2 = 1 / 2
  simp only [membraneVertex, Fin.append_right]
  fin_cases k <;> rfl

/-- A triangle of the wall over a segment of either web has the thickness of that segment. -/
theorem wall_thickness {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P)
    (i : Fin (Γ.numEdges * 4)) (i' : Fin (Γ'.numEdges * 4)) :
    (FoamBetween.membrane h).thickness
        ((FoamBetween.membrane h).toFoam.facet (Fin.castAdd _ i)) =
      Γ.thickness (finProdFinEquiv.symm i).1 ∧
    (FoamBetween.membrane h).thickness
        ((FoamBetween.membrane h).toFoam.facet (Fin.natAdd _ (Fin.castAdd 4 i'))) =
      Γ'.thickness (finProdFinEquiv.symm i').1 := by
  constructor
  · show membraneLabel Γ Γ' _ = _
    simp [membraneLabel]
  · show membraneLabel Γ Γ' _ = _
    simp [membraneLabel]

/-- A membrane foam is undecorated: all its decorations are one. -/
theorem decoration_eq_one {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P)
    (f : Facet (FoamBetween.membrane h).vertex) : (FoamBetween.membrane h).decoration f = 1 :=
  rfl

/-- Each triangle of a membrane foam lies over one segment of the lower web in the lower half of
the slab, over one of the upper web in the upper half, or in the middle plane. -/
theorem membrane_location {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P)
    (t : Fin (FoamBetween.membrane h).numTriangles) :
    (∃ e, ∀ k, ((FoamBetween.membrane h).vertex t k).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧
        ((FoamBetween.membrane h).vertex t k).2 ∈ Set.Icc (0 : ℝ) (1 / 2)) ∨
      (∃ e, ∀ k, ((FoamBetween.membrane h).vertex t k).1 ∈ segment ℝ (Γ'.tail e) (Γ'.head e) ∧
        ((FoamBetween.membrane h).vertex t k).2 ∈ Set.Icc (1 / 2 : ℝ) 1) ∨
      ∀ k, ((FoamBetween.membrane h).vertex t k).2 = 1 / 2 := by
  have mid : ∀ x y : ℝ × ℝ, (1 / 2 : ℝ) • (x + y) ∈ segment ℝ x y := fun x y =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  have e := membraneVertex_membraneFan (Γ := Γ) (Γ' := Γ') P i j
  change (∃ a, ∀ k, (membraneVertex Γ Γ' P _ k).1 ∈ _ ∧ (membraneVertex Γ Γ' P _ k).2 ∈ _) ∨
    (∃ a, ∀ k, (membraneVertex Γ Γ' P _ k).1 ∈ _ ∧ (membraneVertex Γ Γ' P _ k).2 ∈ _) ∨
    ∀ k, (membraneVertex Γ Γ' P _ k).2 = _
  rw [e]
  rcases i with a | a | u
  · refine Or.inl ⟨a, fun k => ?_⟩
    have hm : (1 / 2 : ℝ) • (Γ.head a + Γ.tail a) ∈ segment ℝ (Γ.tail a) (Γ.head a) := by
      rw [segment_symm]
      exact mid _ _
    fin_cases j <;> fin_cases k <;>
      simp [fanCorner, fanCentre, left_mem_segment, right_mem_segment] <;> (try norm_num) <;>
      simpa [smul_add] using hm
  · refine Or.inr (Or.inl ⟨a, fun k => ?_⟩)
    have hm := mid (Γ'.tail a) (Γ'.head a)
    fin_cases j <;> fin_cases k <;>
      simp [fanCorner, fanCentre, left_mem_segment, right_mem_segment] <;> (try norm_num) <;>
      simpa [smul_add] using hm
  · exact Or.inr (Or.inr fun k => by fin_cases k <;> rfl)

/-- The cyclic orders of a membrane foam are forced by its triangles: they keep the laws of a
foam with the right-hand rule, and no others do. -/
theorem next_forced {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P) :
    IsRightHanded (FoamBetween.membrane h).vertex (FoamBetween.membrane h).prev ∧
      ∀ next, IsRightHanded (FoamBetween.membrane h).vertex next →
        (∀ s, ¬ IsBinding (FoamBetween.membrane h).vertex s → next s = s) →
        next = (FoamBetween.membrane h).prev := by
  classical
  refine ⟨⟨(FoamBetween.membrane h).vertex_injective, (FoamBetween.membrane h).prev_of_binding,
    (FoamBetween.membrane h).exists_thick, (FoamBetween.membrane h).embedded.2.2.2⟩,
    fun next hn hne => funext fun s => ?_⟩
  show next s = rightHandNext (FoamBetween.membrane h).vertex s
  by_cases hb : IsBinding (FoamBetween.membrane h).vertex s
  · obtain ⟨a, b, c, hth, hab, hbc, hca, m1, m2, m3, hall, g1, g2, g3, g4⟩ :=
      hn.exists_thick_side hb
    have hsides : sidesAlong (FoamBetween.membrane h).vertex a = {a, b, c} := by
      ext x
      simp [sidesAlong, (hall a).2 (Or.inl rfl), hall]
    have ho := hn.order a hth
    rw [hab, hbc] at ho
    obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec (label := fun _ => 0) hn.vertex_injective
      ⟨hsides, m1.symm, m2.symm, m3.symm, g1, g2, g3, g4, rfl, ho⟩
    rcases (hall s).1 rfl with rfl | rfl | rfl
    exacts [hab.trans e₁.symm, hbc.trans e₂.symm, hca.trans e₃.symm]
  · exact (hne s hb).trans (rightHandNext_of_not_binding hb).symm

/-- The cup is not closed. -/
theorem cup_not_closed : ¬ cup.toFoam.IsClosed := by
  intro h
  let e : Fin squareCircle.numEdges := ⟨0, by decide⟩
  exact h (rimSide PlaneWeb.empty squareCircle (Sum.inr (Sum.inl e)) 0)
    ((congrArg Finset.card (sidesAlong_top isSquareStep_cup e)).trans (Finset.card_singleton _))

open DrawnDiagram in
/-- The zip at the crossing of a curl: from the smoothing to the web with an edge of thickness `2`.
Along the middle of that edge runs a binding.  Its thick side, of thickness `2`, runs downwards,
so the binding runs up, and turning about this by the right-hand rule one meets after the thick
sheet the membrane, in the middle plane, and then the lower sheet, which goes down. -/
theorem zip_binding :
    ∃ h : IsSquareStep ((curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩)
      ((curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
      ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)],
    ∃ s, IsThick (FoamBetween.membrane h).vertex (FoamBetween.membrane h).prev s ∧
      (FoamBetween.membrane h).thickness ((FoamBetween.membrane h).toFoam.facet s.1) = 2 ∧
      tail (FoamBetween.membrane h).vertex s = (((1 : ℝ) / 2, 3 / 2), 1 / 2) ∧
      head (FoamBetween.membrane h).vertex s = (((1 : ℝ) / 2, 1 / 2), 1 / 2) ∧
      (∀ k, ((FoamBetween.membrane h).vertex
        ((FoamBetween.membrane h).prev s).1 k).2 = 1 / 2) ∧
      ∃ k, ((FoamBetween.membrane h).vertex
        ((FoamBetween.membrane h).prev
          ((FoamBetween.membrane h).prev s)).1 k).2 < 1 / 2 := by
  obtain ⟨t, hth, hw, ht, hh, hm, hl⟩ := FurtherTheory.Membrane.zip_binding
  exact ⟨FurtherTheory.Membrane.curl_step, t, hth, hw, ht, hh, hm, hl⟩

/-- The foam under a membrane foam is that of `FoamBetween.membrane`: the geometry tested below
is its geometry. -/
theorem underlyingFoam_eq {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) :
    FoamBetween.membrane.underlyingFoam h = (FoamBetween.membrane h).toFoam :=
  rfl

/-- Over each segment of the upper web a side lies in the upper plane and runs along it. -/
theorem upper_boundary_runs_along {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) (e : Fin Γ'.numEdges) :
    ∃ s, tail (FoamBetween.membrane.underlyingFoam h).vertex s = (Γ'.tail e, 1) ∧
      head (FoamBetween.membrane.underlyingFoam h).vertex s = (Γ'.head e, 1) :=
  ⟨rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1⟩

/-- Over each segment of the lower web a side lies in the lower plane and runs against it. -/
theorem lower_boundary_runs_against {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) (e : Fin Γ.numEdges) :
    ∃ s, tail (FoamBetween.membrane.underlyingFoam h).vertex s = (Γ.head e, 0) ∧
      head (FoamBetween.membrane.underlyingFoam h).vertex s = (Γ.tail e, 0) :=
  ⟨rimSide Γ Γ' (Sum.inl e) 0, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1⟩

/-- A triangle in the middle plane runs along each side of the quadrilateral in the direction in
which the flow grows. -/
theorem membrane_runs_along_gain {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) (j : Fin 4) :
    ∃ t, (∀ k, ((FoamBetween.membrane.underlyingFoam h).vertex t k).2 = 1 / 2) ∧
      (FoamBetween.membrane.underlyingFoam h).vertex t 0 = (P j, 1 / 2) ∧
      (FoamBetween.membrane.underlyingFoam h).vertex t 1 = (P (j + 1), 1 / 2) := by
  have e := membraneVertex_membraneFan (Γ := Γ) (Γ' := Γ') P (Sum.inr (Sum.inr ())) j
  refine ⟨membraneFan Γ Γ' (Sum.inr (Sum.inr ())) j, fun k => ?_, congrFun e 0, congrFun e 1⟩
  show (membraneVertex Γ Γ' P _ k).2 = 1 / 2
  rw [e]
  fin_cases k <;> rfl

/-- The triangles in the middle plane fill the quadrilateral and nothing else. -/
theorem middle_plane_fills_quadrilateral {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) (q : ℝ × ℝ) :
    q ∈ convexHull ℝ (Set.range P) ↔
      ∃ t, (∀ k, ((FoamBetween.membrane.underlyingFoam h).vertex t k).2 = 1 / 2) ∧
        (q, (1 : ℝ) / 2) ∈
          convexHull ℝ (Set.range ((FoamBetween.membrane.underlyingFoam h).vertex t)) := by
  refine ⟨fun hq => ?_, fun ⟨t, ht, hq⟩ => ?_⟩
  · obtain ⟨j, hj⟩ := FurtherTheory.Membrane.exists_fan_triangle h hq
    refine ⟨membraneFan Γ Γ' (Sum.inr (Sum.inr ())) j, fun k => ?_, ?_⟩
    · show (membraneVertex Γ Γ' P _ k).2 = 1 / 2
      rw [membraneVertex_membraneFan]
      fin_cases k <;> rfl
    · have e : membraneVertex Γ Γ' P (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) j) =
          middleLift ∘ ![P j, P (j + 1), quadCentre P] := by
        rw [membraneVertex_membraneFan]
        funext k
        fin_cases k <;> simp [fanCorner, fanCentre, middleLift_apply]
      show (q, (1 : ℝ) / 2) ∈ convexHull ℝ (Set.range (membraneVertex Γ Γ' P _))
      rw [e, Set.range_comp, ← AffineMap.image_convexHull]
      exact ⟨q, hj, middleLift_apply q⟩
  · exact convexHull_min (t := LinearMap.fst ℝ (ℝ × ℝ) ℝ ⁻¹' convexHull ℝ (Set.range P))
      (Set.range_subset_iff.2 (FurtherTheory.Membrane.middle_in_quad t ht))
      ((convex_convexHull ℝ _).linear_preimage _) hq

/-- What lies in the middle plane has thickness one. -/
theorem middle_plane_thickness {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (h : IsSquareStep Γ Γ' P) (t : Fin (FoamBetween.membrane.underlyingFoam h).numTriangles)
    (ht : ∀ k, ((FoamBetween.membrane.underlyingFoam h).vertex t k).2 = 1 / 2) :
    (FoamBetween.membrane.underlyingFoam h).thickness
      ((FoamBetween.membrane.underlyingFoam h).facet t) = 1 := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  show membraneLabel Γ Γ' _ = 1
  have h2 : (membraneVertex Γ Γ' P (membraneFan Γ Γ' i j) 2).2 = 1 / 2 := ht 2
  rw [membraneVertex_membraneFan] at h2
  rw [membraneLabel_membraneFan]
  rcases i with e | e | u
  · simp [fanCentre] at h2
    norm_num at h2
  · simp [fanCentre] at h2
    norm_num at h2
  · rfl

open DrawnDiagram in
/-- About the binding of the zip the sheet that the right hand meets after the thick one is the
membrane: every thick side downwards along it is followed by a triangle in the middle plane. -/
theorem zip_order_about_binding
    (h : IsSquareStep ((curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩)
      ((curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
      ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)])
    (s : Fin (FoamBetween.membrane.underlyingFoam h).numTriangles × Fin 3)
    (hs : IsThick (FoamBetween.membrane.underlyingFoam h).vertex
      (FoamBetween.membrane.underlyingFoam h).prev s)
    (ht : tail (FoamBetween.membrane.underlyingFoam h).vertex s = (((1 : ℝ) / 2, 3 / 2), 1 / 2))
    (hh : head (FoamBetween.membrane.underlyingFoam h).vertex s = (((1 : ℝ) / 2, 1 / 2), 1 / 2))
    (k : Fin 3) :
    ((FoamBetween.membrane.underlyingFoam h).vertex
      ((FoamBetween.membrane.underlyingFoam h).prev s).1 k).2 = 1 / 2 := by
  obtain ⟨t, hth, -, e₁, e₂, hm, -⟩ := FurtherTheory.Membrane.zip_binding
  obtain rfl : s = t :=
    FurtherTheory.Membrane.thick_unique h hs hth (ht.trans e₁.symm) (hh.trans e₂.symm)
  exact hm k

open DrawnDiagram in
/-- For `gl_2` the unzip at the crossing of a curl has degree one, so that with the shift by one
the differential keeps the grading. -/
theorem unzip_degree :
    ∃ h : IsSquareStep ((curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
      ((curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩)
      ![(curl true 1 one_pos).node (0 : Fin 1) 6, (curl true 1 one_pos).node (0 : Fin 1) 7,
        (curl true 1 one_pos).node (0 : Fin 1) 4, (curl true 1 one_pos).node (0 : Fin 1) 5],
      (FoamBetween.membrane h).toDecoratedFoam.degree 2 = 1 := by
  have h := (curl true 1 one_pos).isSquareStep_resolution_symm
    (r := fun _ => ⟨0, by simp⟩) (r' := fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
    (c := (0 : Fin 1)) (fun c' hc => absurd (Subsingleton.elim (α := Fin 1) c' 0) hc) rfl
  exact ⟨h, CurlZip.degree_membrane rfl rfl h rfl⟩

open DrawnDiagram CurlZip ResolutionValues IntegerWebs in
/-- For `gl_2` the zip at the crossing of a curl, the membrane read the other way, has degree one
as well. -/
theorem zip_degree :
    ∃ h : IsSquareStep ((curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩)
      ((curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
      ![(curl true 1 one_pos).node (0 : Fin 1) 5, (curl true 1 one_pos).node (0 : Fin 1) 4,
        (curl true 1 one_pos).node (0 : Fin 1) 7, (curl true 1 one_pos).node (0 : Fin 1) 6],
      (FoamBetween.membrane h).toDecoratedFoam.degree 2 = 1 := by
  classical
  let D := curl true 1 one_pos
  let r : D.State := fun _ => ⟨1, by simp [D, leftColour, rightColour]⟩
  let r' : D.State := fun _ => ⟨0, by simp⟩
  have h : IsSquareStep (D.resolution r') (D.resolution r)
      ![D.node (0 : Fin 1) 5, D.node (0 : Fin 1) 4, D.node (0 : Fin 1) 7, D.node (0 : Fin 1) 6] :=
    D.isSquareStep_resolution (fun c' hc => absurd (Subsingleton.elim (α := Fin 1) c' 0) hc) rfl
  obtain ⟨γ, γ', ⟨hγ, hb⟩, hγ', hb'⟩ := exists_colourings (r := r) (r' := r') rfl rfl 0
  have hne : FoamBetween.colourMatrix 2 (FoamBetween.membrane h) γ' γ ≠ 0 := by
    refine colourMatrix_membrane_ne_zero h (x := .inr (0, 3))
      (by rw [curl_piece_thickness, curl_piece_thickness]; decide) hγ' hγ (a := (0 : Fin 2)) ?_
    rw [hb, hb']
    intro x i
    rw [curl_piece_thickness, curl_piece_thickness]
    clear hb hb' h
    revert x i
    decide +kernel
  obtain ⟨cW, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨h, D.degree_membrane_resolution h (.inl rfl) (.inl rfl) cW
    ((D.isThinning_pieceThickness r').isFillable (N := 2) _
      ((FoamBetween.membrane h).isColouring_bottomPigments cW))
    ((D.isThinning_pieceThickness r).isFillable (N := 2) _
      ((FoamBetween.membrane h).isColouring_topPigments cW))⟩

open PlaneWeb in
/-- On the cup every pigment set is that of the membrane: the circle gains one unit of the
pigment of the membrane all round. -/
theorem cup_pigments {N : ℕ}
    (c : Colouring N (membraneFoam isSquareStep_squareCircle)) :
    ∃ p, ∀ t, c.pigments t = {p} := by
  classical
  let h := isSquareStep_squareCircle
  obtain ⟨p, hp⟩ := exists_membranePigment h c
  refine ⟨p, fun t => ?_⟩
  obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
  rw [pigments_membraneFan]
  rcases f with e | e | u
  · exact e.elim0
  · rw [← topPigments_membrane]
    ext i
    have := pigmentFlow_membrane h c i (squareCircle.tail e) (squareCircle.head e)
    rw [pigmentFlow_eq, pigmentFlow_eq_zero _ _ _ fun e' => e'.elim0] at this
    have hq : ((Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j = squareCircle.tail e ∧
          Witness.squareCorner (j + 1) = squareCircle.head e).card : ℤ) -
        (Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j = squareCircle.head e ∧
          Witness.squareCorner (j + 1) = squareCircle.tail e).card = 1 := by
      change Fin 4 at e
      show ((Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j = Witness.squareCorner e ∧
          Witness.squareCorner (j + 1) = Witness.squareCorner (e + 1)).card : ℤ) -
        (Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j = Witness.squareCorner (e + 1) ∧
          Witness.squareCorner (j + 1) = Witness.squareCorner e).card = 1
      simp only [Witness.squareCorner_injective.eq_iff]
      clear this
      revert e
      decide
    rw [hq, zero_add, mul_one, hp] at this
    by_cases h₁ : i ∈ (FoamBetween.membrane h).topPigments c e <;>
      by_cases h₂ : i = p <;> simp_all
  · exact hp

open PlaneWeb in
/-- On the cap every pigment set is that of the membrane. -/
theorem cap_pigments {N : ℕ}
    (c : Colouring N (membraneFoam isSquareStep_squareCircle.symm)) :
    ∃ p, ∀ t, c.pigments t = {p} := by
  classical
  let h := isSquareStep_squareCircle.symm
  obtain ⟨p, hp⟩ := exists_membranePigment h c
  refine ⟨p, fun t => ?_⟩
  obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
  rw [pigments_membraneFan]
  rcases f with e | e | u
  · rw [← bottomPigments_membrane]
    ext i
    have := pigmentFlow_membrane h c i (squareCircle.tail e) (squareCircle.head e)
    rw [pigmentFlow_eq, pigmentFlow_eq_zero _ _ _ fun e' => e'.elim0] at this
    have hq : ((Finset.univ.filter fun j : Fin 4 =>
          (Witness.squareCorner ∘ Fin.rev) j = squareCircle.tail e ∧
            (Witness.squareCorner ∘ Fin.rev) (j + 1) = squareCircle.head e).card : ℤ) -
        (Finset.univ.filter fun j : Fin 4 =>
          (Witness.squareCorner ∘ Fin.rev) j = squareCircle.head e ∧
            (Witness.squareCorner ∘ Fin.rev) (j + 1) = squareCircle.tail e).card = -1 := by
      change Fin 4 at e
      show ((Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j.rev = Witness.squareCorner e ∧
          Witness.squareCorner (j + 1).rev = Witness.squareCorner (e + 1)).card : ℤ) -
        (Finset.univ.filter fun j : Fin 4 => Witness.squareCorner j.rev = Witness.squareCorner (e + 1) ∧
          Witness.squareCorner (j + 1).rev = Witness.squareCorner e).card = -1
      simp only [Witness.squareCorner_injective.eq_iff]
      clear this
      revert e
      decide
    rw [hq, hp] at this
    by_cases h₁ : i ∈ (FoamBetween.membrane h).bottomPigments c e <;>
      by_cases h₂ : i = p <;> simp_all
  · exact e.elim0
  · exact hp

open FoamBetween in
/-- The cup and the cap are discs. -/
theorem eulerChar_cup_cap :
    eulerChar (membraneVertex PlaneWeb.empty squareCircle Witness.squareCorner) Finset.univ = 1 ∧
      eulerChar (membraneVertex squareCircle PlaneWeb.empty (Witness.squareCorner ∘ Fin.rev))
        Finset.univ = 1 ∧
      squareCircle.eulerOf Finset.univ = 0 := by
  classical
  have huniv : ∀ (Γ Γ' : PlaneWeb),
      (((Finset.univ : Finset (Fin Γ.numEdges)).disjSum
        ((Finset.univ : Finset (Fin Γ'.numEdges)).disjSum (Finset.univ : Finset Unit))) ×ˢ
          (Finset.univ : Finset (Fin 4))).image (fun x => membraneFan Γ Γ' x.1 x.2) =
        Finset.univ := fun Γ Γ' => Finset.eq_univ_iff_forall.2 fun t => by
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    refine Finset.mem_image.2 ⟨(f, k), ?_, rfl⟩
    rcases f with e | e | u <;> simp
  let side : Fin 4 → Sym2 (ℝ × ℝ) := fun k => s(Witness.squareCorner k, Witness.squareCorner (k + 1))
  have hinj : Function.Injective side := fun a b e => squareCircle.eq_of_ends e
  have hside : pairEuler (Finset.univ.image side) = 0 := by
    rw [pairEuler, pairEnds_sides, Finset.card_image_of_injective _ Witness.squareCorner_injective,
      Finset.card_image_of_injective _ hinj, sub_self]
  have he : ∀ e : Fin PlaneWeb.empty.numEdges, False := fun e => e.elim0
  refine ⟨?_, ?_, ?_⟩
  · have := eulerChar_membraneFans isSquareStep_squareCircle Finset.univ Finset.univ
      (Finset.univ : Finset Unit)
    rw [huniv] at this
    rw [this]
    have hU : (Finset.univ : Finset (Fin PlaneWeb.empty.numEdges)).image
        (fun e => s(PlaneWeb.empty.tail e, PlaneWeb.empty.head e)) ∪
        (Finset.univ : Finset (Fin squareCircle.numEdges)).image
          (fun e => s(squareCircle.tail e, squareCircle.head e)) ∪
        (Finset.univ : Finset Unit).biUnion (fun _ =>
          Finset.univ.image fun k => s(Witness.squareCorner k, Witness.squareCorner (k + 1))) =
        Finset.univ.image side := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨e, -⟩ | ⟨e, rfl⟩) | ⟨-, k, rfl⟩)
        exacts [(he e).elim, ⟨e, rfl⟩, ⟨k, rfl⟩]
      · rintro ⟨k, rfl⟩
        exact Or.inr ⟨(), k, rfl⟩
    rw [hU, hside]
    rfl
  · have := eulerChar_membraneFans isSquareStep_squareCircle.symm Finset.univ Finset.univ
      (Finset.univ : Finset Unit)
    rw [huniv] at this
    rw [this]
    have hU : (Finset.univ : Finset (Fin squareCircle.numEdges)).image
          (fun e => s(squareCircle.tail e, squareCircle.head e)) ∪
        (Finset.univ : Finset (Fin PlaneWeb.empty.numEdges)).image
          (fun e => s(PlaneWeb.empty.tail e, PlaneWeb.empty.head e)) ∪
        (Finset.univ : Finset Unit).biUnion (fun _ => Finset.univ.image fun k =>
          s((Witness.squareCorner ∘ Fin.rev) k, (Witness.squareCorner ∘ Fin.rev) (k + 1))) =
        Finset.univ.image side := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨e, rfl⟩ | ⟨e, -⟩) | ⟨-, k, rfl⟩)
        · exact ⟨e, rfl⟩
        · exact (he e).elim
        · refine ⟨(k + 1).rev, ?_⟩
          show s(Witness.squareCorner (k + 1).rev, Witness.squareCorner ((k + 1).rev + 1)) =
            s(Witness.squareCorner k.rev, Witness.squareCorner (k + 1).rev)
          rw [(by decide : ∀ k : Fin 4, (k + 1).rev + 1 = k.rev) k, Sym2.eq_swap]
      · rintro ⟨k, rfl⟩
        exact Or.inl (Or.inl ⟨k, rfl⟩)
    rw [hU, hside]
    rfl
  · have h1 : (Finset.univ.image Witness.squareCorner ∪
        Finset.univ.image fun k : Fin 4 => Witness.squareCorner (k + 1)) =
          Finset.univ.image Witness.squareCorner :=
      Finset.union_eq_left.2 fun x hx => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    show ((Finset.univ.image Witness.squareCorner ∪
      Finset.univ.image fun k : Fin 4 => Witness.squareCorner (k + 1)).card : ℤ) -
        (Finset.univ : Finset (Fin 4)).card = 0
    rw [h1, Finset.card_image_of_injective _ Witness.squareCorner_injective, sub_self]

/-- The differences that a pigment `p` puts into a denominator, with their sign. -/
theorem prod_pairs_containing {N : ℕ} {K : Type} [CommRing K] (x : Fin N → K) (p : Fin N) :
    (∏ a ∈ Finset.univ.filter (fun a : Fin N × Fin N => a.1 < a.2 ∧ (a.1 = p ∨ a.2 = p)),
        (x a.1 - x a.2)) = (-1) ^ (p : ℕ) * ∏ b ∈ Finset.univ.erase p, (x p - x b) := by
  classical
  have hf : (Finset.univ.erase p).filter (fun b => b < p) = Finset.Iio p := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  calc (∏ a ∈ Finset.univ.filter (fun a : Fin N × Fin N => a.1 < a.2 ∧ (a.1 = p ∨ a.2 = p)),
        (x a.1 - x a.2))
      = ∏ b ∈ Finset.univ.erase p, (if b < p then (-1 : K) else 1) * (x p - x b) := by
        refine Finset.prod_nbij' (fun a => if a.1 = p then a.2 else a.1)
          (fun b => if b < p then (b, p) else (p, b)) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          split_ifs with h
          · exact fun e => absurd ha.1 (by rw [h, e]; exact lt_irrefl _)
          · exact h
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact ⟨h, Or.inr rfl⟩
          · exact ⟨lt_of_le_of_ne (not_lt.1 h) (Ne.symm hb), Or.inl rfl⟩
        · rintro ⟨a, b⟩ ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases ha.2 with rfl | rfl
          · simp [not_lt.2 ha.1.le]
          · simp [ha.1, ne_of_lt ha.1]
        · intro b hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
          by_cases h : b < p <;> simp [h, hb]
        · rintro ⟨a, b⟩ ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases ha.2 with rfl | rfl
          · simp [not_lt.2 ha.1.le]
          · simp [ha.1, ne_of_lt ha.1]
    _ = (-1) ^ (p : ℕ) * ∏ b ∈ Finset.univ.erase p, (x p - x b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
          mul_one, hf, Fin.card_Iio]

/-- A foam with one constant colouring for each pigment, no decorations and Euler characteristic
two has the value of the sphere: `-1` for one pigment and zero otherwise. -/
theorem evaluation_of_sphere {α : Type} [DecidableEq α] (S : DecoratedFoam α) (N : ℕ)
    (col : Fin N ≃ Colouring N S.toFoam) (hcol : ∀ p t, (col p).pigments t = {p})
    (hnum : ∀ c : Colouring N S.toFoam, S.numerator c = 1)
    (hχ : eulerChar S.vertex Finset.univ = 2) :
    S.evaluation N = if N = 1 then -1 else 0 := by
  classical
  let x : Fin N → FractionRing (MvPolynomial (Fin N) ℤ) := fun i =>
    algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X i)
  have hmono : ∀ p i, eulerChar S.vertex ((col p).monochrome i) = if i = p then 2 else 0 := by
    intro p i
    by_cases h : i = p
    · rw [Colouring.monochrome, Finset.filter_true_of_mem fun t _ => by
        rw [hcol]; exact Finset.mem_singleton.2 h, hχ, if_pos h]
    · rw [Colouring.monochrome, Finset.filter_false_of_mem fun t _ => by
        rw [hcol]; exact fun e => h (Finset.mem_singleton.1 e), if_neg h]
      simp [eulerChar]
  have hbi : ∀ p i j, eulerChar S.vertex ((col p).bichrome i j) =
      if ¬ (i = p ↔ j = p) then 2 else 0 := by
    intro p i j
    by_cases h : ¬ (i = p ↔ j = p)
    · rw [Colouring.bichrome, Finset.filter_true_of_mem fun t _ => by
        simpa only [hcol, Finset.mem_singleton] using h, hχ, if_pos h]
    · rw [Colouring.bichrome, Finset.filter_false_of_mem fun t _ => by
        simpa only [hcol, Finset.mem_singleton] using h, if_neg h]
      simp [eulerChar]
  have hs : ∀ p, (col p).sign = (p : ℕ) + 1 := by
    intro p
    rw [Colouring.sign, Finset.sum_eq_zero (s := Finset.univ.filter _) fun a ha => ?_, add_zero,
      Finset.sum_eq_single p (fun i _ hi => by rw [hmono, if_neg hi]; simp)
        (fun hn => absurd (Finset.mem_univ p) hn)]
    · rw [hmono, if_pos rfl]
      norm_num
    · have hlt : a.1 < a.2 := (Finset.mem_filter.1 ha).2
      have : (col p).positiveCircleCount a.1 a.2 = 0 := by
        refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans (Set.ncard_empty _)
        rintro C ⟨⟨s, ⟨-, hs⟩, -⟩, -⟩
        simp only [hcol, Finset.mem_singleton] at hs
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact absurd hlt (by rw [h₁, h₂]; exact lt_irrefl _)
      rw [this]
      rfl
  have hd : ∀ p, (col p).denominator =
      (-1) ^ (p : ℕ) * ∏ b ∈ Finset.univ.erase p, (x p - x b) := by
    intro p
    rw [← prod_pairs_containing, Colouring.denominator, ← Finset.filter_filter,
      Finset.prod_filter (p := fun a : Fin N × Fin N => a.1 = p ∨ a.2 = p)]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hlt : a.1 < a.2 := (Finset.mem_filter.1 ha).2
    rw [hbi, map_sub]
    by_cases h₁ : a.1 = p <;> by_cases h₂ : a.2 = p <;> simp [h₁, h₂, x]
    exact absurd hlt (by rw [h₁, h₂]; exact lt_irrefl _)
  have hval : ∀ p, S.colourValue (col p) = -(∏ b ∈ Finset.univ.erase p, (x p - x b))⁻¹ := by
    intro p
    rw [DecoratedFoam.colourValue, hnum, hs, hd, map_one, one_div, mul_inv, ← mul_assoc,
      ← inv_pow, inv_neg_one, show ((p : ℕ) : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, ← pow_add, show (p : ℕ) + 1 + p = 2 * p + 1 by omega, pow_succ, pow_mul]
    simp
  have hx : Function.Injective x := fun a b e =>
    MvPolynomial.X_injective (IsFractionRing.injective _ _ e)
  rw [DecoratedFoam.evaluation, ← col.sum_comp]
  simp only [hval, Finset.sum_neg_distrib]
  split_ifs with hN
  · subst hN
    simp
  · rcases Nat.lt_or_ge N 1 with h0 | h1
    · obtain rfl : N = 0 := by omega
      simp
    · have := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin N))) (v := x)
        hx.injOn (P := 1) (by simp; omega)
      simp only [Polynomial.eval_one, one_div, Finset.card_univ, Fintype.card_fin] at this
      rw [← this, Polynomial.coeff_one, if_neg (by omega), neg_zero]

/-- A membrane foam has the numerator one. -/
theorem numerator_eq_one {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (hs : IsSquareStep Γ Γ' P)
    (c : Colouring N (FoamBetween.membrane hs).toFoam) :
    (FoamBetween.membrane hs).numerator c = 1 :=
  Finset.prod_eq_one fun f _ => by
    rw [decoration_eq_one hs]
    exact map_one _

/-- The triangles of the cap on the cup have thickness one. -/
theorem cap_on_cup_thickness
    (t : Fin (membraneSize PlaneWeb.empty squareCircle + membraneSize squareCircle PlaneWeb.empty)) :
    (FoamBetween.membrane isSquareStep_squareCircle).stackLabel
      (FoamBetween.membrane isSquareStep_squareCircle.symm) t = 1 := by
  rw [FoamBetween.stackLabel]
  induction t using Fin.addCases with
  | left a => exact (Fin.append_left _ _ a).trans (cup_label.2 a)
  | right a =>
    refine (Fin.append_right _ _ a).trans ?_
    show membraneLabel squareCircle PlaneWeb.empty a = 1
    induction a using Fin.addCases with
    | left u => exact (Fin.append_left _ _ u).trans rfl
    | right u =>
      induction u using Fin.addCases with
      | left v => exact ((finProdFinEquiv.symm v).1 : Fin 0).elim0
      | right v => simp [membraneLabel]

/-- The cap on the cup is a sphere: its value is `-1` for one pigment and zero for any other
number. -/
theorem cap_on_cup_value (N : ℕ) :
    ((FoamBetween.membrane isSquareStep_squareCircle).stack
      (FoamBetween.membrane isSquareStep_squareCircle.symm)).evaluation N =
        if N = 1 then -1 else 0 := by
  classical
  set F := FoamBetween.membrane isSquareStep_squareCircle
  set G := FoamBetween.membrane isSquareStep_squareCircle.symm
  have hS : ∀ f, (F.stack G).thickness f = 1 := fun f => by
    induction f using Quot.ind with
    | _ t => exact cap_on_cup_thickness t
  let col : Fin N → Colouring N (F.stack G).toFoam := fun p =>
    ⟨fun _ => {p}, fun f => by rw [hS f, Finset.card_singleton], fun _ _ => Finset.union_self _⟩
  have hinj : Function.Injective col := fun a b e => Finset.singleton_injective
    (congrFun (congrArg Subtype.val e) ((F.stack G).toFoam.facet ⟨0, Nat.succ_pos _⟩))
  have hsurj : Function.Surjective col := by
    intro c
    obtain ⟨p, hp⟩ := cup_pigments (F.lowerColouring G c)
    obtain ⟨q, hq⟩ := cap_pigments (F.upperColouring G c)
    have hpq : p = q := by
      have e : ({p} : Finset (Fin N)) = {q} :=
        (hp _).symm.trans ((congrFun (F.topPigments_lowerColouring G c)
          (⟨0, by decide⟩ : Fin squareCircle.numEdges)).trans (hq _))
      exact Finset.singleton_injective e
    refine ⟨p, Subtype.ext (funext fun f => ?_)⟩
    induction f using Quot.ind with
    | _ t =>
      show ({p} : Finset (Fin N)) = c.pigments t
      induction t using Fin.addCases with
      | left a => exact (hp a).symm
      | right a => rw [hpq]; exact (hq a).symm
  refine evaluation_of_sphere _ N (Equiv.ofBijective col ⟨hinj, hsurj⟩) (fun _ _ => rfl)
    (fun c => by rw [FoamBetween.numerator_stack, numerator_eq_one, numerator_eq_one, mul_one]) ?_
  let c₁ : Colouring 1 (F.stack G).toFoam :=
    ⟨fun _ => {0}, fun f => by rw [hS f, Finset.card_singleton], fun _ _ => Finset.union_self _⟩
  have := F.eulerChar_stack G (fun _ => True) c₁
  simp only [Finset.filter_true] at this
  refine this.trans ?_
  show eulerChar (membraneVertex PlaneWeb.empty squareCircle Witness.squareCorner) Finset.univ +
      eulerChar (membraneVertex squareCircle PlaneWeb.empty (Witness.squareCorner ∘ Fin.rev))
        Finset.univ - squareCircle.eulerOf Finset.univ = 2
  rw [eulerChar_cup_cap.1, eulerChar_cup_cap.2.1, eulerChar_cup_cap.2.2]
  norm_num

/-- The cap on the cup has for `N + 1` pigments the degree `-2 N` of a sphere of thickness
one. -/
theorem cap_on_cup_degree (N : ℕ) :
    ((FoamBetween.membrane isSquareStep_squareCircle).stack
      (FoamBetween.membrane isSquareStep_squareCircle.symm)).toDecoratedFoam.degree (N + 1) =
        -2 * (N : ℤ) := by
  classical
  set F := FoamBetween.membrane isSquareStep_squareCircle
  set G := FoamBetween.membrane isSquareStep_squareCircle.symm
  have hF : F.toDecoratedFoam.degree (N + 1) = F.toFoam.degree (N + 1) := degree_membrane _ _
  have hG : G.toDecoratedFoam.degree (N + 1) = G.toFoam.degree (N + 1) := degree_membrane _ _
  rw [FoamBetween.stack_decoratedDegree F G _ (fun f => by rw [decoration_eq_one]; exact one_ne_zero)
    (fun f => by rw [decoration_eq_one]; exact one_ne_zero), hF, hG,
    ← FoamBetween.stack_degree F G]
  let c : Colouring (N + 1) (F.stack G).toFoam :=
    ⟨fun _ => {0}, fun f => by
      induction f using Quot.ind with
      | _ t => exact (Finset.card_singleton _).trans (cap_on_cup_thickness t).symm,
      fun _ _ => Finset.union_self _⟩
  have hχ : eulerChar (F.stack G).vertex Finset.univ = 2 := by
    have := F.eulerChar_stack G (fun _ => True) c
    simp only [Finset.filter_true] at this
    refine this.trans ?_
    show eulerChar (membraneVertex PlaneWeb.empty squareCircle Witness.squareCorner) Finset.univ +
        eulerChar (membraneVertex squareCircle PlaneWeb.empty (Witness.squareCorner ∘ Fin.rev))
          Finset.univ - squareCircle.eulerOf Finset.univ = 2
    rw [eulerChar_cup_cap.1, eulerChar_cup_cap.2.1, eulerChar_cup_cap.2.2]
    norm_num
  rw [← neg_eq_iff_eq_neg.2 (c.sum_eulerChar_bichrome (FoamBetween.isClosed_stack F G)),
    sum_pigmentPairs_eq_sum_erase 0
      (fun i j => eulerChar (F.stack G).vertex (c.bichrome i j))
      (fun i j => by
        rw [show c.bichrome i j = c.bichrome j i by ext t; simp [c.mem_bichrome, iff_comm]])
      (fun i j hij => by
        rw [Colouring.bichrome, Finset.filter_false_of_mem fun t _ => not_not.2 (by
          show i ∈ ({0} : Finset (Fin (N + 1))) ↔ j ∈ ({0} : Finset (Fin (N + 1)))
          simpa using hij)]
        simp [eulerChar]),
    Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) fun j hj => by
      rw [Colouring.bichrome, Finset.filter_true_of_mem fun t _ => ?_, hχ]
      show ¬(0 ∈ ({0} : Finset (Fin (N + 1))) ↔ j ∈ ({0} : Finset (Fin (N + 1))))
      simp [Finset.ne_of_mem_erase hj]]
  simp [mul_comm]

/-- The foam from the reduction by two circles to the web with the square face. -/
noncomputable def squareFaceIn : FoamBetween twoSquares squareFace :=
  FoamBetween.membrane isSquareStep_squareFace

/-- The foam from the web with the square face back to this reduction. -/
noncomputable def squareFaceOut : FoamBetween squareFace twoSquares :=
  FoamBetween.membrane isSquareStep_squareFace.symm

/-- The square face is not trivial: two of its sides have thickness two, the two others one, and
the reduction has neither of these last two. -/
theorem squareFace_sides :
    squareFace.thickness (1 : Fin 10) = 2 ∧ squareFace.thickness (7 : Fin 10) = 2 ∧
      squareFace.thickness (8 : Fin 10) = 1 ∧ squareFace.thickness (9 : Fin 10) = 1 ∧
      twoSquares.netFlow (facePoint 2) (facePoint 7) = 0 ∧
      twoSquares.netFlow (facePoint 4) (facePoint 1) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [PlaneWeb.netFlow, twoSquares, Function.comp_apply, facePoint_injective.eq_iff]
  decide

/-- For three pigments the reduction has a colouring for every pair of pigments. -/
theorem twoSquares_colouring (a b : Fin 3) :
    twoSquares.IsColouring (SquareFace.sideColour a b) :=
  SquareFace.isColouring_sideColour a b

/-- Relation (7) of Khovanov's Proposition 9 with its sign: for three pigments the foam from the
reduction to the square face followed by the one back is minus the identity on the colourings of
the reduction. -/
theorem squareFace_roundTrip :
    colourBlock (FoamBetween.colourMatrix 3 (squareFaceIn.stack squareFaceOut)) = -1 :=
  SquareFace.roundTrip_eq_neg_one

/-- In the other reduction the sides that had thickness two have thickness three, all three
pigments, and the two that had one have two. -/
theorem secondReduction_sides :
    outerCircle.thickness (1 : Fin 10) = 3 ∧ outerCircle.thickness (7 : Fin 10) = 3 ∧
      outerCircle.thickness (8 : Fin 10) = 2 ∧ outerCircle.thickness (9 : Fin 10) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The foam from the second reduction to the web with the square face. -/
noncomputable def squareFaceInSecond : FoamBetween outerCircle squareFace :=
  FoamBetween.membrane isSquareStep_outerCircle.symm

/-- The foam from the web with the square face to the second reduction. -/
noncomputable def squareFaceOutSecond : FoamBetween squareFace outerCircle :=
  FoamBetween.membrane isSquareStep_outerCircle

/-- Relation (9): from the first reduction through the square face to the second is zero. -/
theorem squareFace_first_to_second :
    colourBlock (FoamBetween.colourMatrix 3 (squareFaceIn.stack squareFaceOutSecond)) = 0 :=
  SquareFace.firstToSecond_eq_zero

/-- Relation (10): from the second reduction through the square face to the first is zero. -/
theorem squareFace_second_to_first :
    colourBlock (FoamBetween.colourMatrix 3 (squareFaceInSecond.stack squareFaceOut)) = 0 :=
  SquareFace.secondToFirst_eq_zero

end MembraneTest

end GlFoam
