/-
Tests for the data of membrane foams.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData
import Canon.Lemmas.ComplementaryLemmas.MembraneData.NestedCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCircleStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.DartCircle
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareStepLaws
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThetaAroundSquare

/-!
# Tests for the data of membrane foams

* A square circle has one more unit of flow around its square than the empty web.
* Not so for a square taken against the circle, nor between a circle and itself.
* Read backwards the step is one round the square taken clockwise, a cap.
* A circle along a quadrilateral that is not convex is not one step after the empty web.
* Nor are two theta webs that differ by a flow around a square, one after the other, when four
  segments of the two meet at a corner of the square.
* The two flattenings at a crossing differ by a step around the inner square of the crossing, and
  between resolutions of a diagram there is no other step around that square.
* Every side of the quadrilateral is a segment of one of the webs, and no segment of either web
  passes through its centre: the quadrilateral is a face of the two webs laid on each other.  So a
  circle round a square is no step when another circle lies inside the square.
* That segments of the two webs coincide or meet at most in common ends, and that none runs against
  another, follows from the other laws of a step.
* The membrane foam of this step, a cup, has twenty triangles of thickness one, four in the middle
  plane.
-/

namespace GlFoam.MembraneDataTest

open Witness

/-- The square circle is one step after the empty web. -/
theorem isSquareStep_cup : IsSquareStep PlaneWeb.empty squareCircle squareCorner :=
  isSquareStep_squareCircle

/-- A circle is no step after itself. -/
theorem not_isSquareStep_refl : ¬ IsSquareStep squareCircle squareCircle squareCorner := by
  intro h
  have h' := h.step (squareCorner 0) (squareCorner 1)
  have e : ∀ a b : Fin 4, (Finset.univ.filter fun j : Fin 4 =>
      squareCorner j = squareCorner a ∧ squareCorner (j + 1) = squareCorner b).card =
        (Finset.univ.filter fun j : Fin 4 => j = a ∧ j + 1 = b).card := by
    intro a b
    simp only [squareCorner_injective.eq_iff]
  rw [e, e] at h'
  have e1 : (Finset.univ.filter fun j : Fin 4 => j = 0 ∧ j + 1 = 1).card = 1 := by decide
  have e2 : (Finset.univ.filter fun j : Fin 4 => j = 1 ∧ j + 1 = 0).card = 0 := by decide
  rw [e1, e2] at h'
  omega

/-- The circle is not one step after the empty web round the square taken the other way. -/
theorem not_isSquareStep_reversed :
    ¬ IsSquareStep PlaneWeb.empty squareCircle (squareCorner ∘ Fin.rev) := by
  intro h
  have h' := h.step (squareCorner 0) (squareCorner 1)
  rw [squareCircle_netFlow, empty_netFlow] at h'
  simp only [Function.comp_apply, squareCorner_injective.eq_iff] at h'
  revert h'
  decide

/-- The empty web is one step after the square circle, round the square taken clockwise. -/
theorem isSquareStep_cap :
    IsSquareStep squareCircle PlaneWeb.empty (squareCorner ∘ Fin.rev) :=
  isSquareStep_cup.symm

/-- The circle along a quadrilateral that is not convex is not one step after the empty web. -/
theorem not_isSquareStep_dart : ¬ IsSquareStep PlaneWeb.empty dartCircle dartCorner := by
  intro h
  rcases h.convex with h | h
  · have := h 1
    simp [det2, dartCorner, Fin.reduceAdd] at this; norm_num at this
  · have := h 0
    simp [det2, dartCorner] at this; norm_num at this

/-- Two theta webs that differ by a unit of flow around the square: a thin edge of the first runs
along its lower side, and in the second it runs round the three other sides.  Each web has three
segments at the corner `(0, 0)`, but together they have four, so this is no step. -/
theorem not_isSquareStep_theta : ¬ IsSquareStep thetaBelow thetaAround squareCorner := by
  intro h
  refine absurd ((Set.ncard_le_ncard (s := thetaPoint '' ({1, 3, 4, 5} : Finset (Fin 6)))
    ?_ ?_).trans (h.valence (thetaPoint 0))) ?_
  · rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨.inl (4 : Fin 5), .inr ⟨rfl, rfl⟩⟩
    · exact ⟨.inr (6 : Fin 7), .inr ⟨rfl, rfl⟩⟩
    · exact ⟨.inl (0 : Fin 5), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inl (2 : Fin 5), .inr ⟨rfl, rfl⟩⟩
  · refine ((Set.finite_range (unionTail thetaBelow thetaAround)).union
      (Set.finite_range (unionHead thetaBelow thetaAround))).subset ?_
    rintro q ⟨x, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [.inr ⟨x, h⟩, .inl ⟨x, h⟩]
  · rw [Set.ncard_image_of_injective _ thetaPoint_injective, Set.ncard_coe_finset]
    decide

/-- The case of the source: two choices of flattenings that differ at one crossing, the second one
step higher there, give webs one step apart around the inner square of that crossing. -/
theorem isSquareStep_crossing (D : DrawnDiagram) {r r' : D.State} {c : Fin D.numCrossings}
    (hne : ∀ c', c' ≠ c → r' c' = r c') (hc : (r' c : ℕ) = r c + 1) :
    IsSquareStep (D.resolution r) (D.resolution r')
      ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] :=
  D.isSquareStep_resolution hne hc

/-- In a resolution the lower rung of a ladder carries its thickness in its direction. -/
theorem netFlow_rung (D : DrawnDiagram) (r : D.State) (c : Fin D.numCrossings) :
    (D.resolution r).netFlow (D.node c 5) (D.node c 4) = D.rung r c := by
  classical
  have key : ∀ i : Fin 8, (ladderSource i = 5 → ladderTarget i = 4 → i = 4) ∧
      ¬ (ladderSource i = 4 ∧ ladderTarget i = 5) := by decide
  rw [D.netFlow_resolution, Finset.sum_eq_single (Sum.inr (c, 4))]
  · have h1 : D.pieceTail (.inr (c, 4)) = D.node c 5 := rfl
    have h2 : D.pieceHead (.inr (c, 4)) = D.node c 4 := rfl
    have h3 : D.pieceThickness r (.inr (c, 4)) = D.rung r c := rfl
    have h4 : D.node c 5 ≠ D.node c 4 := fun h => by simpa using D.node_injective c h
    simp [h1, h2, h3, h4]
  · intro x _ hx
    rw [if_neg, if_neg, sub_zero, mul_zero]
    all_goals
      rintro ⟨h1, h2⟩
      rcases x with e | ⟨c', i⟩
      · first
          | exact (D.inner_ne_end c (k := 5) (by decide) e).1 h1.symm
          | exact (D.inner_ne_end c (k := 4) (by decide) e).1 h1.symm
      · obtain ⟨rfl, hs⟩ := D.inner_inj (by decide) h1.symm
        have ht := D.node_injective _ h2
        first
          | exact hx (by rw [(key i).1 hs.symm ht])
          | exact (key i).2 ⟨hs.symm, ht⟩
  · simp

/-- For the resolutions of a diagram, a step round the inner square of a crossing is exactly one
step of the choices at that crossing, with every other choice kept: the source's pairs of webs. -/
theorem isSquareStep_crossing_iff (D : DrawnDiagram) {r r' : D.State} {c : Fin D.numCrossings} :
    IsSquareStep (D.resolution r) (D.resolution r')
        ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ↔
      (∀ c', c' ≠ c → r' c' = r c') ∧ (r' c : ℕ) = r c + 1 := by
  classical
  refine ⟨fun h => ?_, fun h => D.isSquareStep_resolution h.1 h.2⟩
  have key : ∀ c', (r' c' : ℤ) = (r c' : ℤ) + if c' = c then 1 else 0 := by
    intro c'
    have hs := h.step (D.node c' 5) (D.node c' 4)
    rw [netFlow_rung, netFlow_rung, Finset.card_filter, Finset.card_filter] at hs
    push_cast at hs
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hs
    by_cases hc : c' = c
    · subst hc
      simp [(D.node_injective c').eq_iff, DrawnDiagram.rung] at hs ⊢
      omega
    · have ne : ∀ k, D.node c' 5 ≠ D.node c k :=
        fun k e => hc (D.inner_inj (by decide) e).1
      have ne' : ∀ k, D.node c' 4 ≠ D.node c k :=
        fun k e => hc (D.inner_inj (by decide) e).1
      simp [fun k => (ne k).symm, fun k => (ne' k).symm, DrawnDiagram.rung, hc] at hs ⊢
      omega
  refine ⟨fun c' hc => Fin.ext ?_, ?_⟩
  · have := key c'
    simp [hc] at this
    omega
  · have := key c
    simp at this
    omega

/-- Every side of the quadrilateral of a step is a segment of one of the two webs. -/
theorem exists_side_segment {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P)
    (j : Fin 4) :
    ∃ x, s(unionTail Γ Γ' x, unionHead Γ Γ' x) = s(P j, P (j + 1)) :=
  h.exists_segment j

/-- The centre of the quadrilateral of a step lies on no segment of either web. -/
theorem centre_not_mem_segment {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h : IsSquareStep Γ Γ' P)
    (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) :
    quadCentre P ∉ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) := by
  intro hx
  rcases h.quad x with ⟨j, hj⟩ | hsub
  · have hx' : quadCentre P ∈ segment ℝ (P j) (P (j + 1)) := by
      rcases Set.pair_eq_pair_iff.1 hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hx
      · rwa [h1, h2, segment_symm] at hx
    obtain ⟨a, b, -, -, hab, he⟩ := hx'
    refine h.turn_ne_zero j ?_
    rw [← he, show a = 1 - b by linarith]
    simp [det2]
    ring
  · obtain ⟨j, hj⟩ := (hsub ⟨IsSquareStep.centre_mem_convexHull, hx⟩).1
    exact h.centre_ne_corner j hj.symm

/-- Two webs that differ by a circle round a square are not one step apart when both contain a
circle inside the square. -/
theorem not_isSquareStep_nested : ¬ IsSquareStep ComplementaryLemmas.NestedCircles.inner
    ComplementaryLemmas.NestedCircles.nested ComplementaryLemmas.NestedCircles.corner := by
  intro h
  refine centre_not_mem_segment h (.inl (0 : Fin 3)) ?_
  have e : quadCentre ComplementaryLemmas.NestedCircles.corner = ComplementaryLemmas.NestedCircles.point 0 := by
    simp [quadCentre, ComplementaryLemmas.NestedCircles.corner, ComplementaryLemmas.NestedCircles.point]
    norm_num
  rw [e]
  exact left_mem_segment ℝ _ _

/-- That segments of the two webs coincide or meet at most in common ends, and that none runs
against another, follows from the other laws: outside the quadrilateral the webs are the same. -/
theorem isSquareStep_iff {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} : IsSquareStep Γ Γ' P ↔
    ((∀ j, 0 < det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1))) ∨
      ∀ j, det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) < 0) ∧
    (∀ p q, Γ'.netFlow p q = Γ.netFlow p q +
      ((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card) ∧
    (∀ x, (∃ j, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) = {P j, P (j + 1)}) ∨
      convexHull ℝ (Set.range P) ∩ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
        Set.range P ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}) ∧
    ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
      (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3 :=
  ⟨fun h => ⟨h.convex, h.step, h.quad, h.valence⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => .of_step h₁ h₂ h₃ h₄⟩

/-- The membrane of the cup lies in the middle plane. -/
theorem cup_middle (j : Fin 4) :
    membraneVertex PlaneWeb.empty squareCircle squareCorner (Fin.natAdd _ (Fin.natAdd _ j)) 0 =
        (squareCorner j, 1 / 2) ∧
      membraneVertex PlaneWeb.empty squareCircle squareCorner (Fin.natAdd _ (Fin.natAdd _ j)) 1 =
        (squareCorner (j + 1), 1 / 2) := by
  simp [membraneVertex]

/-- All twenty triangles of the cup have thickness one. -/
theorem cup_label : membraneSize PlaneWeb.empty squareCircle = 20 ∧
    ∀ t, membraneLabel PlaneWeb.empty squareCircle t = 1 := by
  refine ⟨rfl, fun t => ?_⟩
  induction t using Fin.addCases with
  | left u => exact ((finProdFinEquiv.symm u).1 : Fin 0).elim0
  | right u =>
    induction u using Fin.addCases with
    | left v =>
      show Fin.append _ (Fin.append _ _) (Fin.natAdd _ (Fin.castAdd 4 v)) = 1
      rw [Fin.append_right, Fin.append_left]
      rfl
    | right v => simp [membraneLabel]

end GlFoam.MembraneDataTest
