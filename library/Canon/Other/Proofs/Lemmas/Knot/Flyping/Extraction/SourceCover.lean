import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LayoutFaces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourcePush
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cut

/-!
# The pushed surfaces near the drawing

After the creases next to the crossings are turned, the surface over a region of a layout holds
the slanted strips along the first steps on its side, the triangles between their ends and the
vertical and level spokes there, and level corners at the lattice points away from the crossings.

## Main definitions

* `Canon.UnorientedDiagram.Layout.regionSpace`: the surface over the region of a square.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.slanted_mem_pushed`,
  `Canon.UnorientedDiagram.Layout.IsValid.visit_mem_pushed`,
  `Canon.UnorientedDiagram.Layout.IsValid.foot_mem_pushed`,
  `Canon.UnorientedDiagram.Layout.IsValid.level_mem_pushed`.
-/

noncomputable section

open Set

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The surface over the region of a square. -/
def regionSpace (s : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ t ∈ P.regionTriangles s, convexHull ℝ (P.spotPoint '' (t : Set (Spot D)))

variable {P}

/-- Squares of one region have one surface. -/
theorem regionSpace_congr {s t : ℤ × ℤ} (h : P.SameRegion s t) :
    P.regionSpace s = P.regionSpace t := by
  classical
  have e : ∀ a, P.SameRegion a s ↔ P.SameRegion a t :=
    fun a => ⟨fun g => g.trans h, fun g => g.trans h.symm⟩
  simp only [regionSpace, regionTriangles, e]

/-- A combination of the corners of a triangle of a region lies on its surface. -/
theorem combo_mem_regionSpace {s : ℤ × ℤ} {a b c : Spot D}
    (ht : ({a, b, c} : Finset (Spot D)) ∈ P.regionTriangles s) {u v w : ℝ} (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (h1 : u + v + w = 1) :
    u • P.spotPoint a + v • P.spotPoint b + w • P.spotPoint c ∈ P.regionSpace s := by
  refine mem_biUnion ht ?_
  have := (convex_convexHull ℝ (P.spotPoint '' (({a, b, c} : Finset (Spot D)) : Set (Spot D))))
    |>.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![u, v, w])
    (z := fun i => P.spotPoint (![a, b, c] i)) (fun i _ => by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, h1])
    fun i _ => subset_convexHull ℝ _ ⟨_, by fin_cases i <;> simp, rfl⟩
  simpa [Fin.sum_univ_three] using this

/-- The triangle on a side of a square of the box is over its region. -/
private theorem sideTriangle_mem_box {s : ℤ × ℤ} (hs : s ∈ box D) (j : Fin 4) :
    P.sideTriangle (s, j) ∈ P.regionTriangles s :=
  sideTriangle_mem (a := (s, j)) (mem_cells.2 (.inl hs))

/-- The centre of the square in a quadrant is half a step along both of its directions. -/
theorem spotPoint_centre_squareAt (v : ℤ × ℤ) (q : Fin 4) :
    P.spotPoint (.centre (squareAt v q)) =
      spacePoint ((v.1 : ℝ) + ((axisVector q).1 + (axisVector (q + 1)).1 : ℤ) / 2,
        (v.2 : ℝ) + ((axisVector q).2 + (axisVector (q + 1)).2 : ℤ) / 2) 0 := by
  ext i
  fin_cases q <;> fin_cases i <;>
    simp [spotPoint, squareAt, axisVector, spacePoint] <;> ring

/-- The corner of the square in a quadrant before the point of the quadrant. -/
theorem cornerPoint_sub_one (v : ℤ × ℤ) (q : Fin 4) :
    cornerPoint (squareAt v q) (q - 1) = v + axisVector (q + 1) := by
  have := cornerPoint_add_one (squareAt v q) (q - 1)
  rw [sub_add_cancel, cornerPoint_squareAt] at this
  exact (eq_sub_of_add_eq this.symm).trans (by
    rw [show q + 1 = q - 1 + 2 by omega, axisVector_add_two, sub_eq_add_neg])

/-- The level point at given steps from a lattice point along the directions of a quadrant. -/
def levelPoint (v : ℤ × ℤ) (q : Fin 4) (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint ((v.1 : ℝ) + α * (axisVector q).1 + β * (axisVector (q + 1)).1,
    (v.2 : ℝ) + α * (axisVector q).2 + β * (axisVector (q + 1)).2) 0

/-- Level corners off the crossings lie on the surface: those nearer the first side. -/
theorem levelPoint_mem_first {v : ℤ × ℤ} {q : Fin 4} (hs : squareAt v q ∈ box D)
    (hv : ∀ c, v ≠ P.crossingPoint c) (hw : ∀ c, v + axisVector q ≠ P.crossingPoint c) {α β : ℝ}
    (hβ : 0 ≤ β) (hαβ : β ≤ α) (h1 : α + β ≤ 1) :
    levelPoint v q α β ∈ P.regionSpace (squareAt v q) := by
  have ht := sideTriangle_mem_box (P := P) hs q
  rw [sideTriangle, hub, if_pos hs, cornerPoint_add_one, cornerPoint_squareAt,
    spotAt_of_forall_ne hv, spotAt_of_forall_ne hw] at ht
  convert combo_mem_regionSpace ht (u := 2 * β) (v := 1 - α - β) (w := α - β) (by linarith)
    (by linarith) (by linarith) (by ring) using 1
  rw [spotPoint_centre_squareAt]
  ext i
  fin_cases i <;> simp [levelPoint, spotPoint, spacePoint, toPlane] <;> ring

/-- Level corners off the crossings lie on the surface: those nearer the second side. -/
theorem levelPoint_mem_second {v : ℤ × ℤ} {q : Fin 4} (hs : squareAt v q ∈ box D)
    (hv : ∀ c, v ≠ P.crossingPoint c) (hw : ∀ c, v + axisVector (q + 1) ≠ P.crossingPoint c)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (h1 : α + β ≤ 1) :
    levelPoint v q α β ∈ P.regionSpace (squareAt v q) := by
  have ht := sideTriangle_mem_box (P := P) hs (q - 1)
  rw [sideTriangle, hub, if_pos hs] at ht
  simp only [sub_add_cancel, cornerPoint_squareAt, cornerPoint_sub_one,
    spotAt_of_forall_ne hv, spotAt_of_forall_ne hw] at ht
  convert combo_mem_regionSpace ht (u := 2 * α) (v := β - α) (w := 1 - α - β) (by linarith)
    (by linarith) (by linarith) (by ring) using 1
  rw [spotPoint_centre_squareAt]
  ext i
  fin_cases i <;> simp [levelPoint, spotPoint, spacePoint, toPlane] <;> ring

/-- The point over or under a crossing at which a flank starts. -/
theorem spotPoint_endSpot (y : Flank D) :
    P.spotPoint (endSpot y.1) = P.flankPoint y 0 0 1 ∧
      (({P.spotPoint (.over y.1.1), P.spotPoint (.under y.1.1)} : Set _) =
        {P.flankPoint y 0 0 1, P.flankPoint y 0 0 (-1)}) := by
  unfold endSpot flankPoint upperSign
  split_ifs <;> simp [spotPoint, toPlane, pair_comm]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The foot of a first step is no crossing. -/
theorem foot_ne_crossingPoint (x : Fin D.numCrossings × Fin 4) (c : Fin D.numCrossings) :
    P.crossingPoint x.1 + axisVector (P.armDirection x) ≠ P.crossingPoint c := by
  have h2 := hP.two_lt_routeLength x
  have := (hP.routePoint_ne one_pos (show 1 < P.routeLength x by omega)).1 c
  have e := IsValid.routePoint_succ (show 0 < P.routeLength x by omega)
  rw [IsValid.routePoint_zero, hP.routeStep_zero, zero_add] at e
  rwa [e] at this

/-- The centre of the square of a flank is half a step along both of its directions. -/
theorem spotPoint_hub_flank (y : Flank D) :
    P.spotPoint (hub D (P.flankSquare y)) = P.flankPoint y (1 / 2) (1 / 2) 0 := by
  rw [hub, flankSquare, if_pos (hP.squareAt_crossingPoint_mem _ _), spotPoint_centre_squareAt]
  obtain ⟨x, σ⟩ := y
  simp only [flankPoint, flankQuadrant, flankAxis]
  generalize P.armDirection x = d
  ext i
  cases σ <;> fin_cases d <;> fin_cases i <;> simp [axisVector, spacePoint] <;> ring

/-- The slanted face on a flank. -/
theorem slanted_mem_regionSpace (y : Flank D) {A B Z : ℝ} (hsum : A + B + Z = 1) (hB : 0 ≤ B)
    (hBA : B ≤ A) (hBA' : B ≤ 1 - A) :
    P.flankPoint y A B Z ∈ P.regionSpace (P.flankSquare y) := by
  obtain ⟨x, σ⟩ := y
  have hfoot : P.spotPoint (.point (P.crossingPoint x.1 + axisVector (P.armDirection x))) =
      P.flankPoint (x, σ) 1 0 0 := by
    ext i
    fin_cases i <;> simp [spotPoint, flankPoint, spacePoint, toPlane]
  have hspot := hP.spotAt_armDirection x
  have hne := hP.foot_ne_crossingPoint x
  have hbox := hP.squareAt_crossingPoint_mem x.1 (P.flankQuadrant (x, σ))
  have ht : ({hub D (P.flankSquare (x, σ)), endSpot x,
      .point (P.crossingPoint x.1 + axisVector (P.armDirection x))} : Finset (Spot D)) ∈
      P.regionTriangles (P.flankSquare (x, σ)) := by
    cases σ
    · have := sideTriangle_mem_box (P := P) hbox (P.flankQuadrant (x, false) - 1)
      rw [sideTriangle] at this
      simp only [sub_add_cancel, cornerPoint_squareAt, cornerPoint_sub_one] at this
      simp only [flankQuadrant, Bool.false_eq_true, if_false, sub_add_cancel,
        show P.armDirection x - 1 - 1 + 2 = P.armDirection x by omega] at this
      rw [spotAt_of_forall_ne hne, hspot, Finset.pair_comm] at this
      simpa [flankSquare, flankQuadrant] using this
    · have := sideTriangle_mem_box (P := P) hbox (P.flankQuadrant (x, true))
      rw [sideTriangle, cornerPoint_add_one, cornerPoint_squareAt] at this
      simp only [flankQuadrant, if_true] at this
      rw [hspot, spotAt_of_forall_ne hne] at this
      simpa [flankSquare, flankQuadrant] using this
  have := combo_mem_regionSpace ht (u := 2 * B) (v := Z) (w := A - B) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [hP.spotPoint_hub_flank, (spotPoint_endSpot (x, σ)).1, hfoot] at this
  convert this using 1
  obtain rfl : Z = 1 - A - B := by linarith
  ext i
  fin_cases i <;> simp [flankPoint, spacePoint] <;> ring

/-- The vertical face in the quadrant of a flank. -/
theorem vertical_mem_regionSpace (y : Flank D) {A Z : ℝ} (hA : 0 ≤ A) (hZ : |Z| ≤ 1 - 2 * A) :
    P.flankPoint y A A Z ∈ P.regionSpace (P.flankSquare y) := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hZ
  have ht : ({hub D (P.flankSquare y), .over y.1.1, .under y.1.1} : Finset (Spot D)) ∈
      P.regionTriangles (P.flankSquare y) := wallTriangle_mem (y.1.1, P.flankQuadrant y)
  obtain ⟨x, σ⟩ := y
  have key : ∀ a b, P.spotPoint a = P.flankPoint (x, σ) 0 0 1 →
      P.spotPoint b = P.flankPoint (x, σ) 0 0 (-1) →
      ({hub D (P.flankSquare (x, σ)), a, b} : Finset (Spot D)) ∈
        P.regionTriangles (P.flankSquare (x, σ)) →
      P.flankPoint (x, σ) A A Z ∈ P.regionSpace (P.flankSquare (x, σ)) := fun a b ha hb hab => by
    convert combo_mem_regionSpace hab (u := 2 * A) (v := (1 - 2 * A + Z) / 2)
      (w := (1 - 2 * A - Z) / 2) (by linarith) (by linarith) (by linarith) (by ring) using 1
    rw [hP.spotPoint_hub_flank, ha, hb]
    ext i
    fin_cases i <;> simp [flankPoint, spacePoint] <;> ring
  by_cases hx : (x.2 : ℕ) % 2 = 1
  · exact key (.over x.1) (.under x.1) (by simp [spotPoint, flankPoint, upperSign, hx, toPlane])
      (by simp [spotPoint, flankPoint, upperSign, hx, toPlane]) ht
  · exact key (.under x.1) (.over x.1) (by simp [spotPoint, flankPoint, upperSign, hx, toPlane])
      (by simp [spotPoint, flankPoint, upperSign, hx, toPlane]) (by rwa [Finset.pair_comm])

section Pushed

variable {l : ℝ} {h : Fin D.numCrossings × Fin 4 → ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2)
  (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1 / 8)
  {G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
  (hG : ⇑G.symm = pushes (P.cellFun h) (P.creaseTarget l h) (P.creasePoint h))

omit hP in
/-- Membership in a pushed set. -/
theorem mem_pushed {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    (h : G.symm p ∈ S) : p ∈ G '' S :=
  ⟨G.symm p, h, G.apply_symm_apply p⟩

include hl hl' hh hh' hG

/-- **Slanted strips lie in the pushed surfaces.** -/
theorem slanted_mem_pushed (y : Flank D) {A B Z : ℝ} (hsum : A + B + Z = 1) (hB : 0 ≤ B)
    (hBA : B ≤ l * A) (hBA' : B ≤ l * (1 - A)) :
    P.flankPoint y A B Z ∈ G '' P.regionSpace (P.flankSquare y) := by
  obtain ⟨δ, hδ, h1, h2, e⟩ := hP.pushes_slanted hl hl' hh hh' y hsum hB hBA hBA'
  refine mem_pushed ?_
  rw [hG, e]
  exact hP.slanted_mem_regionSpace y (by linarith) (by linarith) h1 h2

/-- **The triangles at the visits lie in the pushed surfaces.** -/
theorem visit_mem_pushed (y : Flank D) {t u κ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ 1)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    P.flankPoint y (t * h y.1) (t * l * h y.1) (1 - (t * (1 + l) + u * κ) * h y.1) ∈
      G '' P.regionSpace (P.flankSquare y) := by
  refine mem_pushed ?_
  rw [hG, hP.pushes_visit hl hl' hh hh' y ht hu htu hκ hκ']
  refine hP.vertical_mem_regionSpace y (mul_nonneg ht (hh y.1).le) (abs_le.2 ⟨?_, ?_⟩) <;>
    nlinarith [mul_nonneg hu hκ, mul_le_mul_of_nonneg_left hκ' hu,
      mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) (hh y.1).le,
      mul_nonneg (mul_nonneg hu hκ) (hh y.1).le, mul_le_mul_of_nonneg_right (hh' y.1) ht,
      mul_le_mul_of_nonneg_right (hh' y.1) (mul_nonneg hu hκ)]

/-- **The triangles at the feet lie in the pushed surfaces.** -/
theorem foot_mem_pushed (y : Flank D) {t u κ : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ 1)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 2)
    (hne : ∀ c, P.crossingPoint y.1.1 + axisVector (P.armDirection y.1) + axisVector (P.flankAxis y)
      ≠ P.crossingPoint c) :
    P.flankPoint y (1 - t * h y.1) ((t * l + u * κ) * h y.1) (t * (1 - l) * h y.1) ∈
      G '' P.regionSpace (P.flankSquare y) := by
  have h0 : 0 ≤ t * h y.1 := mul_nonneg ht (hh y.1).le
  have h1 : t * h y.1 ≤ (t + u * κ) * h y.1 := by
    nlinarith [mul_nonneg hu hκ, mul_nonneg (mul_nonneg hu hκ) (hh y.1).le]
  have h2 : t * h y.1 + (t + u * κ) * h y.1 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hκ' hu, mul_le_mul_of_nonneg_right (hh' y.1) ht,
      mul_le_mul_of_nonneg_right (hh' y.1) hu]
  refine mem_pushed ?_
  rw [hG, hP.pushes_foot hl hl' hh hh' y ht hu htu hκ hκ']
  obtain ⟨⟨c, s⟩, σ⟩ := y
  have hbox := hP.squareAt_crossingPoint_mem c (P.flankQuadrant ((c, s), σ))
  have hv := hP.foot_ne_crossingPoint (c, s)
  simp only [flankAxis] at hne
  cases σ
  · have e : squareAt (P.crossingPoint c + axisVector (P.armDirection (c, s)))
        (P.armDirection (c, s) + 2) = P.flankSquare ((c, s), false) := by
      rw [(squareAt_add _ _).2, flankSquare, flankQuadrant]; simp
    have := levelPoint_mem_second (P := P) (by rw [e]; exact hbox) hv
      (by simpa [show P.armDirection (c, s) + 2 + 1 = P.armDirection (c, s) - 1 by omega] using hne)
      h0 h1 h2
    rw [e] at this
    convert this using 1
    simp only [flankPoint, levelPoint, flankAxis]
    generalize P.armDirection (c, s) = d
    ext i
    fin_cases d <;> fin_cases i <;> simp [axisVector, spacePoint] <;> ring
  · have e : squareAt (P.crossingPoint c + axisVector (P.armDirection (c, s)))
        (P.armDirection (c, s) + 1) = P.flankSquare ((c, s), true) := by
      rw [(squareAt_add _ _).1, flankSquare, flankQuadrant]; simp
    have := levelPoint_mem_first (P := P) (by rw [e]; exact hbox) hv (by simpa using hne)
      h0 h1 (by linarith)
    rw [e] at this
    convert this using 1
    simp only [flankPoint, levelPoint, flankAxis]
    generalize P.armDirection (c, s) = d
    ext i
    fin_cases d <;> fin_cases i <;> simp [axisVector, spacePoint] <;> ring

omit hP hl hl' hh hh' hG in
/-- A level point near a lattice point. -/
theorem levelPoint_near (v : ℤ × ℤ) {q : Fin 4} {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 2))
    (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) :
    |levelPoint v q α β 0 - v.1| ≤ 1 / 2 ∧ |levelPoint v q α β 1 - v.2| ≤ 1 / 2 := by
  obtain ⟨a1, a2⟩ := hα
  obtain ⟨b1, b2⟩ := hβ
  simp only [levelPoint, spacePoint, abs_le]
  fin_cases q <;> simp [axisVector] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

omit hP hl hl' hh hh' hG in
/-- A point of a cell at a foot is near the foot. -/
theorem flankPoint_near (y : Flank D) {A B Z : ℝ} (a2 : A < 1) (b1 : 0 < B)
    (b2 : B < 1 / 2) (a0 : 1 / 2 < A) :
    |P.flankPoint y A B Z 0 - (P.crossingPoint y.1.1 + axisVector (P.armDirection y.1)).1| <
        1 - 1 / 2 ∧
      |P.flankPoint y A B Z 1 - (P.crossingPoint y.1.1 + axisVector (P.armDirection y.1)).2| <
        1 - 1 / 2 := by
  obtain ⟨x, σ⟩ := y
  simp only [flankPoint, flankAxis, spacePoint, abs_lt]
  generalize P.armDirection x = d
  cases σ <;> fin_cases d <;> simp [axisVector] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

omit hP hl hl' hh hh' hG in
/-- A level corner away from the crossings lies off the cells. -/
theorem levelPoint_notMem_cell {h : Fin D.numCrossings × Fin 4 → ℝ} (hh : ∀ x, h x ≤ 1 / 8)
    {v : ℤ × ℤ} {q : Fin 4}
    (hq : ∀ c, v + axisVector q ≠ P.crossingPoint c)
    (hq' : ∀ c, v + axisVector (q + 1) ≠ P.crossingPoint c) {α β : ℝ}
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) (k : Flank D × Bool) :
    ∃ i, P.cellFun h k i (levelPoint v q α β) ≤ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨y, e⟩ := k
  have hp := eq_flankPoint (P := P) y (levelPoint v q α β)
  rw [hp] at hne
  obtain ⟨a1, a2, b1, b2, hz⟩ := bounds_of_mem_cell hh hne
  have hz0 : heightCoord y.1 (levelPoint v q α β) = 0 := by
    simp [heightCoord, levelPoint, spacePoint]
  rw [hz0] at hz
  cases e <;> simp only [if_true, Bool.false_eq_true, if_false] at hz
  · linarith [hz.2.1]
  set w := P.crossingPoint y.1.1 + axisVector (P.armDirection y.1) with hw
  set A := P.axisCoord y.1.1 (P.armDirection y.1) (levelPoint v q α β) with hA
  have key : v = w := by
    have near : ∀ {z : EuclideanSpace ℝ (Fin 3)} (r : ℝ) {u u' : ℤ × ℤ},
        |z 0 - u.1| ≤ r ∧ |z 1 - u.2| ≤ r → |z 0 - u'.1| < 1 - r ∧ |z 1 - u'.2| < 1 - r →
        u = u' := fun {z} r {u u'} g g' => by
      have fit : ∀ (x : ℝ) (n m : ℤ), |x - n| ≤ r → |x - m| < 1 - r → n = m := fun x n m e e' => by
        obtain ⟨e1, e2⟩ := abs_le.1 e
        obtain ⟨f1, f2⟩ := abs_lt.1 e'
        have g1 : ((m - 1 : ℤ) : ℝ) < n := by push_cast; linarith
        have g2 : (n : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
        have g3 : m - 1 < n := by exact_mod_cast g1
        have g4 : n < m + 1 := by exact_mod_cast g2
        omega
      exact Prod.ext (fit _ _ _ g.1 g'.1) (fit _ _ _ g.2 g'.2)
    refine near (z := levelPoint v q α β) (1 / 2) (levelPoint_near v hα hβ) ?_
    rw [hp, hw]
    exact flankPoint_near y a2 b1 b2 hz.1
  have hd : ∀ k, (∀ c, v + axisVector k ≠ P.crossingPoint c) →
      k ≠ P.armDirection y.1 + 2 := fun k hk g => hk y.1.1 (by
    rw [key, hw, g, axisVector_add_two, add_neg_cancel_right])
  have e : A - 1 = α * ((axisVector (P.armDirection y.1)).1 * (axisVector q).1 +
      (axisVector (P.armDirection y.1)).2 * (axisVector q).2 : ℤ) +
      β * ((axisVector (P.armDirection y.1)).1 * (axisVector (q + 1)).1 +
        (axisVector (P.armDirection y.1)).2 * (axisVector (q + 1)).2 : ℤ) := by
    rw [hA, key, hw]
    simp only [axisCoord, levelPoint, spacePoint]
    generalize P.armDirection y.1 = d
    fin_cases d <;> simp [axisVector] <;> ring
  have pos : ∀ d k : Fin 4, k ≠ d + 2 → (0 : ℤ) ≤
      (axisVector d).1 * (axisVector k).1 + (axisVector d).2 * (axisVector k).2 := by decide
  have n1 := mul_nonneg hα.1 (Int.cast_nonneg (R := ℝ) (pos _ _ (hd q hq)))
  have n2 := mul_nonneg hβ.1 (Int.cast_nonneg (R := ℝ) (pos _ _ (hd _ hq')))
  linarith

omit hP in
/-- **Level corners away from the crossings lie in the pushed surfaces.** -/
theorem level_mem_pushed {v : ℤ × ℤ} {q : Fin 4} (hs : squareAt v q ∈ box D)
    (hv : ∀ c, v ≠ P.crossingPoint c) (hq : ∀ c, v + axisVector q ≠ P.crossingPoint c)
    (hq' : ∀ c, v + axisVector (q + 1) ≠ P.crossingPoint c) {α β : ℝ}
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hβ : β ∈ Icc (0 : ℝ) (1 / 2)) :
    levelPoint v q α β ∈ G '' P.regionSpace (squareAt v q) := by
  refine mem_pushed ?_
  rw [hG, pushes_eq_self (creaseTarget_pos hl hl' hh)
    (levelPoint_notMem_cell hh' hq hq' hα hβ)]
  rcases le_total β α with h' | h'
  · exact levelPoint_mem_first hs hv hq hβ.1 h' (by linarith [hα.2, hβ.2])
  · exact levelPoint_mem_second hs hv hq' hα.1 h' (by linarith [hα.2, hβ.2])

end Pushed

end IsValid

end Canon.UnorientedDiagram.Layout
