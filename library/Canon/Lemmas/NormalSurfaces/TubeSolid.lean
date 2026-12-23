/-
A straight solid tube between the triangles at two corners of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.LinkSurface

/-!
# The solid tube between two corner triangles

For an ordering `π` of the vertices, the triangles at height `3 / 4` in the corners `π 0` and
`π 1` are joined inside the tetrahedron by a straight solid tube of radius `1 / 30`.  It is a
cylinder over the disc, with the two ends on the triangles, and it carries the tubed piece.

## Main results

* `NormalSurfaces.isTubedPiece_tubePiece`: the tubed piece of the two triangles.
* `NormalSurfaces.mem_range_solidTubePoint`: the solid tube by inequalities.
* `NormalSurfaces.mem_tubePiece_iff`: the tubed piece as two punctured triangles and a tube.
-/

open Set Metric NormalSurface
open scoped unitInterval

noncomputable section

namespace NormalSurfaces

variable (π : Equiv.Perm (Fin 4))

/-- The coordinates of a point of the closed disc lie between `-1` and `1`. -/
theorem disc_coord_bounds (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 2) :
    -1 ≤ u.1 i ∧ u.1 i ≤ 1 :=
  abs_le.1 ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 i).trans (mem_closedBall_zero_iff.1 u.2))

/-- The coordinates, in the order of `π`, of the point of the solid tube over `u` at the time
`s`. -/
def solidTubeCoord (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Fin 4 → ℝ :=
  ![(1 - s) * (3 / 4) + s * (1 / 4 - (2 / 15 + (u 0 + u 1) / 30)),
    s * (3 / 4) + (1 - s) * (1 / 4 - (2 / 15 + (u 0 + u 1) / 30)),
    1 / 15 + u 0 / 30, 1 / 15 + u 1 / 30]

/-- All coordinates of a point of the solid tube are positive. -/
theorem solidTubeCoord_pos (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : I) (k : Fin 4) :
    0 < solidTubeCoord u.1 s k := by
  obtain ⟨h0, h0'⟩ := disc_coord_bounds u 0
  obtain ⟨h1, h1'⟩ := disc_coord_bounds u 1
  obtain ⟨hs, hs'⟩ := s.2
  fin_cases k <;> simp [solidTubeCoord] <;> nlinarith

/-- The point of the solid tube over a point of the disc at a time. -/
def solidTubePoint (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => solidTubeCoord q.1.1 q.2 (π.symm i), fun i => (solidTubeCoord_pos q.1 q.2 _).le, by
    rw [Equiv.sum_comp π.symm, Fin.sum_univ_four]
    simp only [solidTubeCoord, Matrix.cons_val]
    ring⟩

/-- The coordinate at the vertex `π k` of a point of the solid tube. -/
theorem solidTubePoint_apply (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) (k : Fin 4) :
    solidTubePoint π q (π k) = solidTubeCoord q.1.1 q.2 k :=
  congrArg (solidTubeCoord q.1.1 q.2) (π.symm_apply_apply k)

/-- The solid tube lies inside the tetrahedron. -/
theorem solidTubePoint_ne_zero (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) (i : Fin 4) :
    solidTubePoint π q i ≠ 0 :=
  (solidTubeCoord_pos q.1 q.2 _).ne'

/-- The parametrisation of the solid tube is continuous. -/
theorem continuous_solidTubePoint : Continuous (solidTubePoint π) := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  obtain ⟨k, rfl⟩ := π.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases k <;> simp [solidTubeCoord] <;> fun_prop

/-- The parametrisation of the solid tube is injective. -/
theorem injective_solidTubePoint : Function.Injective (solidTubePoint π) := by
  intro p q h
  have hk : ∀ k, solidTubeCoord p.1.1 p.2 k = solidTubeCoord q.1.1 q.2 k := fun k => by
    rw [← solidTubePoint_apply π p, ← solidTubePoint_apply π q, h]
  have h0 := hk 0
  have h2 := hk 2
  have h3 := hk 3
  simp only [solidTubeCoord, Matrix.cons_val] at h0 h2 h3
  have e0 : p.1.1 0 = q.1.1 0 := by linarith
  have e1 : p.1.1 1 = q.1.1 1 := by linarith
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · ext i
    fin_cases i <;> assumption
  · rw [e0, e1] at h0
    have := (disc_coord_bounds q.1 0).1
    have := (disc_coord_bounds q.1 1).1
    refine mul_right_cancel₀
      (b := 1 / 4 - (2 / 15 + (q.1.1 0 + q.1.1 1) / 30) - 3 / 4) ?_ (by linarith)
    intro e
    linarith

/-- The distance to the axis. -/
theorem tubeRadiusSq_solidTubePoint (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I) :
    tubeRadiusSq π (1 / 30) (solidTubePoint π q) = (1 / 30) ^ 2 * ‖q.1.1‖ ^ 2 := by
  rw [tubeRadiusSq, solidTubePoint_apply, solidTubePoint_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [solidTubeCoord]
  ring

/-- The four coordinates in the order of `π` sum to one. -/
theorem coord_sum (x : stdSimplex ℝ (Fin 4)) :
    x (π 0) + x (π 1) + x (π 2) + x (π 3) = 1 :=
  (Fin.sum_univ_four fun k => x (π k)).symm.trans
    ((Equiv.sum_comp π fun i => x i).trans x.2.2)

/-- Coordinates in the tetrahedron are nonnegative. -/
theorem coord_nonneg (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) : 0 ≤ x i :=
  x.2.1 i

/-- Near the axis the coordinates off the edge are between `1 / 30` and `1 / 10`. -/
theorem coord_bounds {x : stdSimplex ℝ (Fin 4)}
    (h : tubeRadiusSq π (1 / 30) x ≤ (1 / 30) ^ 2) :
    (1 / 30 ≤ x (π 2) ∧ x (π 2) ≤ 1 / 10) ∧ 1 / 30 ≤ x (π 3) ∧ x (π 3) ≤ 1 / 10 := by
  rw [tubeRadiusSq] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x (π 2) - 2 * (1 / 30)), sq_nonneg (x (π 3) - 2 * (1 / 30))]

/-- The solid tube is cut out by three inequalities. -/
theorem mem_range_solidTubePoint {x : stdSimplex ℝ (Fin 4)}
    (h : tubeRadiusSq π (1 / 30) x ≤ (1 / 30) ^ 2) (ha : x (π 0) ≤ 3 / 4)
    (hb : x (π 1) ≤ 3 / 4) : x ∈ range (solidTubePoint π) := by
  obtain ⟨⟨h2, h2'⟩, h3, h3'⟩ := coord_bounds π h
  set u : EuclideanSpace ℝ (Fin 2) := !₂[30 * x (π 2) - 2, 30 * x (π 3) - 2] with hu
  have hu1 : ‖u‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [hu, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    rw [tubeRadiusSq] at h
    linarith
  have hsum := coord_sum π x
  have hD : 0 < 1 / 2 + x (π 2) + x (π 3) := by linarith
  refine ⟨(⟨u, mem_closedBall_zero_iff.2 hu1⟩,
    ⟨(3 / 4 - x (π 0)) / (1 / 2 + x (π 2) + x (π 3)), ?_, ?_⟩), ?_⟩
  · exact div_nonneg (by linarith) hD.le
  · rw [div_le_one hD]
    linarith
  ext i
  obtain ⟨k, rfl⟩ := π.surjective i
  rw [solidTubePoint_apply]
  have hs := div_mul_cancel₀ (3 / 4 - x (π 0)) hD.ne'
  fin_cases k <;> simp only [solidTubeCoord, hu, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · linear_combination -hs
  · linear_combination hs - hsum
  · ring
  · ring

/-- A point of the triangle at `π 0` is on the end of the solid tube at time zero only. -/
theorem eq_zero_of_solidTubePoint_apply {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I}
    (h : solidTubePoint π q (π 0) = 3 / 4) : q.2 = 0 := by
  rw [solidTubePoint_apply] at h
  obtain ⟨⟨h2, -⟩, h3, -⟩ := coord_bounds π (x := solidTubePoint π q) (by
    rw [tubeRadiusSq_solidTubePoint]
    nlinarith [norm_nonneg q.1.1, mem_closedBall_zero_iff.1 q.1.2])
  rw [solidTubePoint_apply] at h2 h3
  simp only [solidTubeCoord, Matrix.cons_val] at h h2 h3
  refine Subtype.ext ((mul_eq_zero.1 (show ((q.2 : ℝ)) *
    (1 / 4 - (2 / 15 + (q.1.1 0 + q.1.1 1) / 30) - 3 / 4) = 0 by linarith)).resolve_right ?_)
  intro e
  linarith

/-- A point of the triangle at `π 1` is on the end of the solid tube at time one only. -/
theorem eq_one_of_solidTubePoint_apply {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I}
    (h : solidTubePoint π q (π 1) = 3 / 4) : q.2 = 1 := by
  rw [solidTubePoint_apply] at h
  obtain ⟨⟨h2, -⟩, h3, -⟩ := coord_bounds π (x := solidTubePoint π q) (by
    rw [tubeRadiusSq_solidTubePoint]
    nlinarith [norm_nonneg q.1.1, mem_closedBall_zero_iff.1 q.1.2])
  rw [solidTubePoint_apply] at h2 h3
  simp only [solidTubeCoord, Matrix.cons_val] at h h2 h3
  refine Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (show ((q.2 : ℝ) - 1) *
    (3 / 4 - (1 / 4 - (2 / 15 + (q.1.1 0 + q.1.1 1) / 30))) = 0 by linarith)).resolve_right ?_))
  intro e
  linarith

/-- At time zero the tube is on the triangle at `π 0`. -/
theorem solidTubePoint_zero_apply (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    solidTubePoint π (u, 0) (π 0) = 3 / 4 := by
  simp [solidTubePoint_apply, solidTubeCoord]

/-- At time one the tube is on the triangle at `π 1`. -/
theorem solidTubePoint_one_apply (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    solidTubePoint π (u, 1) (π 1) = 3 / 4 := by
  simp [solidTubePoint_apply, solidTubeCoord]

/-- The two corner triangles and the radius `1 / 30` are tube data. -/
theorem isTubeData_cornerFunction :
    IsTubeData π (cornerFunction (π 0)) (fun i => -cornerFunction (π 1) i) (1 / 30) := by
  have hd : ∀ x, affineValue (fun i => -cornerFunction (π 1) i) x = x (π 1) - 3 / 4 := fun x => by
    rw [← neg_sub, ← affineValue_cornerFunction (π 1) x]
    simp [affineValue]
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun x hx hx' => ?_, by norm_num, by norm_num,
    fun x hx => ?_⟩
  · dsimp only [cornerFunction]
    constructor <;> split_ifs <;> norm_num
  iterate 4 · norm_num [cornerFunction, h01, h01.symm]
  · rw [affineValue_cornerFunction] at hx
    rw [hd] at hx'
    linarith [coord_sum π x, coord_nonneg x (π 2), coord_nonneg x (π 3)]
  · obtain ⟨⟨h2, h2'⟩, h3, h3'⟩ := coord_bounds π hx
    rw [affineValue_cornerFunction, hd]
    have := coord_sum π x
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith

/-- The two punctured triangles with the tube between them. -/
def tubePiece : Set (stdSimplex ℝ (Fin 4)) :=
  tubedModel π (cornerFunction (π 0)) (fun i => -cornerFunction (π 1) i) (1 / 30)

/-- They form a tubed piece. -/
theorem isTubedPiece_tubePiece : IsTubedPiece (tubePiece π) := by
  exact ⟨Homeomorph.refl _, π, _, _, _, fun _ _ => Iff.rfl, isTubeData_cornerFunction π,
    (image_id _).symm⟩

/-- The two triangles are not parallel: some edge is met in a single point. -/
theorem exists_edge_once_tubePiece :
    ∃ a b : Fin 4, a ≠ b ∧ (tubePiece π ∩ edgeOf a b).Nonempty ∧
      (tubePiece π ∩ edgeOf a b).Subsingleton := by
  have h := exists_edge_once_of_ne_type (φ := Homeomorph.refl _) (fun _ _ => Iff.rfl)
    (isTubeData_cornerFunction π) (i := π 2)
    (by norm_num [cornerFunction, π.injective.ne (show (2 : Fin 4) ≠ 0 by decide),
      π.injective.ne (show (2 : Fin 4) ≠ 1 by decide)])
  simpa [tubePiece] using h

/-- The tubed piece: each triangle off the inside of its end of the solid tube, and the side. -/
theorem mem_tubePiece_iff {x : stdSimplex ℝ (Fin 4)} :
    x ∈ tubePiece π ↔
      (x ∈ cornerTriangle (π 0) ∧
          ¬∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖u.1‖ < 1 ∧ solidTubePoint π (u, 0) = x) ∨
        (x ∈ cornerTriangle (π 1) ∧
          ¬∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            ‖u.1‖ < 1 ∧ solidTubePoint π (u, 1) = x) ∨
        ∃ q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × I,
          ‖q.1.1‖ = 1 ∧ solidTubePoint π q = x := by
  have hd : affineValue (fun i => -cornerFunction (π 1) i) x = x (π 1) - 3 / 4 := by
    rw [← neg_sub, ← affineValue_cornerFunction (π 1) x]
    simp [affineValue]
  have hsum := coord_sum π x
  have h2 := coord_nonneg x (π 2)
  have h3 := coord_nonneg x (π 3)
  have hρ : ∀ (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : I),
      (tubeRadiusSq π (1 / 30) (solidTubePoint π (u, s)) < (1 / 30) ^ 2 ↔ ‖u.1‖ < 1) := fun u s =>
          by
    rw [tubeRadiusSq_solidTubePoint]
    constructor <;> intro h <;> nlinarith [norm_nonneg u.1]
  have hhole : ∀ (k : Fin 4) (s : I), x (π k) = 3 / 4 → (k = 0 ∧ s = 0 ∨ k = 1 ∧ s = 1) →
      ((1 / 30) ^ 2 ≤ tubeRadiusSq π (1 / 30) x ↔
        ¬∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖u.1‖ < 1 ∧ solidTubePoint π (u, s) = x) := fun k s hk hks => by
    constructor
    · rintro h ⟨u, hu, rfl⟩
      exact absurd ((hρ u s).2 hu) h.not_gt
    · refine fun h => le_of_not_gt fun hlt => h ?_
      have hab : x (π 0) ≤ 3 / 4 ∧ x (π 1) ≤ 3 / 4 := by
        rcases hks with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;>
          linarith
      obtain ⟨⟨u, s'⟩, rfl⟩ := mem_range_solidTubePoint π hlt.le hab.1 hab.2
      obtain rfl : s' = s := by
        rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [eq_zero_of_solidTubePoint_apply π hk, eq_one_of_solidTubePoint_apply π hk]
      exact ⟨u, (hρ u s').1 hlt, rfl⟩
  simp only [tubePiece, tubedModel, mem_union, mem_ofPred_eq, affineValue_cornerFunction, hd,
    cornerTriangle, sub_eq_zero, eq_comm (a := (3 / 4 : ℝ))]
  constructor
  · rintro (⟨ha | hb, h⟩ | ⟨h, hcd⟩)
    · exact .inl ⟨ha, (hhole 0 0 ha (.inl ⟨rfl, rfl⟩)).1 h⟩
    · exact .inr (.inl ⟨hb, (hhole 1 1 hb (.inr ⟨rfl, rfl⟩)).1 h⟩)
    · obtain ⟨⟨h2, -⟩, h3, -⟩ := coord_bounds π h.le
      have hab : x (π 0) ≤ 3 / 4 ∧ x (π 1) ≤ 3 / 4 := by
        constructor <;> nlinarith
      obtain ⟨q, rfl⟩ := mem_range_solidTubePoint π h.le hab.1 hab.2
      refine .inr (.inr ⟨q, ?_, rfl⟩)
      rw [tubeRadiusSq_solidTubePoint] at h
      nlinarith [norm_nonneg q.1.1]
  · rintro (⟨ha, h⟩ | ⟨hb, h⟩ | ⟨q, hq, rfl⟩)
    · exact .inl ⟨.inl ha, (hhole 0 0 ha (.inl ⟨rfl, rfl⟩)).2 h⟩
    · exact .inl ⟨.inr hb, (hhole 1 1 hb (.inr ⟨rfl, rfl⟩)).2 h⟩
    · refine .inr ⟨by rw [tubeRadiusSq_solidTubePoint, hq]; ring, ?_⟩
      have := (disc_coord_bounds q.1 0).1
      have := (disc_coord_bounds q.1 1).1
      obtain ⟨hs, hs'⟩ := q.2.2
      rw [solidTubePoint_apply, solidTubePoint_apply]
      simp only [solidTubeCoord, Matrix.cons_val]
      apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith

end NormalSurfaces

end
