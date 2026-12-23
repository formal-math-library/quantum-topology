import Canon.Lemmas.RibbonTangleFunctor.MovingPoints

/-!
# Drawings of crossings

A crossing of two letters is drawn by two points that exchange their places in the square, one in
front of the other. Every such motion draws the crossing, up to deformation.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.crossingExpr`: the crossing of a given sign, as an expression.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_crossing`: diagrams that draw a crossing.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

variable {C : Type u}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The motion of two points that draws the crossing of two letters: for `ε = true` the first letter
passes in front of the second one, for `ε = false` behind it. -/
def crossingPoints (ε : Bool) (a b : C × Bool) : MovingPoints (Fin 2) C :=
  if ε then letterPoints ![a, b] Block.isPath_braid else letterPoints ![a, b] isPath_braidInv

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The positions of the two points of a crossing. -/
theorem crossingPoints_pos (ε : Bool) (a b : C × Bool) (i : Fin 2) (t : ℝ) :
    (crossingPoints ε a b).pos i t =
      (1 / 2 + ![1, -1] i * outward ε *
          ((smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4),
        1 / 2 + ![1, -1] i * (smoothStep (4 / 9) (5 / 9) t / 2 - 1 / 4)) := by
  cases ε <;> fin_cases i
  · show (slide3 lHalf (back.comp lHalf) (back.comp rHalf) rHalf t).app (1 / 2, 1 / 2) = _
    ext
    · simp only [slide3, back, lHalf, rHalf, comp_rect, app_fst]
      simp [rect, outward]
      ring
    · simp only [slide3, back, lHalf, rHalf, comp_rect, app_snd]
      simp [rect]
      ring
  · show (slide3 rHalf (front.comp rHalf) (front.comp lHalf) lHalf t).app (1 / 2, 1 / 2) = _
    ext
    · simp only [slide3, front, lHalf, rHalf, comp_rect, app_fst]
      simp [rect, outward]
      ring
    · simp only [slide3, front, lHalf, rHalf, comp_rect, app_snd]
      simp [rect]
      ring
  · show (slide3 lHalf (front.comp lHalf) (front.comp rHalf) rHalf t).app (1 / 2, 1 / 2) = _
    ext
    · simp only [slide3, front, lHalf, rHalf, comp_rect, app_fst]
      simp [rect, outward]
      ring
    · simp only [slide3, front, lHalf, rHalf, comp_rect, app_snd]
      simp [rect]
      ring
  · show (slide3 rHalf (back.comp rHalf) (back.comp lHalf) lHalf t).app (1 / 2, 1 / 2) = _
    ext
    · simp only [slide3, back, lHalf, rHalf, comp_rect, app_fst]
      simp [rect, outward]
      ring
    · simp only [slide3, back, lHalf, rHalf, comp_rect, app_snd]
      simp [rect]
      ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The framing vectors of the two points of a crossing. -/
theorem crossingPoints_frame (ε : Bool) (a b : C × Bool) (i : Fin 2) (t : ℝ) :
    (crossingPoints ε a b).frame i t =
      (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, 0) := by
  cases ε <;> fin_cases i
  · show (slide3 lHalf (back.comp lHalf) (back.comp rHalf) rHalf t).lin (1, 0) = _
    ext
    · simp only [slide3, back, lHalf, rHalf, comp_rect, lin_fst]
      simp [rect]
      ring
    · simp only [slide3, back, lHalf, rHalf, comp_rect, lin_snd]
      simp [rect]
  · show (slide3 rHalf (front.comp rHalf) (front.comp lHalf) lHalf t).lin (1, 0) = _
    ext
    · simp only [slide3, front, lHalf, rHalf, comp_rect, lin_fst]
      simp [rect]
      ring
    · simp only [slide3, front, lHalf, rHalf, comp_rect, lin_snd]
      simp [rect]
  · show (slide3 lHalf (front.comp lHalf) (front.comp rHalf) rHalf t).lin (1, 0) = _
    ext
    · simp only [slide3, front, lHalf, rHalf, comp_rect, lin_fst]
      simp [rect]
      ring
    · simp only [slide3, front, lHalf, rHalf, comp_rect, lin_snd]
      simp [rect]
  · show (slide3 rHalf (back.comp rHalf) (back.comp lHalf) lHalf t).lin (1, 0) = _
    ext
    · simp only [slide3, back, lHalf, rHalf, comp_rect, lin_fst]
      simp [rect]
      ring
    · simp only [slide3, back, lHalf, rHalf, comp_rect, lin_snd]
      simp [rect]

/-- The crossing of sign `ε` of two letters, as an expression. -/
def crossingExpr (ε : Bool) (a b : C × Bool) :
    RibbonDiagramB C ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))
      ((FreeMonoidalCategory.of b).tensor (FreeMonoidalCategory.of a)) :=
  if ε then RibbonDiagramB.crossing (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)
  else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of a)

/-- The two points of a crossing draw the crossing. -/
theorem figure_crossingPoints (ε : Bool) (a b : C × Bool) :
    (crossingPoints ε a b).figure = (crossingExpr ε a b).figure := by
  cases ε
  · refine (figure_letterPoints _ _).trans ?_
    rw [iSup_fin_two]
    rfl
  · refine (figure_letterPoints _ _).trans ?_
    rw [iSup_fin_two]
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The framed points of a row of two letters. -/
theorem pair_pts (a b : C × Bool) :
    (boundary ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b))).pts =
      {((1 / 2, 1 / 4), (1, 0), a.1, a.2), ((1 / 2, 3 / 4), (1, 0), b.1, b.2)} := by
  ext z
  simp only [boundary]
  rw [Boundary.mem_tensor_pts_iff]
  simp only [point, mem_singleton_iff, exists_eq_left, mem_insert_iff]
  norm_num

/-- **Crossings.** Two points exchange their places in the square, one of them passing in front of
the other one, and their framing vectors point to the front. Then a diagram with their figure can be
deformed into the drawing of the crossing. -/
theorem isDeformableTo_crossing (ε : Bool) (a b : C × Bool) {W : MovingPoints (Fin 2) C}
    (hcol : W.colour = ![a.1, b.1]) (hdir : W.dir = ![a.2, b.2])
    (h0 : ∀ i, W.pos i 0 = (1 / 2, 1 / 2 - ![1, -1] i * (1 / 4)) ∧ W.frame i 0 = (1, 0))
    (h1 : ∀ i, W.pos i 1 = (1 / 2, 1 / 2 + ![1, -1] i * (1 / 4)) ∧ W.frame i 1 = (1, 0))
    (hframe : ∀ i t, 0 < (W.frame i t).1)
    (hfront : ∀ t, 0 ≤ outward ε * ((W.pos 0 t).1 - (W.pos 1 t).1))
    (hlow : ∀ t ≤ 1 / 9, (W.pos 0 t).2 < (W.pos 1 t).2)
    (hhigh : ∀ t, 8 / 9 ≤ t → (W.pos 1 t).2 < (W.pos 0 t).2)
    {D D' : Diagram (boundary ((FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b)))
      (boundary ((FreeMonoidalCategory.of b).tensor (FreeMonoidalCategory.of a)))}
    (hD : D.figure = W.figure) (hD' : D'.figure = (crossingExpr ε a b).figure) :
    D.IsDeformableTo D' := by
  have hσ : outward ε * outward ε = 1 := by cases ε <;> simp [outward]
  have e0 : smoothStep (1 / 9) (2 / 9) 0 = 0 ∧ smoothStep (4 / 9) (5 / 9) 0 = 0 ∧
      smoothStep (7 / 9) (8 / 9) 0 = 0 :=
    ⟨smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num),
      smoothStep_of_le (by norm_num) (by norm_num)⟩
  have e1 : smoothStep (1 / 9) (2 / 9) 1 = 1 ∧ smoothStep (4 / 9) (5 / 9) 1 = 1 ∧
      smoothStep (7 / 9) (8 / 9) 1 = 1 :=
    ⟨smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num),
      smoothStep_of_ge (by norm_num) (by norm_num)⟩
  have hp0 : ∀ i, (crossingPoints ε a b).pos i 0 = W.pos i 0 ∧
      (crossingPoints ε a b).frame i 0 = W.frame i 0 := fun i => by
    rw [crossingPoints_pos, crossingPoints_frame, (h0 i).1, (h0 i).2, e0.1, e0.2.1, e0.2.2]
    exact ⟨Prod.ext (by dsimp only; ring) (by dsimp only; ring), by norm_num⟩
  have hp1 : ∀ i, (crossingPoints ε a b).pos i 1 = W.pos i 1 ∧
      (crossingPoints ε a b).frame i 1 = W.frame i 1 := fun i => by
    rw [crossingPoints_pos, crossingPoints_frame, (h1 i).1, (h1 i).2, e1.1, e1.2.1, e1.2.2]
    exact ⟨Prod.ext (by dsimp only; ring) (by dsimp only; ring), by norm_num⟩
  refine isDeformableTo_of_segment W (crossingPoints ε a b) ?_ ?_ hp0 hp1 ?_ ?_ ?_ ?_ hD
    (hD'.trans (figure_crossingPoints ε a b).symm)
  · rw [hcol]
    cases ε <;> (funext i; fin_cases i <;> rfl)
  · rw [hdir]
    cases ε <;> (funext i; fin_cases i <;> rfl)
  · have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        (1 - u) • W.pos 0 t + u • (crossingPoints ε a b).pos 0 t ≠
          (1 - u) • W.pos 1 t + u • (crossingPoints ε a b).pos 1 t := by
      intro u hu t h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      rw [crossingPoints_pos, crossingPoints_pos] at hx hy
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      have hf := hfront t
      rcases hu.1.eq_or_lt with h6 | h6
      · rw [← h6, sub_zero, one_smul, zero_smul, one_smul, zero_smul, add_zero, add_zero] at h
        exact zero_ne_one (W.pos_injective 0 1 t h)
      rcases le_or_gt t (1 / 9) with h7 | h7
      · have h8 := hlow t h7
        rw [smoothStep_of_le (by norm_num : (4 / 9 : ℝ) < 5 / 9) (by linarith)] at hy
        nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h8).le]
      rcases le_or_gt (8 / 9) t with h9 | h9
      · have h8 := hhigh t h9
        rw [smoothStep_of_ge (by norm_num : (4 / 9 : ℝ) < 5 / 9) (by linarith)] at hy
        nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 h8).le]
      have h10 : 0 < smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t := by
        rcases le_or_gt t (7 / 9) with h11 | h11
        · rw [smoothStep_of_le (by norm_num : (7 / 9 : ℝ) < 8 / 9) h11, sub_zero]
          rcases le_or_gt t (2 / 9) with h12 | h12
          · have := strictMonoOn_smoothStep (by norm_num : (1 / 9 : ℝ) < 2 / 9)
              (left_mem_Icc.2 (by norm_num)) ⟨h7.le, h12⟩ h7
            rwa [smoothStep_of_le (by norm_num : (1 / 9 : ℝ) < 2 / 9) le_rfl] at this
          · rw [smoothStep_of_ge (by norm_num : (1 / 9 : ℝ) < 2 / 9) h12.le]
            exact one_pos
        · rw [smoothStep_of_ge (by norm_num : (1 / 9 : ℝ) < 2 / 9) (by linarith), sub_pos]
          have := strictMonoOn_smoothStep (by norm_num : (7 / 9 : ℝ) < 8 / 9)
              ⟨h11.le, h9.le⟩ (right_mem_Icc.2 (by norm_num)) h9
          rwa [smoothStep_of_ge (by norm_num : (7 / 9 : ℝ) < 8 / 9) le_rfl] at this
      set m := smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t
      have h13 : (1 - u) * (outward ε * ((W.pos 0 t).1 - (W.pos 1 t).1)) +
          u * (outward ε * outward ε) * (m / 2) = 0 := by
        linear_combination outward ε * hx
      rw [hσ] at h13
      nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hf, mul_pos h6 h10]
    intro u hu i j t h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (key u hu t)
    · exact absurd h.symm (key u hu t)
    · rfl
  · intro u hu i t h
    have h' := congrArg Prod.fst h
    rw [crossingPoints_frame] at h'
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h'
    have h2 := hframe i t
    have h3 := smoothStep_nonneg (7 / 9) (8 / 9) t
    have h4 := smoothStep_le_one (1 / 9) (2 / 9) t
    have h5 : 0 < 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 := by
      linarith
    rcases hu.1.eq_or_lt with h6 | h6
    · rw [← h6] at h'
      simp at h'
      exact h2.ne' h'
    · nlinarith [mul_pos h6 h5, mul_nonneg (sub_nonneg.2 hu.2) h2.le]
  · rw [pair_pts]
    simp only [MovingPoints.boundary, h0, hcol, hdir]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two]
    simp only [eq_comm (a := z)]
    norm_num
  · rw [pair_pts]
    simp only [MovingPoints.boundary, h1, hcol, hdir]
    ext z
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two]
    simp only [eq_comm (a := z)]
    norm_num
    exact or_comm

end ComparisonTheorems.RibbonTangleFunctor

end
