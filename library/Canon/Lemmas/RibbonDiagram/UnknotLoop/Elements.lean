/-
The points of the figure of the closure of a vertical strand.
-/
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Maps
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# The points of the figure of the closure of a vertical strand

Every point of the figure lies on the lower arc, on the upper arc or on one of the two strands
between them, with a known direction, and is framed by `RibbonDiagramB.UnknotLoop.framing` up to a
positive factor and a multiple of the direction.

## Main definitions

* `RibbonDiagramB.UnknotLoop.IsLoopElem p τ n`: `p` is a point of the loop, `τ` its direction
  and `n` its framing.

## Main results

* `RibbonDiagramB.UnknotLoop.isLoopElem_of_mem`: every element of the figure is one.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-- The vector `τ` is a direction of the loop at its point `p`. -/
def IsDirection (p τ : ℝ × ℝ × ℝ) : Prop :=
  (∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), p = lowPoint s ∧
      τ = (0, -(a * deriv (smoothStep (1 / 3) (2 / 3)) s / 2), a * deriv arcHeight s / 2)) ∨
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), p = highPoint s ∧
      τ = (0, -(a * deriv (smoothStep (1 / 3) (2 / 3)) s / 2), -(a * deriv arcHeight s / 8))) ∨
    ∃ z ∈ Icc (1 / 2 : ℝ) (7 / 8), ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ a > (0 : ℝ),
      p = midPoint ε z ∧ τ = a • (deriv crossOffset z, deriv crossSide z, ε)

/-- The vector `τ` is a direction of the loop at its point `p` and `n` is a framing there. -/
def IsLoopElem (p τ n : ℝ × ℝ × ℝ) : Prop :=
  IsDirection p τ ∧ ∃ β > (0 : ℝ), ∃ η : ℝ, n = β • framing p + η • τ

theorem IsDirection.onLoop {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) : OnLoop p := by
  rcases h with ⟨s, hs, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ | ⟨z, hz, ε, hε, a, -, rfl, -⟩
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
  · exact Or.inr (Or.inr ⟨z, hz, ε, hε, rfl⟩)

theorem upward_midPoint_one (z : ℝ) : upward (midPoint 1 z) = 1 := by
  have := sixteenth_le_normSq z
  refine smoothStep_of_ge (by norm_num) ?_
  simp only [midPoint]
  linarith

theorem upward_midPoint_neg_one (z : ℝ) : upward (midPoint (-1) z) = 0 := by
  have := sixteenth_le_normSq z
  refine smoothStep_of_le (by norm_num) ?_
  simp only [midPoint]
  linarith

/-- Where the full turn has not begun or is over the framing is the first direction. -/
theorem framing_eq_of_twistStep {p : ℝ × ℝ × ℝ}
    (h : twistStep p.2.2 = 0 ∨ twistStep p.2.2 = 1) : framing p = (1, 0, 0) := by
  rcases h with h | h <;> simp [framing, framingX, framingY, h]

theorem hasDerivAt_midPoint (ε z : ℝ) :
    HasDerivAt (midPoint ε) (ε * deriv crossOffset z, ε * deriv crossSide z, 1) z :=
  (((contDiff_crossOffset.differentiable (by simp) z).hasDerivAt.const_mul ε).const_add _).prodMk
    ((((contDiff_crossSide.differentiable (by simp) z).hasDerivAt.const_mul ε).const_add _).prodMk
      (hasDerivAt_id z))

variable {C : Type u} [Category.{v} C]

/-- A piece of a strand of the loop. -/
theorem isLoopElem_of_piece {X : C} {γ ν : ℝ → ℝ × ℝ × ℝ} {ε k m : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hk : 0 < k) (hm : 1 / 2 ≤ m) (hkm : k + m ≤ 7 / 8) (hγ : Differentiable ℝ γ)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, γ t = midPoint ε (k * t + m))
    (hν : ∀ t ∈ Icc (0 : ℝ) 1, ∃ β > (0 : ℝ), ν t = β • framing (γ t))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (curveFigure γ ν ε X).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  obtain ⟨t, ht, a, ha, b, hb, e, rfl⟩ := hz
  have haff : HasDerivAt (fun t : ℝ => k * t + m) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).add_const m
  have hd := (hasDerivAt_midPoint ε (k * t + m)).scomp t haff
  have hγ' : deriv γ t =
      k • (ε * deriv crossOffset (k * t + m), ε * deriv crossSide (k * t + m), (1 : ℝ)) := by
    rw [← hd.deriv]
    exact deriv_eq_of_eqOn_Icc zero_lt_one (hγ t) hd.differentiableAt (fun u hu => heq u hu) ht
  obtain ⟨β, hβ, hνt⟩ := hν t ht
  refine ⟨Or.inr (Or.inr ⟨k * t + m, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ε, hε, a * k,
    mul_pos ha hk, heq t ht, ?_⟩), b * β, mul_pos hb hβ, e / (a * ε), ?_⟩
  · have h2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp only [hγ', Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, by ring⟩
    · linear_combination a * k * deriv crossOffset (k * t + m) * h2
    · linear_combination a * k * deriv crossSide (k * t + m) * h2
  · have h0 : a * ε ≠ 0 := by rcases hε with rfl | rfl <;> simp [ha.ne']
    show b • ν t + e • deriv γ t = _
    rw [hνt, smul_smul, smul_smul, div_mul_cancel₀ e h0]

theorem framing_lowPoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : framing (lowPoint s) = (1, 0, 0) :=
  framing_eq_of_twistStep (Or.inl (twistStep_low (by linarith [(lowPoint_height hs).2])))

theorem framing_highPoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : framing (highPoint s) = (1, 0, 0) :=
  framing_eq_of_twistStep (Or.inr (twistStep_high (by linarith [(highPoint_height hs).1])))

theorem arcFraming_one_zero (s : ℝ) : arcFraming (1, 0) s = (1, 0, 0) := by
  simp [arcFraming]

/-- The lower arc. -/
theorem isLoopElem_low {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) X).map (squeeze false)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [Figure.map_squeeze] at hz
  obtain ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩ := hz
  have hp : squeeze false (arc true 0 (1 / 2, 1 / 2) s) = lowPoint s := by
    simp only [squeeze, arc, lowPoint, level, outward]
    norm_num
  have hd := (hasDerivAt_arc true 0 (1 / 2, 1 / 2) s).deriv
  refine ⟨Or.inl ⟨s, hs, a, ha, hp, ?_⟩, b, hb, e / -a, ?_⟩
  · simp only [hd, outward, squeezeL_apply, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · simp only [hp, framing_lowPoint hs, arcFraming_one_zero, map_add, map_smul, smul_smul]
    rw [show squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [squeezeL_apply],
      show e / -a * (a * -outward true) = e by simp [outward]; field_simp]

/-- The upper arc. -/
theorem isLoopElem_high {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((((arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) X).map
      (squeeze true)).map (squeeze true)).map (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  simp only [Figure.map_squeeze] at hz
  obtain ⟨_, ⟨_, ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
  have hp : squeeze true (squeeze true (squeeze true (arc false 0 (1 / 2, 1 / 2) s))) =
      highPoint s := by
    simp only [squeeze, arc, highPoint, level, outward]
    norm_num
    ring
  have hd := (hasDerivAt_arc false 0 (1 / 2, 1 / 2) s).deriv
  refine ⟨Or.inr (Or.inl ⟨s, hs, a, ha, hp, ?_⟩), b, hb, e / -a, ?_⟩
  · simp only [hd, outward, squeezeL_apply, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · simp only [hp, framing_highPoint hs, arcFraming_one_zero, map_add, map_smul, smul_smul]
    rw [show squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [squeezeL_apply],
      show squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [squeezeL_apply],
      show squeezeL ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) by simp [squeezeL_apply],
      show e / -a * (a * -outward true) = e by simp [outward]; field_simp]

/-- The vertical line over the centre of the square is differentiable. -/
theorem differentiable_centre :
    Differentiable ℝ fun τ : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ) := by
  fun_prop

theorem differentiable_squeeze (top : Bool) : Differentiable ℝ (squeeze top) :=
  (contDiff_squeeze top).differentiable (by simp)

theorem differentiable_tube_const (m : Block) : Differentiable ℝ (Block.tube fun _ => m) :=
  (Block.contDiff_tube contDiff_const).differentiable (by simp)

/-- The world line of the centre of the square along a path of blocks, with its framing. -/
def worldLine (P : ℝ → Block) (σ : ℝ) (X : C) : Figure C :=
  curveFigure (fun τ => (((P τ).app (1 / 2, 1 / 2)).1, ((P τ).app (1 / 2, 1 / 2)).2, τ))
    (fun τ => (((P τ).lin (1, 0)).1, ((P τ).lin (1, 0)).2, 0)) σ X

theorem differentiable_worldLine {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) :
    Differentiable ℝ fun τ : ℝ =>
      (((P τ).app (1 / 2, 1 / 2)).1, ((P τ).app (1 / 2, 1 / 2)).2, τ) :=
  ((Block.contDiff_tube hP).differentiable (by simp)).comp differentiable_centre

/-- The piece of the upward strand below the full turn. -/
theorem isLoopElem_leftLine {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (((((curveFigure (fun τ : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward true) X).map (squeeze false)).map (Block.tube fun _ => Block.lHalf)).map
        (squeeze false)).map (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [curveFigure, curveFigureOn_map_squeeze false differentiable_centre,
    curveFigureOn_map_tube_const Block.lHalf ((differentiable_squeeze _).comp differentiable_centre),
    curveFigureOn_map_squeeze false ((differentiable_tube_const _).comp
      ((differentiable_squeeze _).comp differentiable_centre)),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp ((differentiable_squeeze _).comp differentiable_centre)))] at hz
  refine isLoopElem_of_piece (k := 1 / 8) (m := 1 / 2) (Or.inl rfl) (by norm_num) le_rfl
    (by norm_num)
    ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp ((differentiable_squeeze _).comp differentiable_centre))))
    ?_ ?_ hz
  · intro t ht
    have hlow : 1 / 8 * t + 1 / 2 ≤ (3 / 4 : ℝ) := by linarith [ht.2]
    simp only [Function.comp_apply, squeeze, Block.tube, level, Block.lHalf, Block.app_rect,
      midPoint, crossOffset_low hlow, crossSide_low hlow]
    norm_num
    ring
  · intro t ht
    refine ⟨1, one_pos, ?_⟩
    have hst : twistStep (1 / 8 * t + 1 / 2) = 0 := twistStep_low (by linarith [ht.2])
    rw [one_smul, framing_eq_of_twistStep (Or.inl ?_)]
    · simp [Block.lHalf, Block.lin_rect]
    · rw [← hst]
      congr 1
      simp only [Function.comp_apply, squeeze, Block.tube, level]
      norm_num
      ring

/-- The piece of the upward strand with the full turn. -/
theorem isLoopElem_leftTurn {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (((((worldLine Block.fullTurn (outward true) X).map (squeeze true)).map
        (Block.tube fun _ => Block.lHalf)).map (squeeze false)).map (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [worldLine, curveFigure, curveFigureOn_map_squeeze true (differentiable_worldLine Block.contDiff_fullTurn),
    curveFigureOn_map_tube_const Block.lHalf ((differentiable_squeeze _).comp
      (differentiable_worldLine Block.contDiff_fullTurn)),
    curveFigureOn_map_squeeze false ((differentiable_tube_const _).comp
      ((differentiable_squeeze _).comp (differentiable_worldLine Block.contDiff_fullTurn))),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp ((differentiable_squeeze _).comp
        (differentiable_worldLine Block.contDiff_fullTurn))))] at hz
  refine isLoopElem_of_piece (k := 1 / 8) (m := 5 / 8) (Or.inl rfl) (by norm_num) (by norm_num)
    (by norm_num)
    ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp ((differentiable_squeeze _).comp
        (differentiable_worldLine Block.contDiff_fullTurn)))))
    ?_ ?_ hz
  · intro t ht
    have hlow : 1 / 8 * t + 5 / 8 ≤ (3 / 4 : ℝ) := by linarith [ht.2]
    simp only [Function.comp_apply, squeeze, Block.tube, level, Block.lHalf,
      midPoint, crossOffset_low hlow, crossSide_low hlow, Block.fullTurn, Block.spin, Block.app, Block.rect,
      Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro t ht
    have hc : 0 < 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 := by
      linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
    refine ⟨_, hc, ?_⟩
    have hlow : 1 / 8 * t + 5 / 8 ≤ (3 / 4 : ℝ) := by linarith [ht.2]
    have hpt : ((squeeze true ∘ squeeze false ∘ (Block.tube fun _ => Block.lHalf) ∘
        squeeze true ∘ fun τ => (((Block.fullTurn τ).app (1 / 2, 1 / 2)).1,
          ((Block.fullTurn τ).app (1 / 2, 1 / 2)).2, τ)) t) = midPoint 1 (1 / 8 * t + 5 / 8) := by
      simp only [Function.comp_apply, squeeze, Block.tube, level, Block.lHalf,
        midPoint, crossOffset_low hlow, crossSide_low hlow, Block.fullTurn, Block.spin, Block.app, Block.rect,
        Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [hpt]
    have hst : twistStep (1 / 8 * t + 5 / 8) = smoothStep (4 / 9) (5 / 9) t := by
      rw [twistStep]
      congr 1
      ring
    simp only [framing, framingX, framingY, upward_midPoint_one, Block.fullTurn, Block.spin,
      Block.lin, Block.lHalf, Block.rect, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    simp only [midPoint, hst]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The piece of the downward strand below the crossing. -/
theorem isLoopElem_rightLine {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((((curveFigure (fun τ : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward false) X).map (Block.tube fun _ => Block.rHalf)).map (squeeze false)).map
        (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [curveFigure, curveFigureOn_map_tube_const Block.rHalf differentiable_centre,
    curveFigureOn_map_squeeze false ((differentiable_tube_const _).comp differentiable_centre),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp differentiable_centre))] at hz
  refine isLoopElem_of_piece (k := 1 / 4) (m := 1 / 2) (Or.inr rfl) (by norm_num) le_rfl
    (by norm_num)
    ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      ((differentiable_tube_const _).comp differentiable_centre)))
    ?_ ?_ hz
  · intro t ht
    have hlow : 1 / 4 * t + 1 / 2 ≤ (3 / 4 : ℝ) := by linarith [ht.2]
    simp only [Function.comp_apply, squeeze, Block.tube, level, Block.rHalf, Block.app_rect,
      midPoint, crossOffset_low hlow, crossSide_low hlow]
    norm_num
    ring
  · intro t ht
    refine ⟨1, one_pos, ?_⟩
    have hlow : 1 / 4 * t + 1 / 2 ≤ (3 / 4 : ℝ) := by linarith [ht.2]
    have hpt : ((squeeze true ∘ squeeze false ∘ (Block.tube fun _ => Block.rHalf) ∘
        fun τ => ((1 / 2 : ℝ), (1 / 2 : ℝ), τ)) t) = midPoint (-1) (1 / 4 * t + 1 / 2) := by
      simp only [Function.comp_apply, squeeze, Block.tube, level, Block.rHalf, Block.app_rect,
        midPoint, crossOffset_low hlow, crossSide_low hlow]
      norm_num
      ring
    rw [hpt, one_smul]
    simp [framing, framingX, framingY, upward_midPoint_neg_one, Block.rHalf, Block.lin_rect]

/-- The piece of the upward strand that crosses in front. -/
theorem isLoopElem_frontCross {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((((worldLine (Block.cross Block.front Block.lHalf Block.rHalf) (outward true) X).map
        (squeeze false)).map (squeeze true)).map (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [worldLine, curveFigure, curveFigureOn_map_squeeze false
      (differentiable_worldLine (Block.contDiff_cross Block.front Block.lHalf Block.rHalf)),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.front Block.lHalf Block.rHalf))),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.front Block.lHalf Block.rHalf))))] at hz
  refine isLoopElem_of_piece (k := 1 / 8) (m := 3 / 4) (Or.inl rfl) (by norm_num) (by norm_num)
    (by norm_num)
    ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.front Block.lHalf Block.rHalf)))))
    ?_ ?_ hz
  · intro t _
    have e : 8 * (1 / 8 * t + 3 / 4) - 6 = t := by ring
    simp only [Function.comp_apply, squeeze, level, midPoint, crossOffset, crossSide, crossStep,
      e, Block.cross, Block.slide3, Block.comp, Block.front, Block.lHalf, Block.rHalf,
      Block.rect, Block.app, Block.lin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk_sub_mk]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro t ht
    refine ⟨1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, ?_, ?_⟩
    · linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
    rw [framing_eq_of_twistStep (Or.inr (twistStep_high ?_))]
    · simp only [Block.cross, Block.slide3, Block.comp, Block.front, Block.lHalf, Block.rHalf,
        Block.rect, Block.app, Block.lin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        Prod.mk_sub_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    · simp only [Function.comp_apply, squeeze, level]
      norm_num
      linarith [ht.1]

/-- The piece of the downward strand that crosses at the back. -/
theorem isLoopElem_backCross {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ ((((worldLine (Block.cross Block.back Block.rHalf Block.lHalf) (outward false) X).map
        (squeeze false)).map (squeeze true)).map (squeeze true)).1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [worldLine, curveFigure, curveFigureOn_map_squeeze false
      (differentiable_worldLine (Block.contDiff_cross Block.back Block.rHalf Block.lHalf)),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.back Block.rHalf Block.lHalf))),
    curveFigureOn_map_squeeze true ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.back Block.rHalf Block.lHalf))))] at hz
  refine isLoopElem_of_piece (k := 1 / 8) (m := 3 / 4) (Or.inr rfl) (by norm_num) (by norm_num)
    (by norm_num)
    ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp ((differentiable_squeeze _).comp
      (differentiable_worldLine (Block.contDiff_cross Block.back Block.rHalf Block.lHalf)))))
    ?_ ?_ hz
  · intro t _
    have e : 8 * (1 / 8 * t + 3 / 4) - 6 = t := by ring
    simp only [Function.comp_apply, squeeze, level, midPoint, crossOffset, crossSide, crossStep,
      e, Block.cross, Block.slide3, Block.comp, Block.back, Block.lHalf, Block.rHalf,
      Block.rect, Block.app, Block.lin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk_sub_mk]
    norm_num
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro t ht
    refine ⟨1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, ?_, ?_⟩
    · linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
    rw [framing_eq_of_twistStep (Or.inr (twistStep_high ?_))]
    · simp only [Block.cross, Block.slide3, Block.comp, Block.back, Block.lHalf, Block.rHalf,
        Block.rect, Block.app, Block.lin, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        Prod.mk_sub_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    · simp only [Function.comp_apply, squeeze, level]
      norm_num
      linarith [ht.1]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The figure of the closure of a vertical strand** consists of elements of the loop. -/
theorem isLoopElem_of_mem {V : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
      RibbonDiagramB C _ _).closure.figure.1) :
    IsLoopElem z.1 z.2.1 z.2.2.1 := by
  rw [figure_closure] at hz
  simp only [figure, boundary, Boundary.braidFigure,
    Boundary.tubeFigure_eq_iSup_curveFigure _ Block.contDiff_fullTurn,
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross Block.front Block.lHalf
      Block.rHalf),
    Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_cross Block.back Block.rHalf
      Block.lHalf),
    Boundary.cylinder_eq_iSup_curveFigure, point, iSup_singleton, Figure.map_sup, Prod.fst_sup,
    Set.sup_eq_union, mem_union] at hz
  rcases hz with hz | (((hz | hz) | hz) | (hz | hz) | hz)
  · exact isLoopElem_low hz
  · exact isLoopElem_leftLine hz
  · exact isLoopElem_leftTurn hz
  · exact isLoopElem_rightLine hz
  · exact isLoopElem_frontCross hz
  · exact isLoopElem_backCross hz
  · exact isLoopElem_high hz

end RibbonDiagramB.UnknotLoop

end
