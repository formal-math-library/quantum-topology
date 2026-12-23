/-
Regularity of the family of curves that straightens the zigzag of a cap and a cup in the
category of ribbon diagrams over the square (Cooke, Excision of skein categories and
factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.ZigzagProfile

/-!
# The family of curves that straightens a zigzag

The curves `RibbonGraphB.zigCurve` and the framings `RibbonGraphB.zigFraming` join, in the time
`u`, the straight slide of the vertical ribbons over an object to the zigzag of a cap and a
cup. This file proves the properties of the family that do not depend on the position of the
ribbons relative to each other: it is smooth, it starts at the tube of the slide and ends at
the ribbons of the zigzag, it does not move the ends of the ribbons, and it stays in the cube.

## Main results

* `RibbonGraphB.contDiff_zigCurve`, `RibbonGraphB.contDiff_zigFraming`: the family is smooth in
  the time and the parameter.
* `RibbonGraphB.zigCurve_zero`, `RibbonGraphB.zigFraming_zero`,
  `RibbonGraphB.Boundary.tubeFigure_slide_rThird_lThird`,
  `RibbonGraphB.Boundary.dual_tubeFigure_slide_lThird_rThird`: at the time `0` the ribbons are
  those of the straight slide between the outer strips.
* `RibbonGraphB.zigCurve_one`, `RibbonGraphB.zigFraming_one`,
  `RibbonGraphB.curveFigure_zigCurve_one`: at the time `1` they are the ribbons of the zigzag.
* `RibbonGraphB.zigCurve_of_le_or_ge`, `RibbonGraphB.zigFraming_of_le_or_ge`: near its two ends
  a ribbon does not move.
* `RibbonGraphB.zigCurve_mem_openCube`: the curves stay in the open cube.
-/

open CategoryTheory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-! ### Smoothness -/

/-- The curve of a ribbon of the zigzag is smooth. -/
theorem contDiff_zigStrand (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ (zigStrand mir c c' p) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => arcBump (4 * r - 1) :=
    contDiff_arcBump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun r : ℝ => arcBump (4 * r - 2) :=
    contDiff_arcBump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine (contDiff_const.add (contDiff_const.mul
    ((contDiff_const.mul h1).add (contDiff_const.mul h2)))).prodMk (ContDiff.prodMk ?_
      contDiff_zigHeight)
  cases mir
  · simpa using contDiff_const.add contDiff_zigSlide
  · simpa using contDiff_const.add (contDiff_const.sub contDiff_zigSlide)

/-- The sideways push of the straightening of the zigzag is smooth in the time and the
parameter. -/
theorem contDiff_zigPush (c c' : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigPush c c' z.1 z.2 := by
  have hs : ∀ a, ContDiff ℝ ∞ fun z : ℝ × ℝ => zigStep a z.1 := fun a =>
    (contDiff_zigStep a).comp contDiff_fst
  have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigParam z.2 := contDiff_zigParam.comp contDiff_snd
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigMid (zigParam z.2) := contDiff_zigMid.comp hp
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => arcBump (4 * zigParam z.2 - 1) :=
    contDiff_arcBump.comp ((contDiff_const.mul hp).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => arcBump (4 * zigParam z.2 - 2) :=
    contDiff_arcBump.comp ((contDiff_const.mul hp).sub contDiff_const)
  exact (hs 0).mul (((contDiff_const.sub (hs _)).mul (contDiff_const.mul hm)).add
    ((hs _).mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))))

/-- The turn of the framing in the straightening of the zigzag is smooth in the time and the
parameter. -/
theorem contDiff_zigTurn : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigTurn z.1 z.2 := by
  have hs : ∀ a, ContDiff ℝ ∞ fun z : ℝ × ℝ => zigStep a z.1 := fun a =>
    (contDiff_zigStep a).comp contDiff_fst
  have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigParam z.2 := contDiff_zigParam.comp contDiff_snd
  have hm : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigMid (zigParam z.2) := contDiff_zigMid.comp hp
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => arcBump (4 * zigParam z.2 - 1) :=
    contDiff_arcBump.comp ((contDiff_const.mul hp).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => arcBump (4 * zigParam z.2 - 2) :=
    contDiff_arcBump.comp ((contDiff_const.mul hp).sub contDiff_const)
  exact (hs 0).mul (((contDiff_const.sub (hs _)).mul hm).add ((hs _).mul (h1.add h2)))

/-- The sideways position in the straightening of the zigzag is smooth in the time and the
parameter. -/
theorem contDiff_zigSide : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigSide z.1 z.2 := by
  have hs : ∀ a, ContDiff ℝ ∞ fun z : ℝ × ℝ => zigStep a z.1 := fun a =>
    (contDiff_zigStep a).comp contDiff_fst
  have hp : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigParam z.2 := contDiff_zigParam.comp contDiff_snd
  have hS : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothStep (1 / 3) (2 / 3) z.2 :=
    (contDiff_smoothStep _ _).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigTilt (zigParam z.2) := contDiff_zigTilt.comp hp
  have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigSlide (zigParam z.2) :=
    contDiff_zigSlide.comp hp
  exact ((contDiff_const.sub (hs 0)).mul (contDiff_const.mul (contDiff_const.sub hS))).add
    ((hs 0).mul (((contDiff_const.sub (hs _)).mul ht).add ((hs _).mul hl)))

/-- The height in the straightening of the zigzag is smooth in the time and the parameter. -/
theorem contDiff_zigLift : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigLift z.1 z.2 := by
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigStep (1 / 4) z.1 :=
    (contDiff_zigStep _).comp contDiff_fst
  have hh : ContDiff ℝ ∞ fun z : ℝ × ℝ => zigHeight (zigParam z.2) :=
    contDiff_zigHeight.comp (contDiff_zigParam.comp contDiff_snd)
  exact ((contDiff_const.sub hs).mul contDiff_snd).add (hs.mul hh)

/-- The curves of the straightening of the zigzag form a smooth family: the curve of a point is
smooth in the time and the parameter. -/
theorem contDiff_zigCurve (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => zigCurve mir c c' p z.1 z.2 := by
  refine (contDiff_const.add (contDiff_const.mul (contDiff_zigPush c c'))).prodMk
    (ContDiff.prodMk ?_ contDiff_zigLift)
  cases mir
  · simpa using contDiff_const.add contDiff_zigSide
  · simpa using contDiff_const.add (contDiff_const.sub contDiff_zigSide)

/-- The framings of the straightening of the zigzag form a smooth family. -/
theorem contDiff_zigFraming (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => zigFraming v z.1 z.2 :=
  (((contDiff_const.sub contDiff_zigTurn).mul contDiff_const).add
    (contDiff_zigTurn.mul contDiff_const)).prodMk
    (((contDiff_const.sub contDiff_zigTurn).mul contDiff_const).prodMk contDiff_const)

/-! ### The start: the straight slide -/

/-- At the time `0` the curve of the straightening of the zigzag is the vertical ribbon that
slides straight from the third strip to the first (from the first to the third when
reflected). -/
theorem zigCurve_zero (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (τ : ℝ) :
    zigCurve mir c c' p 0 τ = (p.1, p.2 / 3 + (if mir then 2 / 3 * smoothStep (1 / 3) (2 / 3) τ
      else 2 / 3 * (1 - smoothStep (1 / 3) (2 / 3) τ)), τ) := by
  have e0 : zigStep 0 0 = 0 := zigStep_of_le le_rfl
  have e1 : zigStep (1 / 4) 0 = 0 := zigStep_of_le (by norm_num)
  simp only [zigCurve, zigPush, zigSide, zigLift, e0, e1]
  cases mir
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
      ring
    · simp

/-- At the time `0` the framing of the straightening of the zigzag is the framing vector of the
point, moved into a strip. -/
theorem zigFraming_zero (v : ℝ × ℝ) (τ : ℝ) : zigFraming v 0 τ = (v.1, v.2 / 3, 0) := by
  have e0 : zigStep 0 0 = 0 := zigStep_of_le le_rfl
  simp [zigFraming, zigTurn, e0]

/-- The vertical ribbons over an object that slide straight from the third strip of the square
to the first are the ribbons along the curves of the straightening of the zigzag at the
time `0`. -/
theorem Boundary.tubeFigure_slide_rThird_lThird (P : Boundary C) (c c' : ℝ) :
    P.tubeFigure (Block.slide Block.rThird Block.lThird) = ⨆ a ∈ P.pts,
      curveFigure (zigCurve false c c' a.1 0) (zigFraming a.2.1 0) (outward a.2.2.2) a.2.2.1 := by
  rw [Boundary.tubeFigure_eq_iSup_curveFigure P (Block.contDiff_slide _ _)]
  refine iSup_congr fun a => iSup_congr fun _ => ?_
  congr 1
  · funext τ
    rw [zigCurve_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.app]
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.app]
      ring
  · funext τ
    rw [zigFraming_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.lin]
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.lin]
      ring

/-- The vertical ribbons over the dual of an object that slide straight from the first strip of
the square to the third are the ribbons along the reflected curves of the straightening of the
zigzag at the time `0`, with the opposite directions. -/
theorem Boundary.dual_tubeFigure_slide_lThird_rThird (P : Boundary C) (c c' : ℝ) :
    P.dual.tubeFigure (Block.slide Block.lThird Block.rThird) = ⨆ a ∈ P.pts,
      curveFigure (zigCurve true c c' a.1 0) (zigFraming a.2.1 0) (-outward a.2.2.2)
        a.2.2.1 := by
  rw [Boundary.tubeFigure_eq_iSup_curveFigure P.dual (Block.contDiff_slide _ _)]
  have hd : P.dual.pts = (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
      (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' P.pts := rfl
  rw [hd, iSup_image]
  refine iSup_congr fun a => iSup_congr fun _ => ?_
  have ho : outward (!a.2.2.2) = -outward a.2.2.2 := by
    cases a.2.2.2 <;> simp [outward]
  rw [ho]
  congr 1
  · funext τ
    rw [zigCurve_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.app]
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.app]
      ring
  · funext τ
    rw [zigFraming_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.lin]
    · simp [Block.slide, Block.rThird, Block.lThird, Block.rect, Block.lin]
      ring

/-! ### The end: the zigzag -/

/-- At the time `1` the curve of the straightening of the zigzag is the ribbon of the zigzag,
in the parameter changed by `zigParam`. -/
theorem zigCurve_one (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) :
    zigCurve mir c c' p 1 = zigStrand mir c c' p ∘ zigParam := by
  have e0 : zigStep 0 1 = 1 := zigStep_of_ge (by norm_num)
  have e1 : zigStep (1 / 4) 1 = 1 := zigStep_of_ge (by norm_num)
  have e2 : zigStep (1 / 2) 1 = 1 := zigStep_of_ge (by norm_num)
  have e3 : zigStep (3 / 4) 1 = 1 := zigStep_of_ge (by norm_num)
  funext τ
  simp only [zigCurve, zigStrand, zigPush, zigSide, zigLift, e0, e1, e2, e3,
    Function.comp_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- At the time `1` the framing of the straightening of the zigzag is the framing of the
zigzag, in the parameter changed by `zigParam`. -/
theorem zigFraming_one (v : ℝ × ℝ) : zigFraming v 1 = zigFrame v ∘ zigParam := by
  have e0 : zigStep 0 1 = 1 := zigStep_of_ge (by norm_num)
  have e3 : zigStep (3 / 4) 1 = 1 := zigStep_of_ge (by norm_num)
  funext τ
  simp only [zigFraming, zigFrame, zigTurn, e0, e3, Function.comp_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp

/-- The ribbon along the curve of the straightening of the zigzag at the time `1` is the ribbon
of the zigzag. -/
theorem curveFigure_zigCurve_one (mir : Bool) (c c' : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigure (zigCurve mir c c' p 1) (zigFraming v 1) σ X =
      curveFigure (zigStrand mir c c' p) (zigFrame v) σ X := by
  rw [zigCurve_one, zigFraming_one]
  exact curveFigure_comp_of_deriv_pos (contDiff_zigParam.differentiable (by simp))
    (by rw [zigParam_of_le (by norm_num), zero_div])
    (by rw [zigParam_of_ge (by norm_num)]; norm_num)
    (fun s _ => deriv_zigParam_pos s)
    ((contDiff_zigStrand mir c c' p).differentiable (by simp)) _ σ X

/-! ### The ends of the ribbons do not move -/

/-- Near the two ends of a ribbon the sideways push of the straightening of the zigzag
vanishes. -/
theorem zigPush_of_le_or_ge (c c' u : ℝ) {τ : ℝ} (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) :
    zigPush c c' u τ = 0 := by
  rcases h with h | h
  · have hr : zigParam τ ≤ 1 / 24 := by rw [zigParam_of_le (by linarith)]; linarith
    rw [zigPush, zigMid_of_le hr, arcBump_of_le (by linarith), arcBump_of_le (by linarith)]
    ring
  · have hr : 23 / 24 ≤ zigParam τ := by rw [zigParam_of_ge (by linarith)]; linarith
    rw [zigPush, zigMid_of_ge hr, arcBump_of_ge (by linarith), arcBump_of_ge (by linarith)]
    ring

/-- Near the two ends of a ribbon the framing is not turned in the straightening of the
zigzag. -/
theorem zigTurn_of_le_or_ge (u : ℝ) {τ : ℝ} (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) :
    zigTurn u τ = 0 := by
  rcases h with h | h
  · have hr : zigParam τ ≤ 1 / 24 := by rw [zigParam_of_le (by linarith)]; linarith
    rw [zigTurn, zigMid_of_le hr, arcBump_of_le (by linarith), arcBump_of_le (by linarith)]
    ring
  · have hr : 23 / 24 ≤ zigParam τ := by rw [zigParam_of_ge (by linarith)]; linarith
    rw [zigTurn, zigMid_of_ge hr, arcBump_of_ge (by linarith), arcBump_of_ge (by linarith)]
    ring

/-- Near the two ends of a ribbon the sideways position does not change in the straightening of
the zigzag. -/
theorem zigSide_of_le_or_ge (u : ℝ) {τ : ℝ} (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) :
    zigSide u τ = zigSide 0 τ := by
  have e0 : zigStep 0 0 = 0 := zigStep_of_le le_rfl
  rcases h with h | h
  · have hr : zigParam τ ≤ 1 / 24 := by rw [zigParam_of_le (by linarith)]; linarith
    rw [zigSide, zigSide, e0, zigTilt_of_le (by linarith), zigSlide_of_le (by linarith),
      smoothStep_of_le (by norm_num) (by linarith : τ ≤ 1 / 3)]
    ring
  · have hr : 23 / 24 ≤ zigParam τ := by rw [zigParam_of_ge (by linarith)]; linarith
    rw [zigSide, zigSide, e0, zigTilt_of_ge (by linarith), zigSlide_of_ge (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 3 ≤ τ)]
    ring

/-- Near the two ends of a ribbon the height is the parameter at all times of the straightening
of the zigzag. -/
theorem zigLift_of_le_or_ge (u : ℝ) {τ : ℝ} (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) :
    zigLift u τ = τ := by
  rcases h with h | h
  · have hr : zigParam τ ≤ 1 / 24 := by rw [zigParam_of_le (by linarith)]; linarith
    rw [zigLift, zigHeight_of_le (by linarith), zigParam_of_le (by linarith)]
    ring
  · have hr : 23 / 24 ≤ zigParam τ := by rw [zigParam_of_ge (by linarith)]; linarith
    rw [zigLift, zigHeight_of_ge (by linarith), zigParam_of_ge (by linarith)]
    ring

/-- Near the two ends of a ribbon the curve does not move in the straightening of the
zigzag. -/
theorem zigCurve_of_le_or_ge (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (u : ℝ) {τ : ℝ}
    (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) : zigCurve mir c c' p u τ = zigCurve mir c c' p 0 τ := by
  rw [zigCurve, zigCurve, zigPush_of_le_or_ge c c' u h, zigPush_of_le_or_ge c c' 0 h,
    zigSide_of_le_or_ge u h, zigLift_of_le_or_ge u h, zigLift_of_le_or_ge 0 h]

/-- Near the two ends of a ribbon the framing does not move in the straightening of the
zigzag. -/
theorem zigFraming_of_le_or_ge (v : ℝ × ℝ) (u : ℝ) {τ : ℝ} (h : τ ≤ 1 / 12 ∨ 11 / 12 ≤ τ) :
    zigFraming v u τ = zigFraming v 0 τ := by
  rw [zigFraming, zigFraming, zigTurn_of_le_or_ge u h, zigTurn_of_le_or_ge 0 h]

/-! ### The curves stay in the cube -/

/-- The sideways push of the straightening of the zigzag lies between `0` and the larger of the
pushes of the cap and the cup. -/
theorem zigPush_mem_Icc {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (u τ : ℝ) :
    zigPush c c' u τ ∈ Icc 0 (max c c') := by
  obtain ⟨a0, a1⟩ := zigStep_mem_Icc 0 u
  obtain ⟨b0, b1⟩ := zigStep_mem_Icc (3 / 4) u
  obtain ⟨m0, m1⟩ := zigMid_mem_Icc (zigParam τ)
  have x0 := arcBump_nonneg (4 * zigParam τ - 1)
  have x1 := arcBump_le_one (4 * zigParam τ - 1)
  have y0 := arcBump_nonneg (4 * zigParam τ - 2)
  have y1 := arcBump_le_one (4 * zigParam τ - 2)
  have hK : 0 ≤ max c c' := le_max_of_le_left hc
  have hcK : c ≤ max c c' := le_max_left _ _
  have hcK' : c' ≤ max c c' := le_max_right _ _
  have h1 : 0 ≤ c * zigMid (zigParam τ) ∧ c * zigMid (zigParam τ) ≤ max c c' :=
    ⟨mul_nonneg hc m0, by nlinarith⟩
  have h2 : 0 ≤ c' * arcBump (4 * zigParam τ - 1) + c * arcBump (4 * zigParam τ - 2) ∧
      c' * arcBump (4 * zigParam τ - 1) + c * arcBump (4 * zigParam τ - 2) ≤ max c c' := by
    refine ⟨add_nonneg (mul_nonneg hc' x0) (mul_nonneg hc y0), ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hcK') x0, mul_nonneg (sub_nonneg.2 hcK) y0,
      mul_nonneg hK (sub_nonneg.2 (arcBump_add_arcBump_le_one (zigParam τ)))]
  rw [zigPush]
  generalize c * zigMid (zigParam τ) = A at h1
  generalize c' * arcBump (4 * zigParam τ - 1) + c * arcBump (4 * zigParam τ - 2) = B at h2
  generalize max c c' = K at *
  have h3 : 0 ≤ (1 - zigStep (3 / 4) u) * A + zigStep (3 / 4) u * B ∧
      (1 - zigStep (3 / 4) u) * A + zigStep (3 / 4) u * B ≤ K :=
    ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩
  generalize (1 - zigStep (3 / 4) u) * A + zigStep (3 / 4) u * B = E at h3
  exact ⟨mul_nonneg a0 h3.1, by nlinarith [h3.1, h3.2]⟩

/-- The sideways position of the straightening of the zigzag lies between `0` and `2 / 3`. -/
theorem zigSide_mem_Icc (u τ : ℝ) : zigSide u τ ∈ Icc (0 : ℝ) (2 / 3) := by
  obtain ⟨a0, a1⟩ := zigStep_mem_Icc 0 u
  obtain ⟨b0, b1⟩ := zigStep_mem_Icc (1 / 2) u
  obtain ⟨t0, t1⟩ := zigTilt_mem_Icc (zigParam τ)
  obtain ⟨l0, l1⟩ := zigSlide_mem_Icc (zigParam τ)
  have s0 := smoothStep_nonneg (1 / 3) (2 / 3) τ
  have s1 := smoothStep_le_one (1 / 3) (2 / 3) τ
  rw [zigSide]
  have h3 : 0 ≤ (1 - zigStep (1 / 2) u) * zigTilt (zigParam τ) +
        zigStep (1 / 2) u * zigSlide (zigParam τ) ∧
      (1 - zigStep (1 / 2) u) * zigTilt (zigParam τ) +
        zigStep (1 / 2) u * zigSlide (zigParam τ) ≤ 2 / 3 :=
    ⟨by nlinarith, by nlinarith⟩
  generalize (1 - zigStep (1 / 2) u) * zigTilt (zigParam τ) +
    zigStep (1 / 2) u * zigSlide (zigParam τ) = E at h3
  exact ⟨by nlinarith [h3.1], by nlinarith [h3.2]⟩

/-- For parameters strictly between `0` and `1` the height of the straightening of the zigzag
lies strictly between `0` and `1`, at every time. -/
theorem zigLift_mem_Ioo (u : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    zigLift u τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := zigStep_mem_Icc (1 / 4) u
  obtain ⟨h0, h1⟩ := zigHeight_mem_Ioo (zigParam_mem_Ioo hτ)
  rw [zigLift]
  rcases le_total τ (zigHeight (zigParam τ)) with h | h
  · exact ⟨by nlinarith [mul_nonneg a0 (sub_nonneg.2 h), hτ.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 h)]⟩
  · exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 h)],
      by nlinarith [mul_nonneg a0 (sub_nonneg.2 h), hτ.2]⟩

/-- The curves of the straightening of the zigzag of a cap pushed by `c` and a cup pushed by
`c'`, over a point of the open square that these pushes keep in the square, stay in the open
cube for parameters strictly between `0` and `1`, at every time. -/
theorem zigCurve_mem_openCube (mir : Bool) {c c' : ℝ} {p : ℝ × ℝ} (hp : p ∈ openSquare)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hpc : p.1 + c * p.2 < 1) (hpc' : p.1 + c' * p.2 < 1) (u : ℝ)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : zigCurve mir c c' p u τ ∈ openCube := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hp
  obtain ⟨q0, q1⟩ := zigPush_mem_Icc hc hc' u τ
  obtain ⟨s0, s1⟩ := zigSide_mem_Icc u τ
  have hq : p.2 * zigPush c c' u τ < 1 - p.1 := by
    rcases le_total c c' with h | h
    · rw [max_eq_right h] at q1
      nlinarith
    · rw [max_eq_left h] at q1
      nlinarith
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, zigLift_mem_Ioo u hτ⟩
  · show 0 < p.1 + p.2 * zigPush c c' u τ
    nlinarith [mul_nonneg hy0.le q0]
  · show p.1 + p.2 * zigPush c c' u τ < 1
    linarith
  · show 0 < p.2 / 3 + (if mir then 2 / 3 - zigSide u τ else zigSide u τ)
    cases mir <;> simp <;> linarith
  · show p.2 / 3 + (if mir then 2 / 3 - zigSide u τ else zigSide u τ) < 1
    cases mir <;> simp <;> linarith

end RibbonGraphB

end
