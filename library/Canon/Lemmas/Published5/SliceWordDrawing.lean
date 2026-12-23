/-
The drawings of the elementary pieces of ribbon graphs as strands of slices.
-/
import Canon.Lemmas.Published5.SliceWordCurve
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.RibbonDiagram.Figure

/-!
# The strands of drawings

The figures of `RibbonDiagramB.figure` are made of ribbons over moving points, of arcs, and of the
legs of coupons.  Here the strands of slices that draw them are found.

## Main results

* `Published5.DrawsPiece.isSliceWord`: one elementary piece reads as a word of one letter.
* `Published5.SliceDrawing.exists_isDrawnBy_tubeFigure`: the strand of a moving point.
* `Published5.SliceDrawing.exists_isDrawnBy_arcFigure`: the two strands of an arc.
* `Published5.SliceDrawing.exists_isDrawnBy_legFigure`: the strand of a leg of a coupon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous.WordCat
open scoped ContDiff

universe v u

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A figure that consists of one elementary piece reads as a word of one letter. -/
theorem DrawsPiece.isSliceWord {F : Figure C} {s c d t : ℝ} {N : List (LevelStrand C)}
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)} {g : Gen (ribbonSig C)} (hsc : s < c)
    (hdt : d < t) (hF : IsDrawnBy F s t N K) (hN : DrawsPiece N K s c d t g) :
    IsSliceWord F s t g.dom [⟨[], g, []⟩] g.cod := by
  have h : IsSlice F s t ⟨[], g, []⟩ := ⟨[], N, [], K, c, d, hsc, hdt, by simpa using hF,
    ⟨rfl, by simp, .nil⟩, hN, ⟨rfl, by simp, .nil⟩, by simp, by simp, by simp⟩
  simpa [Slab.src, Slab.tgt] using IsSliceWord.slice h

namespace SliceDrawing

/-- The square of the number of a direction is `1`. -/
theorem outward_mul_self (d : Bool) : outward d * outward d = 1 := by
  cases d <;> norm_num [outward]

/-- The third coordinate of the velocity of a curve is the velocity of its height. -/
theorem deriv_height {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (s : ℝ) :
    (deriv γ s).2.2 = deriv (fun s => (γ s).2.2) s :=
  (hasFDerivAt_snd.comp_hasDerivAt s
    (hasFDerivAt_snd.comp_hasDerivAt s (hγ s).hasDerivAt)).deriv.symm

/-- A point that moves along a smooth path, with its framing towards the viewer, draws a strand. -/
theorem exists_isDrawnBy_tubeFigure (a : C × Bool) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hlin : ∀ t, ∃ b > (0 : ℝ), (P t).lin (1, 0) = (b, 0)) :
    ∃ p : ℝ → ℝ × ℝ, (∀ h ∈ Icc (0 : ℝ) 1, p h = (P h).app (1 / 2, 1 / 2)) ∧
      ∀ s t : ℝ, IsDrawnBy ((RibbonDiagramB.point a).tubeFigure P) s t [⟨0, 1, p, ⟨a⟩⟩] ∅ := by
  have hγ : ContDiff ℝ ∞ fun t : ℝ =>
      (((P t).app (1 / 2, 1 / 2)).1, ((P t).app (1 / 2, 1 / 2)).2, t) :=
    (Block.contDiff_tube hP).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun t : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), t))
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_curveFigureOn (C := C)
    (ν := fun t => (((P t).lin (1, 0)).1, ((P t).lin (1, 0)).2, 0)) (α := 0) (β := 1) (lo := 0)
    (hi := 1) (σ := outward a.2) hγ.continuous.continuousOn (fun _ _ _ _ h => h) (image_id _)
    (fun t => by
      obtain ⟨b, hb, h⟩ := hlin t
      exact ⟨b, hb, by rw [h]⟩) (by cases a.2 <;> simp [outward]) ⟨a⟩ fun s _ _ => by
      rw [deriv_height (hγ.differentiable (by simp)), deriv_id'', mul_one, outward_mul_self]
      exact one_pos
  refine ⟨p, fun h hh => hp h hh, fun s t => ?_⟩
  rw [Boundary.tubeFigure_eq_iSup_curveFigure _ hP]
  simp only [RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left]
  exact hp' s t

/-- The front half of the square for `true`, and its back half for `false`. -/
noncomputable def half (d : Bool) : Block := if d then Block.front else Block.back

/-- The middle of the square, moved from left to right along the path of a crossing. -/
theorem cross_right (d : Bool) (t : ℝ) :
    (Block.cross (half d) Block.lHalf Block.rHalf t).app (1 / 2, 1 / 2) =
      (1 / 2 + outward d * (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4,
        1 / 4 + smoothStep (4 / 9) (5 / 9) t / 2) := by
  cases d <;> ext <;> simp [Block.cross, Block.slide3, Block.comp, Block.front, Block.back,
    Block.lHalf, Block.rHalf, Block.rect, Block.app, Block.lin, half, outward] <;> ring

/-- The middle of the square, moved from right to left along the path of a crossing. -/
theorem cross_left (d : Bool) (t : ℝ) :
    (Block.cross (half d) Block.rHalf Block.lHalf t).app (1 / 2, 1 / 2) =
      (1 / 2 + outward d * (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4,
        3 / 4 - smoothStep (4 / 9) (5 / 9) t / 2) := by
  cases d <;> ext <;> simp [Block.cross, Block.slide3, Block.comp, Block.front, Block.back,
    Block.lHalf, Block.rHalf, Block.rect, Block.app, Block.lin, half, outward] <;> ring

/-- The path of a crossing keeps the first coordinate direction. -/
theorem cross_lin (d : Bool) {m m' : Block} (hm : m = Block.lHalf ∧ m' = Block.rHalf ∨
    m = Block.rHalf ∧ m' = Block.lHalf) (t : ℝ) :
    ∃ b > (0 : ℝ), (Block.cross (half d) m m' t).lin (1, 0) = (b, 0) := by
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) t
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) t
  refine ⟨1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2, by linarith, ?_⟩
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases d <;> ext <;>
    simp [Block.cross, Block.slide3, Block.comp, Block.front, Block.back,
    Block.lHalf, Block.rHalf, Block.rect, Block.lin, half] <;> ring

/-- The smooth step in the middle of a crossing is less than `1 / 2` below the middle. -/
theorem step_lt_half {t : ℝ} (h : t < 1 / 2) : smoothStep (4 / 9) (5 / 9) t < 1 / 2 := by
  rcases le_or_gt t (4 / 9) with h1 | h1
  · rw [smoothStep_of_le (by norm_num) h1]
    norm_num
  · rw [← smoothStep_half (a := 4 / 9) (b := 5 / 9) (by norm_num) (by norm_num)]
    exact strictMonoOn_smoothStep (by norm_num) ⟨h1.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ h

/-- The smooth step in the middle of a crossing is greater than `1 / 2` above the middle. -/
theorem half_lt_step {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < smoothStep (4 / 9) (5 / 9) t := by
  have h1 := smoothStep_one_sub (a := 4 / 9) (b := 5 / 9) (by norm_num) t
  have h2 := step_lt_half (t := 1 - t) (by linarith)
  norm_num at h1
  linarith

/-- The height profile of an arc increases to the middle and decreases after it. -/
theorem image_arcHeight : arcHeight '' Icc 0 (1 / 2) = Icc 0 (1 / 2) ∧
    arcHeight '' Icc (1 / 2) 1 = Icc 0 (1 / 2) := by
  have h0 : arcHeight 0 = 0 := arcHeight_of_le (by norm_num)
  have h1 : arcHeight 1 = 0 := by rw [arcHeight_of_ge (by norm_num), sub_self]
  constructor
  · rw [contDiff_arcHeight.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
      (StrictMonoOn.monotoneOn fun s _ s' hs' h => arcHeight_lt h hs'.2), h0, arcHeight_half]
  · rw [contDiff_arcHeight.continuous.continuousOn.image_Icc_of_antitoneOn (by norm_num)
      (StrictAntiOn.antitoneOn fun s hs s' _ h => by
        rw [← arcHeight_one_sub s, ← arcHeight_one_sub s']
        exact arcHeight_lt (by linarith) (by linarith [hs.1])), h1, arcHeight_half]

/-- An arc in the plane of the drawing is drawn by its two halves. -/
theorem exists_isDrawnBy_arcFigure (top : Bool) (X : C) {lo hi : ℝ}
    (hlo : lo = if top then 1 / 2 else 0) (hhi : hi = if top then 1 else 1 / 2) :
    ∃ p q : ℝ → ℝ × ℝ, p (1 / 2) = q (1 / 2) ∧
      (∀ h ∈ Icc lo hi, h ≠ 1 / 2 → (p h).2 < (q h).2) ∧
      ∀ s t : ℝ, IsDrawnBy (arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-1) X) s t
        [⟨lo, hi, p, ⟨(X, top)⟩⟩, ⟨lo, hi, q, ⟨(X, !top)⟩⟩] ∅ := by
  have himg : ∀ J : Set ℝ, arcHeight '' J = Icc 0 (1 / 2) →
      (fun s => (arc top 0 (1 / 2, 1 / 2) s).2.2) '' J = Icc lo hi := by
    intro J hJ
    have h1 : (fun s => (arc top 0 (1 / 2, 1 / 2) s).2.2) '' J =
        (fun h => level top - outward top * h) '' (arcHeight '' J) :=
      (image_image (fun h => level top - outward top * h) arcHeight J).symm
    rw [h1, hJ, hlo, hhi]
    cases top
    · norm_num [level, outward]
    · norm_num [level, outward]
  have hheight : ∀ s, (deriv (arc top 0 (1 / 2, 1 / 2)) s).2.2 =
      -(outward top * deriv arcHeight s) := fun s => by
    rw [deriv_height ((contDiff_arc top 0 (1 / 2, 1 / 2)).differentiable (by simp))]
    have h1 := (contDiff_arcHeight.differentiable (by simp)) s
    exact ((h1.hasDerivAt.const_mul (outward top)).const_sub (level top)).deriv
  have hν : ∀ s, ∃ b > (0 : ℝ), arcFraming (1, 0) s = (b, 0, 0) := fun s =>
    ⟨1, one_pos, by simp [arcFraming]⟩
  have hne : ∀ s, (arc top 0 (1 / 2, 1 / 2) s).2.2 ∈ Ioo lo hi → s ≠ 1 / 2 := by
    rintro s hs rfl
    rw [hlo, hhi] at hs
    cases top <;> norm_num [arc, arcHeight_half, level, outward] at hs
  have hinj : ∀ J : Set ℝ, InjOn arcHeight J →
      InjOn (fun s => (arc top 0 (1 / 2, 1 / 2) s).2.2) J := by
    intro J hJ s hs s' hs' h
    refine hJ hs hs' ?_
    cases top <;> simpa [arc, level, outward] using h
  have hmono : InjOn arcHeight (Icc 0 (1 / 2)) :=
    (StrictMonoOn.injOn fun s _ s' hs' h => arcHeight_lt h hs'.2)
  have hanti : InjOn arcHeight (Icc (1 / 2) 1) := StrictAntiOn.injOn fun s hs s' _ h => by
    rw [← arcHeight_one_sub s, ← arcHeight_one_sub s']
    exact arcHeight_lt (by linarith) (by linarith [hs.1])
  have hγ := (contDiff_arc top 0 (1 / 2, 1 / 2)).continuous
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_curveFigureOn (C := C) (σ := -1) hγ.continuousOn
    (hinj _ hmono) (himg _ image_arcHeight.1) hν (by norm_num) ⟨(X, top)⟩ fun s hs h => by
      have h1 := deriv_arcHeight_pos (lt_of_le_of_ne hs.2 (hne s h))
      rw [hheight]
      linear_combination h1 - deriv arcHeight s * outward_mul_self top
  obtain ⟨q, hq, hq'⟩ := exists_isDrawnBy_curveFigureOn (C := C) (σ := -1) hγ.continuousOn
    (hinj _ hanti) (himg _ image_arcHeight.2) hν (by norm_num) ⟨(X, !top)⟩ fun s hs h => by
      have h1 := deriv_arcHeight_neg (lt_of_le_of_ne hs.1 (hne s h).symm)
      have h2 : outward (!top) = -outward top := by cases top <;> norm_num [outward]
      rw [hheight]
      change 0 < outward (!top) * _
      rw [h2]
      linear_combination h1 + deriv arcHeight s * outward_mul_self top
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hmid : (arc top 0 (1 / 2, 1 / 2) (1 / 2)).2.2 = 1 / 2 := by
    cases top <;> norm_num [arc, arcHeight_half, level, outward]
  refine ⟨p, q, ?_, fun h hh hne' => ?_, fun s t => ?_⟩
  · rw [← hmid, hp _ (by norm_num), hq _ (by norm_num)]
  · obtain ⟨s, hs, rfl⟩ := (himg _ image_arcHeight.1).symm ▸ hh
    obtain ⟨s', hs', hss'⟩ := (himg _ image_arcHeight.2).symm ▸ hh
    have h1 := hp s hs
    have h2 := hq s' hs'
    simp only at hss' hne'
    rw [hss'] at h2
    simp only [h1, h2]
    have h3 : s < 1 / 2 := lt_of_le_of_ne hs.2 fun h => hne' (by rw [h, hmid])
    have h4 : 1 / 2 < s' := lt_of_le_of_ne hs'.1 fun h => hne' (by rw [← hss', ← h, hmid])
    simp only [arc]
    linarith [smoothStep_third_lt_half h3, half_lt_smoothStep_third h4]
  · rw [arcFigure_eq_curveFigure, curveFigure, hunion, curveFigureOn_union]
    simpa using (hp' s t).sup (hq' s t)

/-- A leg of a coupon is drawn by one strand. -/
theorem exists_isDrawnBy_legFigure (top : Bool) {m : Block} {y lo hi : ℝ}
    (hy : (m.app (1 / 2, 1 / 2)).2 = y) (hlo : lo = if top then 2 / 3 else 0)
    (hhi : hi = lo + 1 / 3) (a : C × Bool) :
    ∃ p : ℝ → ℝ × ℝ,
      (∀ h ∈ Icc lo hi, p h = (1 / 2, (RibbonDiagramB.leg top y (3 * (h - lo))).2.1)) ∧
      ∀ s t : ℝ, IsDrawnBy (RibbonDiagramB.legFigure top m a) s t [⟨lo, hi, p, ⟨a⟩⟩] ∅ := by
  subst hy
  have hγ : ContDiff ℝ ∞ (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2) := by
    unfold RibbonDiagramB.leg
    cases top
    · exact contDiff_const.prodMk ((contDiff_const.add ((contDiff_smoothStep _ _).mul
        contDiff_const)).prodMk (contDiff_const.add (contDiff_id.div_const _)))
    · exact contDiff_const.prodMk ((contDiff_const.add ((contDiff_const.sub
        (contDiff_smoothStep _ _)).mul contDiff_const)).prodMk
          (contDiff_const.add (contDiff_id.div_const _)))
  have hh : ∀ s, (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2 s).2.2 = lo + s / 3 := by
    simp only [RibbonDiagramB.leg, hlo, implies_true]
  have himg : (fun s => (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2 s).2.2) '' Icc 0 1 =
      Icc lo hi := by
    have h1 : (fun s => (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2 s).2.2) =
        fun s => 1 / 3 * s + lo := by
      funext s
      rw [hh]
      ring
    rw [h1, image_affine_Icc' (by norm_num), hhi]
    norm_num [add_comm]
  obtain ⟨p, hp, hp'⟩ := exists_isDrawnBy_curveFigureOn (C := C) (ν := fun _ => (1, 0, 0))
    (σ := outward a.2) hγ.continuous.continuousOn
    (fun s _ s' _ h => by simpa [RibbonDiagramB.leg] using h) himg (fun _ => ⟨1, one_pos, rfl⟩)
    (by cases a.2 <;> simp [outward]) ⟨a⟩ fun s _ _ => by
      have h1 : HasDerivAt (fun s => (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2 s).2.2)
          (1 / 3) s := ((hasDerivAt_id s).div_const 3).const_add _
      rw [deriv_height (hγ.differentiable (by simp)), h1.deriv, ← mul_assoc, outward_mul_self]
      norm_num
  refine ⟨p, fun h hmem => ?_, hp'⟩
  have h1 := hp (3 * (h - lo)) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [hh, show lo + 3 * (h - lo) / 3 = h by ring] at h1
  exact h1

end SliceDrawing

end Published5
