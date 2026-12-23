/-
The figure of the zigzag of a cap and a cup over an object of the category of ribbon diagrams
over the square, ribbon by ribbon (Cooke, Excision of skein categories and factorisation
homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ZigzagCurves
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The figure of a zigzag

The zigzag of a cap and a cup over an object, in standard position, is a stack of two
juxtapositions: arcs beside vertical ribbons below vertical ribbons beside arcs. This file shows
that its figure is the union, over the points of the object, of the figures of the ribbons
along the curves `RibbonGraphB.zigStrand`: each of these curves is cut at the parameters `1 / 4`,
`1 / 2` and `3 / 4` into a vertical segment, an arc of the cup, an arc of the cap and a second
vertical segment.

## Main results

* `RibbonGraphB.curveFigure_map_tube_map_squeeze`,
  `RibbonGraphB.curveFigure_map_tube_map_squeeze_rev`: a ribbon along a curve, moved by a block
  and retracted to a half of the cube, is a piece of the ribbon along a curve that agrees with
  the moved curve on a parameter interval.
* `RibbonGraphB.Boundary.zigzagFigure_eq`, `RibbonGraphB.Boundary.zigzagFigure_mirror_eq`: the
  figures of the two zigzags over an object.
* `RibbonGraphB.Boundary.zigzagFigure_mirror_lower`,
  `RibbonGraphB.Boundary.zigzagFigure_mirror_upper`: the figures of the two layers of the
  reflected zigzag.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-! ### Unions and pieces -/

/-- The image of a union of figures over a set of indices under a map of space is the union of
the images. -/
theorem Figure.map_biSup {ι : Type*} (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (s : Set ι)
    (T : ι → Figure C) : Figure.map h (⨆ i ∈ s, T i) = ⨆ i ∈ s, Figure.map h (T i) := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [Figure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- A ribbon along a curve `γ`, moved by a block and retracted to a half of the cube, is the
piece over `[a, b]` of the ribbon along a curve `Z` framed by `N`, when `Z` and `N` on `[a, b]`,
run over the unit interval at constant speed, are the moved curve and the moved framing. -/
theorem curveFigure_map_tube_map_squeeze (m : Block) (top : Bool) {γ ν Z N : ℝ → ℝ × ℝ × ℝ}
    (hγ : Differentiable ℝ γ) (hZ : Differentiable ℝ Z) {a b : ℝ} (hab : a < b)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Z (a + (b - a) * s) = squeeze top (Block.tube (fun _ => m) (γ s)))
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, N (a + (b - a) * s) =
      ((m.lin ((ν s).1, (ν s).2.1)).1, (m.lin ((ν s).1, (ν s).2.1)).2, (ν s).2.2 / 2))
    (σ : ℝ) (X : C) :
    ((curveFigure γ ν σ X).map (Block.tube fun _ => m)).map (squeeze top) =
      curveFigureOn (Icc a b) Z N σ X := by
  have hT : Differentiable ℝ (Block.tube (fun _ => m) ∘ γ) :=
    ((Block.contDiff_tube_const m).differentiable (by simp)).comp hγ
  have hS : Differentiable ℝ (squeeze top ∘ (Block.tube (fun _ => m) ∘ γ)) :=
    ((contDiff_squeeze top).differentiable (by simp)).comp hT
  have hZ' : Differentiable ℝ fun s => Z (a + (b - a) * s) := hZ.comp (by fun_prop)
  rw [curveFigure, curveFigureOn_map_tube_const m hγ, curveFigureOn_map_squeeze top hT,
    ← curveFigure_comp_affine hab Z N σ X, curveFigure]
  exact (curveFigureOn_congr zero_lt_one hZ' hS (fun s hs => h s hs) (fun s hs => hN s hs)
    σ X).symm

/-- A ribbon along a curve `γ`, moved by a block and retracted to a half of the cube, is the
piece over `[a, b]` of the ribbon with the opposite direction along a curve `Z` framed by `N`,
when `Z` and `N` on `[a, b]`, run backwards over the unit interval at constant speed, are the
moved curve and the moved framing. -/
theorem curveFigure_map_tube_map_squeeze_rev (m : Block) (top : Bool)
    {γ ν Z N : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (hZ : Differentiable ℝ Z) {a b : ℝ}
    (hab : a < b)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, Z (b - (b - a) * s) = squeeze top (Block.tube (fun _ => m) (γ s)))
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, N (b - (b - a) * s) =
      ((m.lin ((ν s).1, (ν s).2.1)).1, (m.lin ((ν s).1, (ν s).2.1)).2, (ν s).2.2 / 2))
    (σ : ℝ) (X : C) :
    ((curveFigure γ ν σ X).map (Block.tube fun _ => m)).map (squeeze top) =
      curveFigureOn (Icc a b) Z N (-σ) X := by
  have hT : Differentiable ℝ (Block.tube (fun _ => m) ∘ γ) :=
    ((Block.contDiff_tube_const m).differentiable (by simp)).comp hγ
  have hS : Differentiable ℝ (squeeze top ∘ (Block.tube (fun _ => m) ∘ γ)) :=
    ((contDiff_squeeze top).differentiable (by simp)).comp hT
  have hZ' : Differentiable ℝ fun s => Z (b - (b - a) * s) := hZ.comp (by fun_prop)
  rw [curveFigure, curveFigureOn_map_tube_const m hγ, curveFigureOn_map_squeeze top hT,
    ← curveFigure_comp_affine_rev hab Z N σ X, curveFigure]
  exact (curveFigureOn_congr zero_lt_one hZ' hS (fun s hs => h s hs) (fun s hs => hN s hs)
    σ X).symm


/-! ### The profiles of the zigzag on its four pieces -/

/-- The smooth step between `1 / 3` and `2 / 3` vanishes up to `0`. -/
private theorem step_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep (1 / 3) (2 / 3) x = 0 :=
  smoothStep_of_le (by norm_num) (by linarith)

/-- The smooth step between `1 / 3` and `2 / 3` is `1` from `1` on. -/
private theorem step_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep (1 / 3) (2 / 3) x = 1 :=
  smoothStep_of_ge (by norm_num) (by linarith)

/-- The profile of the middle of an arc vanishes up to `0`. -/
private theorem bump_of_nonpos {x : ℝ} (h : x ≤ 0) : arcBump x = 0 :=
  arcBump_of_le (by linarith)

/-- The profile of the middle of an arc vanishes from `1` on. -/
private theorem bump_of_one_le {x : ℝ} (h : 1 ≤ x) : arcBump x = 0 :=
  arcBump_of_ge (by linarith)

/-- The profile of the middle of an arc is symmetric about the parameter `1 / 2`. -/
private theorem bump_one_sub (s : ℝ) : arcBump (1 - s) = arcBump s := by
  have h1 := smoothStep_one_sub (a := 2 / 3) (b := 5 / 6) (by norm_num) s
  have h2 := smoothStep_one_sub (a := 1 / 6) (b := 1 / 3) (by norm_num) s
  norm_num at h1 h2
  rw [arcBump, arcBump, h1, h2]
  ring

/-- The curve of a ribbon of the zigzag is differentiable. -/
private theorem differentiable_zigStrand (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) :
    Differentiable ℝ (zigStrand mir c c' p) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 2 := by fun_prop
  have hb1 : ContDiff ℝ ∞ fun r : ℝ => arcBump (4 * r - 1) := contDiff_arcBump.comp h1
  have hb2 : ContDiff ℝ ∞ fun r : ℝ => arcBump (4 * r - 2) := contDiff_arcBump.comp h2
  have hs1 : ContDiff ℝ ∞ fun r : ℝ => smoothStep (1 / 3) (2 / 3) (4 * r - 1) :=
    (contDiff_smoothStep _ _).comp h1
  have hs2 : ContDiff ℝ ∞ fun r : ℝ => smoothStep (1 / 3) (2 / 3) (4 * r - 2) :=
    (contDiff_smoothStep _ _).comp h2
  have hslide : ContDiff ℝ ∞ zigSlide := ((contDiff_const.sub hs1).sub hs2).div_const 3
  have hheight : ContDiff ℝ ∞ zigHeight :=
    ((contDiff_const.mul contDiff_id).sub (((contDiff_const.mul contDiff_id).sub
      contDiff_const).mul hs1)).add (((contDiff_const.mul contDiff_id).sub
      contDiff_const).mul hs2)
  have hc : ContDiff ℝ ∞ (zigStrand mir c c' p) := by
    refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ hheight)
    · exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul hb1).add
        (contDiff_const.mul hb2)))
    · cases mir
      · exact contDiff_const.add hslide
      · exact contDiff_const.add (contDiff_const.sub hslide)
  exact hc.differentiable (by simp)

/-- The first vertical piece of a ribbon of the zigzag. -/
private theorem zigStrand_first (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand false c c' p (0 + (1 / 4 - 0) * s) =
      squeeze false (Block.tube (fun _ => Block.rThird) (p.1, p.2, s)) := by
  have e1 : 4 * (0 + (1 / 4 - 0) * s) - 1 = s - 1 := by ring
  have e2 : 4 * (0 + (1 / 4 - 0) * s) - 2 = s - 2 := by ring
  have h1 : s - 1 ≤ 0 := by linarith [hs.2]
  have h2 : s - 2 ≤ 0 := by linarith [hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_nonpos h1, step_of_nonpos h2,
    bump_of_nonpos h1, bump_of_nonpos h2, squeeze, Block.tube, Block.rThird, Block.app_rect,
    level]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp
    ring

/-- The piece in the cup of a ribbon of the zigzag, run against the arc. -/
private theorem zigStrand_cup (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand false c c' p (1 / 2 - (1 / 2 - 1 / 4) * s) =
      squeeze true (Block.tube (fun _ => Block.rTwoThirds) (arc false c' p s)) := by
  have e1 : 4 * (1 / 2 - (1 / 2 - 1 / 4) * s) - 1 = 1 - s := by ring
  have e2 : 4 * (1 / 2 - (1 / 2 - 1 / 4) * s) - 2 = -s := by ring
  have h2 : -s ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_nonpos h2, bump_of_nonpos h2,
    smoothStep_third_one_sub, bump_one_sub, squeeze, Block.tube, Block.rTwoThirds,
    Block.app_rect, level, outward, arc, arcHeight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The piece in the cap of a ribbon of the zigzag, run against the arc. -/
private theorem zigStrand_cap (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand false c c' p (3 / 4 - (3 / 4 - 1 / 2) * s) =
      squeeze false (Block.tube (fun _ => Block.lTwoThirds) (arc true c p s)) := by
  have e1 : 4 * (3 / 4 - (3 / 4 - 1 / 2) * s) - 1 = 2 - s := by ring
  have e2 : 4 * (3 / 4 - (3 / 4 - 1 / 2) * s) - 2 = 1 - s := by ring
  have h1 : 1 ≤ 2 - s := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_one_le h1, bump_of_one_le h1,
    smoothStep_third_one_sub, bump_one_sub, squeeze, Block.tube, Block.lTwoThirds,
    Block.app_rect, level, outward, arc, arcHeight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The second vertical piece of a ribbon of the zigzag. -/
private theorem zigStrand_last (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand false c c' p (3 / 4 + (1 - 3 / 4) * s) =
      squeeze true (Block.tube (fun _ => Block.lThird) (p.1, p.2, s)) := by
  have e1 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 1 = 2 + s := by ring
  have e2 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 2 = 1 + s := by ring
  have h1 : 1 ≤ 2 + s := by linarith [hs.1, hs.2]
  have h2 : 1 ≤ 1 + s := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_one_le h1, bump_of_one_le h1,
    step_of_one_le h2, bump_of_one_le h2, squeeze, Block.tube, Block.lThird, Block.app_rect,
    level]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The first vertical piece of a ribbon of the reflected zigzag. -/
private theorem zigStrand_mirror_first (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand true c c' p (0 + (1 / 4 - 0) * s) =
      squeeze false (Block.tube (fun _ => Block.lThird) (p.1, p.2, s)) := by
  have e1 : 4 * (0 + (1 / 4 - 0) * s) - 1 = s - 1 := by ring
  have e2 : 4 * (0 + (1 / 4 - 0) * s) - 2 = s - 2 := by ring
  have h1 : s - 1 ≤ 0 := by linarith [hs.1, hs.2]
  have h2 : s - 2 ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_nonpos h1, bump_of_nonpos h1,
    step_of_nonpos h2, bump_of_nonpos h2, squeeze, Block.tube, Block.lThird, Block.app_rect,
    level]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The piece in the cup of a ribbon of the reflected zigzag, run along the arc. -/
private theorem zigStrand_mirror_cup (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand true c c' p (1 / 4 + (1 / 2 - 1 / 4) * s) =
      squeeze true (Block.tube (fun _ => Block.lTwoThirds) (arc false c' p s)) := by
  have e1 : 4 * (1 / 4 + (1 / 2 - 1 / 4) * s) - 1 = s := by ring
  have e2 : 4 * (1 / 4 + (1 / 2 - 1 / 4) * s) - 2 = s - 1 := by ring
  have h2 : s - 1 ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_nonpos h2, bump_of_nonpos h2,
    squeeze, Block.tube, Block.lTwoThirds, Block.app_rect, level, outward, arc, arcHeight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The piece in the cap of a ribbon of the reflected zigzag, run along the arc. -/
private theorem zigStrand_mirror_cap (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand true c c' p (1 / 2 + (3 / 4 - 1 / 2) * s) =
      squeeze false (Block.tube (fun _ => Block.rTwoThirds) (arc true c p s)) := by
  have e1 : 4 * (1 / 2 + (3 / 4 - 1 / 2) * s) - 1 = 1 + s := by ring
  have e2 : 4 * (1 / 2 + (3 / 4 - 1 / 2) * s) - 2 = s := by ring
  have h1 : 1 ≤ 1 + s := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_one_le h1, bump_of_one_le h1,
    squeeze, Block.tube, Block.rTwoThirds, Block.app_rect, level, outward, arc, arcHeight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The second vertical piece of a ribbon of the reflected zigzag. -/
private theorem zigStrand_mirror_last (c c' : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigStrand true c c' p (3 / 4 + (1 - 3 / 4) * s) =
      squeeze true (Block.tube (fun _ => Block.rThird) (p.1, p.2, s)) := by
  have e1 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 1 = 2 + s := by ring
  have e2 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 2 = 1 + s := by ring
  have h1 : 1 ≤ 2 + s := by linarith [hs.1, hs.2]
  have h2 : 1 ≤ 1 + s := by linarith [hs.1, hs.2]
  simp only [zigStrand, zigSlide, zigHeight, e1, e2, step_of_one_le h1, bump_of_one_le h1,
    step_of_one_le h2, bump_of_one_le h2, squeeze, Block.tube, Block.rThird, Block.app_rect,
    level]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The framing of a ribbon of the zigzag on its first vertical piece. -/
private theorem zigFrame_first (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (0 + (1 / 4 - 0) * s) =
      (((Block.rect a 1 b (1 / 3)).lin (v.1, v.2)).1,
        ((Block.rect a 1 b (1 / 3)).lin (v.1, v.2)).2, (0 : ℝ) / 2) := by
  have e1 : 4 * (0 + (1 / 4 - 0) * s) - 1 = s - 1 := by ring
  have e2 : 4 * (0 + (1 / 4 - 0) * s) - 2 = s - 2 := by ring
  have h1 : s - 1 ≤ 0 := by linarith [hs.1, hs.2]
  have h2 : s - 2 ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_nonpos h1, bump_of_nonpos h2, Block.lin_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-- The framing of a ribbon of the zigzag on its second vertical piece. -/
private theorem zigFrame_last (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (3 / 4 + (1 - 3 / 4) * s) =
      (((Block.rect a 1 b (1 / 3)).lin (v.1, v.2)).1,
        ((Block.rect a 1 b (1 / 3)).lin (v.1, v.2)).2, (0 : ℝ) / 2) := by
  have e1 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 1 = 2 + s := by ring
  have e2 : 4 * (3 / 4 + (1 - 3 / 4) * s) - 2 = 1 + s := by ring
  have h1 : 1 ≤ 2 + s := by linarith [hs.1, hs.2]
  have h2 : 1 ≤ 1 + s := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_one_le h1, bump_of_one_le h2, Block.lin_rect]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-- The framing of a ribbon of the zigzag on its second piece, run backwards. -/
private theorem zigFrame_second_rev (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (1 / 2 - (1 / 2 - 1 / 4) * s) =
      (((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).1,
        ((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).2,
        (arcFraming v s).2.2 / 2) := by
  have e1 : 4 * (1 / 2 - (1 / 2 - 1 / 4) * s) - 1 = 1 - s := by ring
  have e2 : 4 * (1 / 2 - (1 / 2 - 1 / 4) * s) - 2 = -s := by ring
  have h2 : -s ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_nonpos h2, bump_one_sub, Block.lin_rect, arcFraming]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-- The framing of a ribbon of the zigzag on its third piece, run backwards. -/
private theorem zigFrame_third_rev (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (3 / 4 - (3 / 4 - 1 / 2) * s) =
      (((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).1,
        ((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).2,
        (arcFraming v s).2.2 / 2) := by
  have e1 : 4 * (3 / 4 - (3 / 4 - 1 / 2) * s) - 1 = 2 - s := by ring
  have e2 : 4 * (3 / 4 - (3 / 4 - 1 / 2) * s) - 2 = 1 - s := by ring
  have h1 : 1 ≤ 2 - s := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_one_le h1, bump_one_sub, Block.lin_rect, arcFraming]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-- The framing of a ribbon of the zigzag on its second piece. -/
private theorem zigFrame_second (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (1 / 4 + (1 / 2 - 1 / 4) * s) =
      (((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).1,
        ((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).2,
        (arcFraming v s).2.2 / 2) := by
  have e1 : 4 * (1 / 4 + (1 / 2 - 1 / 4) * s) - 1 = s := by ring
  have e2 : 4 * (1 / 4 + (1 / 2 - 1 / 4) * s) - 2 = s - 1 := by ring
  have h2 : s - 1 ≤ 0 := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_nonpos h2, Block.lin_rect, arcFraming]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-- The framing of a ribbon of the zigzag on its third piece. -/
private theorem zigFrame_third (a b : ℝ) (v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zigFrame v (1 / 2 + (3 / 4 - 1 / 2) * s) =
      (((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).1,
        ((Block.rect a 1 b (2 / 3)).lin ((arcFraming v s).1, (arcFraming v s).2.1)).2,
        (arcFraming v s).2.2 / 2) := by
  have e1 : 4 * (1 / 2 + (3 / 4 - 1 / 2) * s) - 1 = 1 + s := by ring
  have e2 : 4 * (1 / 2 + (3 / 4 - 1 / 2) * s) - 2 = s := by ring
  have h1 : 1 ≤ 1 + s := by linarith [hs.1, hs.2]
  simp only [zigFrame, e1, e2, bump_of_one_le h1, Block.lin_rect, arcFraming]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
    ring
  · simp

/-! ### The figures of the two zigzags -/

/-- The unit interval is cut at the parameters `1 / 4`, `1 / 2` and `3 / 4`. -/
private theorem Icc_zero_one_eq_quarters :
    Icc (0 : ℝ) 1 = Icc 0 (1 / 4) ∪ Icc (1 / 4) (1 / 2) ∪ Icc (1 / 2) (3 / 4) ∪ Icc (3 / 4) 1 := by
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- A vertical line is a differentiable curve. -/
private theorem differentiable_line (p : ℝ × ℝ) :
    Differentiable ℝ fun τ : ℝ => ((p.1, p.2, τ) : ℝ × ℝ × ℝ) := by
  fun_prop

/-- The figure of vertical ribbons over the dual of an object is the union of the figures of
the vertical segments over the points of the object, with the opposite directions. -/
theorem Boundary.cylinder_dual_eq_iSup_curveFigure (P : Boundary C) :
    P.dual.cylinder = ⨆ a ∈ P.pts,
      curveFigure (fun τ => (a.1.1, a.1.2, τ)) (fun _ => (a.2.1.1, a.2.1.2, 0))
        (-outward a.2.2.2) a.2.2.1 := by
  have ho : ∀ d : Bool, outward (!d) = -outward d := fun d => by cases d <;> simp [outward]
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  show ⨆ a ∈ (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' P.pts,
    _ = _
  rw [iSup_image]
  simp only [ho]

/-- **The figure of the zigzag of a cap and a cup over an object.** Below, the arcs over the
object with their ends on the top, pushed by `c`, in the strip `y < 2 / 3`, beside the vertical
ribbons over the object in the strip `2 / 3 < y`; above, the vertical ribbons in the strip
`y < 1 / 3` beside the arcs with their ends on the bottom, pushed by `c'`, in the strip
`1 / 3 < y`. The figure of this stack is the union, over the points of the object, of the
figures of the ribbons along the curves `zigStrand false c c'`, framed by `zigFrame` and
directed upwards at their ends exactly when the direction of the point is `+`. -/
theorem Boundary.zigzagFigure_eq (P : Boundary C) (c c' : ℝ) :
    ((P.arcsFigure true c).map (Block.tube fun _ => Block.lTwoThirds) ⊔
          P.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze false) ⊔
        (P.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
          (P.arcsFigure false c').map (Block.tube fun _ => Block.rTwoThirds)).map (squeeze true) =
      ⨆ a ∈ P.pts,
        curveFigure (zigStrand false c c' a.1) (zigFrame a.2.1) (outward a.2.2.2) a.2.2.1 := by
  have hZ := fun p : ℝ × ℝ => differentiable_zigStrand false c c' p
  have h1 : (P.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze false) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc 0 (1 / 4)) (zigStrand false c c' a.1) (zigFrame a.2.1)
        (outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.cylinder_eq_iSup_curveFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.rThird false
      (differentiable_line a.1) (hZ a.1) (by norm_num) (fun s hs => zigStrand_first c c' a.1 hs)
      (fun s hs => zigFrame_first _ _ a.2.1 hs) _ _
  have h2 : ((P.arcsFigure false c').map (Block.tube fun _ => Block.rTwoThirds)).map
      (squeeze true) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (1 / 4) (1 / 2)) (zigStrand false c c' a.1)
        (zigFrame a.2.1) (outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.arcsFigure, Figure.map_biSup, Figure.map_biSup]
    refine biSup_congr fun a _ => ?_
    have h := curveFigure_map_tube_map_squeeze_rev Block.rTwoThirds true
      ((contDiff_arc false c' a.1).differentiable (by simp)) (hZ a.1) (a := 1 / 4) (b := 1 / 2)
      (by norm_num) (fun s hs => zigStrand_cup c c' a.1 hs)
      (fun s hs => zigFrame_second_rev _ _ a.2.1 hs) (-outward a.2.2.2) a.2.2.1
    rw [neg_neg] at h
    exact h
  have h3 : ((P.arcsFigure true c).map (Block.tube fun _ => Block.lTwoThirds)).map
      (squeeze false) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (1 / 2) (3 / 4)) (zigStrand false c c' a.1)
        (zigFrame a.2.1) (outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.arcsFigure, Figure.map_biSup, Figure.map_biSup]
    refine biSup_congr fun a _ => ?_
    have h := curveFigure_map_tube_map_squeeze_rev Block.lTwoThirds false
      ((contDiff_arc true c a.1).differentiable (by simp)) (hZ a.1) (a := 1 / 2) (b := 3 / 4)
      (by norm_num) (fun s hs => zigStrand_cap c c' a.1 hs)
      (fun s hs => zigFrame_third_rev _ _ a.2.1 hs) (-outward a.2.2.2) a.2.2.1
    rw [neg_neg] at h
    exact h
  have h4 : (P.cylinder.map (Block.tube fun _ => Block.lThird)).map (squeeze true) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (3 / 4) 1) (zigStrand false c c' a.1) (zigFrame a.2.1)
        (outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.cylinder_eq_iSup_curveFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.lThird true
      (differentiable_line a.1) (hZ a.1) (by norm_num) (fun s hs => zigStrand_last c c' a.1 hs)
      (fun s hs => zigFrame_last _ _ a.2.1 hs) _ _
  rw [Figure.map_sup, Figure.map_sup, h1, h2, h3, h4]
  simp only [curveFigure, Icc_zero_one_eq_quarters, curveFigureOn_union, iSup_sup_eq]
  ac_rfl

/-- The lower layer of the reflected zigzag over an object: the vertical ribbons over the dual
of the object in the strip `y < 1 / 3` beside the arcs over the object with their ends on the
top, pushed by `c`, in the strip `1 / 3 < y`, retracted to the lower half of the cube. Its
figure is the union, over the points of the object, of the pieces of the ribbons along the
curves `zigStrand true c c'` for the parameters in `[0, 1 / 4]` and in `[1 / 2, 3 / 4]`. -/
theorem Boundary.zigzagFigure_mirror_lower (P : Boundary C) (c c' : ℝ) :
    (P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
        (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds)).map (squeeze false) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc 0 (1 / 4) ∪ Icc (1 / 2) (3 / 4)) (zigStrand true c c' a.1)
        (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
  have hZ := fun p : ℝ × ℝ => differentiable_zigStrand true c c' p
  have h1 : (P.dual.cylinder.map (Block.tube fun _ => Block.lThird)).map (squeeze false) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc 0 (1 / 4)) (zigStrand true c c' a.1) (zigFrame a.2.1)
        (-outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.cylinder_dual_eq_iSup_curveFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.lThird false
      (differentiable_line a.1) (hZ a.1) (by norm_num)
      (fun s hs => zigStrand_mirror_first c c' a.1 hs) (fun s hs => zigFrame_first _ _ a.2.1 hs)
      _ _
  have h3 : ((P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds)).map
      (squeeze false) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (1 / 2) (3 / 4)) (zigStrand true c c' a.1)
        (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.arcsFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.rTwoThirds false
      ((contDiff_arc true c a.1).differentiable (by simp)) (hZ a.1) (by norm_num)
      (fun s hs => zigStrand_mirror_cap c c' a.1 hs) (fun s hs => zigFrame_third _ _ a.2.1 hs)
      _ _
  rw [Figure.map_sup, h1, h3]
  simp only [curveFigureOn_union, iSup_sup_eq]

/-- The upper layer of the reflected zigzag over an object: the arcs over the object with their
ends on the bottom, pushed by `c'`, in the strip `y < 2 / 3`, beside the vertical ribbons over
the dual of the object in the strip `2 / 3 < y`, retracted to the upper half of the cube. Its
figure is the union, over the points of the object, of the pieces of the ribbons along the
curves `zigStrand true c c'` for the parameters in `[1 / 4, 1 / 2]` and in `[3 / 4, 1]`. -/
theorem Boundary.zigzagFigure_mirror_upper (P : Boundary C) (c c' : ℝ) :
    ((P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
        P.dual.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze true) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (1 / 4) (1 / 2) ∪ Icc (3 / 4) 1) (zigStrand true c c' a.1)
        (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
  have hZ := fun p : ℝ × ℝ => differentiable_zigStrand true c c' p
  have h2 : ((P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds)).map
      (squeeze true) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (1 / 4) (1 / 2)) (zigStrand true c c' a.1)
        (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.arcsFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.lTwoThirds true
      ((contDiff_arc false c' a.1).differentiable (by simp)) (hZ a.1) (by norm_num)
      (fun s hs => zigStrand_mirror_cup c c' a.1 hs) (fun s hs => zigFrame_second _ _ a.2.1 hs)
      _ _
  have h4 : (P.dual.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze true) =
      ⨆ a ∈ P.pts, curveFigureOn (Icc (3 / 4) 1) (zigStrand true c c' a.1) (zigFrame a.2.1)
        (-outward a.2.2.2) a.2.2.1 := by
    rw [Boundary.cylinder_dual_eq_iSup_curveFigure, Figure.map_biSup, Figure.map_biSup]
    exact biSup_congr fun a _ => curveFigure_map_tube_map_squeeze Block.rThird true
      (differentiable_line a.1) (hZ a.1) (by norm_num)
      (fun s hs => zigStrand_mirror_last c c' a.1 hs) (fun s hs => zigFrame_last _ _ a.2.1 hs)
      _ _
  rw [Figure.map_sup, h2, h4]
  simp only [curveFigureOn_union, iSup_sup_eq]

/-- **The figure of the reflected zigzag of a cap and a cup over an object.** Below, the
vertical ribbons over the dual of the object in the strip `y < 1 / 3` beside the arcs over the
object with their ends on the top, pushed by `c`, in the strip `1 / 3 < y`; above, the arcs with
their ends on the bottom, pushed by `c'`, in the strip `y < 2 / 3` beside the vertical ribbons
over the dual in the strip `2 / 3 < y`. The figure of this stack is the union, over the points
of the object, of the figures of the ribbons along the curves `zigStrand true c c'`, framed by
`zigFrame` and directed downwards at their ends exactly when the direction of the point is
`+`. -/
theorem Boundary.zigzagFigure_mirror_eq (P : Boundary C) (c c' : ℝ) :
    (P.dual.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
          (P.arcsFigure true c).map (Block.tube fun _ => Block.rTwoThirds)).map (squeeze false) ⊔
        ((P.arcsFigure false c').map (Block.tube fun _ => Block.lTwoThirds) ⊔
          P.dual.cylinder.map (Block.tube fun _ => Block.rThird)).map (squeeze true) =
      ⨆ a ∈ P.pts,
        curveFigure (zigStrand true c c' a.1) (zigFrame a.2.1) (-outward a.2.2.2) a.2.2.1 := by
  rw [Boundary.zigzagFigure_mirror_lower, Boundary.zigzagFigure_mirror_upper]
  simp only [curveFigure, Icc_zero_one_eq_quarters, curveFigureOn_union, iSup_sup_eq]
  ac_rfl

end RibbonGraphB

end
