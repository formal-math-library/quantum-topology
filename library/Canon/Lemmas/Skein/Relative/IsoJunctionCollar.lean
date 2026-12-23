/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.IsoJunctionStrip
import Canon.Lemmas.Skein.Relative.IsoJunctionRect

/-!
# Two parametrisations of one rectangle which agree near its ends

Let `f` and `g` parametrise one embedded rectangle and agree on the two collars `s ≤ δ` and
`1 - δ ≤ s` of the parameter rectangle `[0, 1] × [-1, 1]`.  Then the transition between them is
the identity on the collars, so that it extends with period `1` to a strip immersion which
commutes with the unit translation (`Skein.IsRectPair.exists_isCollaredStrip`).  This file has
the plane part of the passage from `f` to `g` through embedded rectangles which do not move on
the smaller collars `s ≤ δ / 3` and `1 - δ / 3 ≤ s`; it has three stages, those of the passage
between two parametrisations of an annulus cut off near the ends:

* in the parameters of `f` the rectangle is made thin and lifted to a level near the upper edge,
  except on the collars, where it keeps its full width (`Skein.KRel.collarLift`);
* in the parameters of `g` the thin rectangle, which now consists of graphs over the length
  variable, is moved vertically to the full width (`Skein.KRel.collarStraighten`);
* the points are moved along the levels until the length variable is that of `g`
  (`Skein.KRel.levelSlide`).

## Main definitions

* `Skein.KRel.collarCut δ`: a smooth cut-off, `0` on the collars of size `δ / 3` and `1` off the
  collars of size `2 δ / 3`.
* `Skein.KRel.collarLift δ η v`, `Skein.KRel.collarStraighten ψ δ η v`: the first two stages.
* `Skein.IsCollaredStrip δ ψ`: a strip immersion which commutes with the unit translation, is
  the identity near the lines `s = 0` and `s = 1` and keeps the part between them.

## Main results

* `Skein.KRel.collarLift_mem`, `Skein.KRel.injOn_collarLift`,
  `Skein.KRel.injective_fderiv_collarLift`: the first stage consists of embeddings of the
  rectangle into itself.
* `Skein.IsCollaredStrip.collarStraighten_mem`, `Skein.IsCollaredStrip.injOn_collarStraighten`,
  `Skein.IsCollaredStrip.injective_fderiv_collarStraighten`: so does the second stage.
* `Skein.IsRectPair.exists_isCollaredStrip`: the periodic extension of the transition.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

namespace KRel

/-! ### The cut-off of the collars -/

/-- A smooth function with values in `[0, 1]` which vanishes for `s ≤ δ / 3` and for
`1 - δ / 3 ≤ s` and is `1` for `2 δ / 3 ≤ s ≤ 1 - 2 δ / 3`. -/
def collarCut (δ s : ℝ) : ℝ :=
  Real.smoothTransition ((3 * s - δ) / δ) * Real.smoothTransition ((3 * (1 - s) - δ) / δ)

/-- The cut-off of the collars is smooth. -/
theorem contDiff_collarCut (δ : ℝ) : ContDiff ℝ ∞ (collarCut δ) := by
  unfold collarCut
  exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const).div_const _))

/-- The cut-off of the collars is nonnegative. -/
theorem collarCut_nonneg (δ s : ℝ) : 0 ≤ collarCut δ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cut-off of the collars is at most `1`. -/
theorem collarCut_le_one (δ s : ℝ) : collarCut δ s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The cut-off vanishes on the two collars of size `δ / 3`. -/
theorem collarCut_eq_zero {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ δ / 3 ∨ 1 - δ / 3 ≤ s) :
    collarCut δ s = 0 := by
  unfold collarCut
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
  · have h0 : Real.smoothTransition ((3 * (1 - s) - δ) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [h0, mul_zero]

/-- The cut-off is `1` between the two collars of size `2 δ / 3`. -/
theorem collarCut_eq_one {δ s : ℝ} (hδ : 0 < δ) (h1 : 2 * δ / 3 ≤ s) (h2 : s ≤ 1 - 2 * δ / 3) :
    collarCut δ s = 1 := by
  unfold collarCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)), one_mul]

/-! ### The first stage: lifting the rectangle off its collars -/

/-- The change of the width variable of the rectangle which, for `v = 1`, moves the rectangle to
the thin band about the level `1 - η / 2` where the cut-off is `1` and keeps its full width where
the cut-off vanishes; for `v = 0` it is the identity. -/
def collarLift (δ η v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - v * collarCut δ p.1) * p.2 + v * collarCut δ p.1 * topLevel η p.2)

/-- At the time `0` the first stage is the identity. -/
theorem collarLift_zero (δ η : ℝ) (p : ℝ × ℝ) : collarLift δ η 0 p = p := by
  simp [collarLift]

/-- Where the cut-off vanishes the first stage does not move the point. -/
theorem collarLift_of_collarCut_eq_zero {δ : ℝ} (η v : ℝ) {p : ℝ × ℝ}
    (h : collarCut δ p.1 = 0) : collarLift δ η v p = p := by
  simp [collarLift, h]

/-- Where the cut-off is `1` the first stage ends on the thin band about the level
`1 - η / 2`. -/
theorem collarLift_one_of_collarCut_eq_one {δ : ℝ} (η : ℝ) {p : ℝ × ℝ}
    (h : collarCut δ p.1 = 1) : collarLift δ η 1 p = (p.1, topLevel η p.2) := by
  simp [collarLift, h]

/-- The first stage is smooth, jointly in the time and the point. -/
theorem contDiff_collarLift (δ η : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarLift δ η q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 * collarCut δ q.2.1 :=
    contDiff_fst.mul ((contDiff_collarCut δ).comp contDiff_snd.fst)
  unfold collarLift
  exact contDiff_snd.fst.prodMk (((contDiff_const.sub h1).mul contDiff_snd.snd).add
    (h1.mul ((contDiff_topLevel η).comp contDiff_snd.snd)))

/-- The slope of the first stage in the width variable is positive. -/
theorem collarLift_slope_pos {η x : ℝ} (hη : 0 < η) (hη1 : η < 1) (hx1 : x ≤ 1) :
    0 < 1 - x + x * (η / 8) := by
  nlinarith

/-- On the closed strip the first stage is affine in the width. -/
theorem collarLift_of_abs_le (δ η v : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 3 / 2) :
    collarLift δ η v p = (p.1, v * collarCut δ p.1 * (1 - η / 2) +
      (1 - v * collarCut δ p.1 + v * collarCut δ p.1 * (η / 8)) * p.2) := by
  rw [collarLift, topLevel_of_abs_le η hp]
  refine Prod.ext rfl ?_
  change (1 - v * collarCut δ p.1) * p.2 + v * collarCut δ p.1 * (1 - η / 2 + η / 8 * p.2) = _
  ring

/-- The first stage keeps the rectangle. -/
theorem collarLift_mem {δ η v : ℝ} (hη : 0 < η) (hη1 : η < 1) (hv : v ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) : collarLift δ η v p ∈ bandRect := by
  have hx0 : 0 ≤ v * collarCut δ p.1 := mul_nonneg hv.1 (collarCut_nonneg δ p.1)
  have hx1 : v * collarCut δ p.1 ≤ 1 := mul_le_one₀ hv.2 (collarCut_nonneg δ p.1)
    (collarCut_le_one δ p.1)
  have h1 := abs_le.1 (abs_topLevel_lt hη hη1 p.2).le
  have h2 := hp.2
  refine ⟨hp.1, ?_, ?_⟩
  · change -1 ≤ (1 - v * collarCut δ p.1) * p.2 + v * collarCut δ p.1 * topLevel η p.2
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hx0, mul_le_mul_of_nonneg_left h2.1
      (sub_nonneg.2 hx1)]
  · change (1 - v * collarCut δ p.1) * p.2 + v * collarCut δ p.1 * topLevel η p.2 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left h1.2 hx0, mul_le_mul_of_nonneg_left h2.2
      (sub_nonneg.2 hx1)]

/-- The first stage is injective on the rectangle. -/
theorem injOn_collarLift {δ η v : ℝ} (hη : 0 < η) (hη1 : η < 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    InjOn (collarLift δ η v) bandRect := by
  intro p hp p' hp' h
  have hx1 : v * collarCut δ p.1 ≤ 1 := mul_le_one₀ hv.2 (collarCut_nonneg δ p.1)
    (collarCut_le_one δ p.1)
  rw [collarLift_of_abs_le δ η v ((abs_le.2 hp.2).trans (by norm_num)),
    collarLift_of_abs_le δ η v ((abs_le.2 hp'.2).trans (by norm_num))] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [← h1] at h2
  exact Prod.ext h1 (mul_left_cancel₀ (collarLift_slope_pos hη hη1 hx1).ne'
    (add_left_cancel h2))

/-- A map of the plane which keeps the first coordinate has an injective derivative where its
second coordinate has a nonzero derivative in the second variable. -/
theorem injective_fderiv_prodMk_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    {d : ℝ} (hd : HasDerivAt (fun t => f (p.1, t)) d p.2) (hd0 : d ≠ 0) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, f q)) p) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, f q))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)) p :=
    hasFDerivAt_fst.prodMk hf.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 hγ
  have h3 : fderiv ℝ f p (0, 1) = d := h2.unique hd
  rw [h1.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hw1 : w.1 = 0 := congrArg Prod.fst hw
  have hw2 : fderiv ℝ f p w = 0 := congrArg Prod.snd hw
  have e : w = w.2 • ((0, 1) : ℝ × ℝ) := by
    ext
    · simp [hw1]
    · simp
  rw [e, map_smul, h3, smul_eq_mul] at hw2
  exact Prod.ext hw1 ((mul_eq_zero.1 hw2).resolve_right hd0)

/-- The first stage has an injective derivative at the points of the closed strip. -/
theorem injective_fderiv_collarLift {δ η v : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    Injective (fderiv ℝ (collarLift δ η v) p) := by
  have hx1 : v * collarCut δ p.1 ≤ 1 := mul_le_one₀ hv.2 (collarCut_nonneg δ p.1)
    (collarCut_le_one δ p.1)
  have hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - v * collarCut δ q.1) * q.2 + v * collarCut δ q.1 * topLevel η q.2 :=
    ((contDiff_collarLift δ η).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (v, p))).snd
  have hd : HasDerivAt (fun t : ℝ =>
      (1 - v * collarCut δ p.1) * t + v * collarCut δ p.1 * topLevel η t)
      ((1 - v * collarCut δ p.1) * 1 + v * collarCut δ p.1 * (η / 8)) p.2 :=
    ((hasDerivAt_id p.2).const_mul _).add ((hasDerivAt_topLevel η hp).const_mul _)
  rw [mul_one] at hd
  exact injective_fderiv_prodMk_fst (hsm.differentiable (by simp) p) hd
    (collarLift_slope_pos hη hη1 hx1).ne'

/-! ### The second stage: straightening off the collars -/

/-- The second stage, in the parameters of the second map: for `v = 0` the point of parameter
`(s, t)` is `ψ (s, topLevel η t)` where the cut-off is `1` and has the full width `t` where the
cut-off vanishes and `ψ` is the identity; for `v = 1` it has the first coordinate of
`ψ (s, topLevel η t)` and the height `t`. -/
def collarStraighten (ψ : ℝ × ℝ → ℝ × ℝ) (δ η v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((ψ (p.1, topLevel η p.2)).1,
    (1 - v) * ((1 - collarCut δ p.1) * p.2 + collarCut δ p.1 * (ψ (p.1, topLevel η p.2)).2) +
      v * p.2)

variable {ψ : ℝ × ℝ → ℝ × ℝ} {δ η v : ℝ} {p : ℝ × ℝ}

/-- At the time `1` the second stage is the start of the slide along the levels, at full
height. -/
theorem collarStraighten_one (ψ : ℝ × ℝ → ℝ × ℝ) (δ η : ℝ) (p : ℝ × ℝ) :
    collarStraighten ψ δ η 1 p = levelSlide ψ η 1 0 p := by
  simp [collarStraighten, levelSlide]

/-- Where the cut-off is `1` the second stage is the vertical straightening. -/
theorem collarStraighten_of_collarCut_eq_one (h : collarCut δ p.1 = 1) :
    collarStraighten ψ δ η v p = levelStraighten ψ η 1 v p := by
  simp [collarStraighten, levelStraighten, h]

/-- Where `ψ` keeps the levels near the upper edge the second stage is the first stage run
backwards. -/
theorem collarStraighten_of_apply_eq (h : ψ (p.1, topLevel η p.2) = (p.1, topLevel η p.2)) :
    collarStraighten ψ δ η v p = collarLift δ η (1 - v) p := by
  rw [collarStraighten, collarLift, h]
  refine Prod.ext rfl ?_
  change (1 - v) * ((1 - collarCut δ p.1) * p.2 + collarCut δ p.1 * topLevel η p.2) + v * p.2 =
    (1 - (1 - v) * collarCut δ p.1) * p.2 + (1 - v) * collarCut δ p.1 * topLevel η p.2
  ring

/-- The second stage is smooth, jointly in the time and the point. -/
theorem contDiff_collarStraighten (hψ : IsStripImmersion ψ) (hη : 0 < η) (hη1 : η < 1) (δ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarStraighten ψ δ η q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ψ (q.2.1, topLevel η q.2.2) :=
    (contDiff_comp_topLevel hψ hη hη1).comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarCut δ q.2.1 :=
    (contDiff_collarCut δ).comp contDiff_snd.fst
  unfold collarStraighten
  exact h1.fst.prodMk (((contDiff_const.sub contDiff_fst).mul
    (((contDiff_const.sub h2).mul contDiff_snd.snd).add (h2.mul h1.snd))).add
    (contDiff_fst.mul contDiff_snd.snd))

end KRel

open KRel

/-! ### Collared strip immersions -/

/-- A *collared strip immersion* of size `δ`: a strip immersion which commutes with the unit
translation along the strip, is the identity at the points of the closed strip within `δ` of
the lines `s = 0` and `s = 1`, and maps the part of the closed strip between the two collars into
itself. -/
structure IsCollaredStrip (δ : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is a strip immersion. -/
  isStripImmersion : IsStripImmersion ψ
  /-- The map commutes with the unit translation along the strip. -/
  apply_add_one : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + 1, p.2) = ((ψ p).1 + 1, (ψ p).2)
  /-- The map is the identity on the two collars. -/
  apply_eq_self : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ → ψ p = p
  /-- The map keeps the part between the two collars. -/
  mem_middle : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → δ < p.1 → p.1 < 1 - δ → δ < (ψ p).1 ∧ (ψ p).1 < 1 - δ

namespace IsCollaredStrip

variable {ψ : ℝ × ℝ → ℝ × ℝ} {δ η v : ℝ} {p : ℝ × ℝ}

/-- On the collars a collared strip immersion keeps the levels near the upper edge. -/
theorem apply_topLevel (h : IsCollaredStrip δ ψ) (hη : 0 < η) (hη1 : η < 1)
    (hp : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ) : ψ (p.1, topLevel η p.2) = (p.1, topLevel η p.2) :=
  h.apply_eq_self (p.1, topLevel η p.2) (abs_topLevel_lt hη hη1 p.2).le hp

/-- A collared strip immersion keeps the first coordinates between `0` and `1`. -/
theorem fst_mem_Icc (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hp2 : |p.2| ≤ 1)
    (hp1 : p.1 ∈ Icc (0 : ℝ) 1) : (ψ p).1 ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : p.1 ≤ δ
  · rw [h.apply_eq_self p hp2 (Or.inl (abs_le.2 ⟨by linarith [hp1.1], h1⟩))]
    exact hp1
  · by_cases h2 : 1 - δ ≤ p.1
    · rw [h.apply_eq_self p hp2 (Or.inr (abs_le.2 ⟨by linarith, by linarith [hp1.2]⟩))]
      exact hp1
    · obtain ⟨h3, h4⟩ := h.mem_middle p hp2 (not_le.1 h1) (not_le.1 h2)
      exact ⟨by linarith, by linarith⟩

/-- On the collars the second stage is the first stage run backwards. -/
theorem collarStraighten_of_collar (h : IsCollaredStrip δ ψ) (hη : 0 < η) (hη1 : η < 1) (v : ℝ)
    (hp : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ) :
    collarStraighten ψ δ η v p = collarLift δ η (1 - v) p :=
  collarStraighten_of_apply_eq (h.apply_topLevel hη hη1 hp)

/-- The points of the rectangle on the two collars are within `δ` of the lines `s = 0` and
`s = 1`. -/
theorem _root_.Skein.KRel.abs_le_of_mem_bandRect (hp : p ∈ bandRect)
    (hc : p.1 ≤ δ ∨ 1 - δ ≤ p.1) : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ := by
  rcases hc with h1 | h1
  · exact Or.inl (abs_le.2 ⟨by linarith [hp.1.1], h1⟩)
  · exact Or.inr (abs_le.2 ⟨by linarith, by linarith [hp.1.2]⟩)

/-- The second stage keeps the rectangle. -/
theorem collarStraighten_mem (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η) (hη1 : η < 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hp : p ∈ bandRect) : collarStraighten ψ δ η v p ∈ bandRect := by
  have h1 := h.fst_mem_Icc hδ (p := (p.1, topLevel η p.2)) (abs_topLevel_lt hη hη1 p.2).le hp.1
  have h2 := abs_le.1 (h.isStripImmersion.abs_snd_lt (p.1, topLevel η p.2)
    (abs_topLevel_lt hη hη1 p.2)).le
  have hc0 := collarCut_nonneg δ p.1
  have hc1 := collarCut_le_one δ p.1
  have h3 := hp.2
  have hY : (1 - collarCut δ p.1) * p.2 + collarCut δ p.1 * (ψ (p.1, topLevel η p.2)).2 ∈
      Icc (-1 : ℝ) 1 := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h2.1 hc0, mul_le_mul_of_nonneg_left h3.1
        (sub_nonneg.2 hc1)]
    · nlinarith [mul_le_mul_of_nonneg_left h2.2 hc0, mul_le_mul_of_nonneg_left h3.2
        (sub_nonneg.2 hc1)]
  refine ⟨h1, ?_, ?_⟩
  · change -1 ≤ (1 - v) * ((1 - collarCut δ p.1) * p.2 +
      collarCut δ p.1 * (ψ (p.1, topLevel η p.2)).2) + v * p.2
    nlinarith [mul_le_mul_of_nonneg_left hY.1 (sub_nonneg.2 hv.2),
      mul_le_mul_of_nonneg_left h3.1 hv.1]
  · change (1 - v) * ((1 - collarCut δ p.1) * p.2 +
      collarCut δ p.1 * (ψ (p.1, topLevel η p.2)).2) + v * p.2 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hY.2 (sub_nonneg.2 hv.2),
      mul_le_mul_of_nonneg_left h3.2 hv.1]

/-- **The second stage is injective** on the rectangle, on a collar of the upper edge on which
the first coordinate increases along the levels. -/
theorem injOn_collarStraighten (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η < 1)
    (hA : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1)
    (hv : v ∈ Icc (0 : ℝ) 1) : InjOn (collarStraighten ψ δ η v) bandRect := by
  intro p hp p' hp' heq
  have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hfst : ∀ q ∈ bandRect, (q.1 ≤ δ ∨ 1 - δ ≤ q.1) →
      (collarStraighten ψ δ η v q).1 = q.1 := by
    intro q hq hc
    rw [h.collarStraighten_of_collar hη hη1 v (abs_le_of_mem_bandRect hq hc)]
    rfl
  have hmid : ∀ q : ℝ × ℝ, δ < q.1 → q.1 < 1 - δ →
      δ < (collarStraighten ψ δ η v q).1 ∧ (collarStraighten ψ δ η v q).1 < 1 - δ :=
    fun q h1 h2 => h.mem_middle (q.1, topLevel η q.2) (abs_topLevel_lt hη hη1 q.2).le h1 h2
  have hcut : ∀ q : ℝ × ℝ, δ < q.1 → q.1 < 1 - δ → collarCut δ q.1 = 1 := fun q h1 h2 =>
    collarCut_eq_one hδ (by linarith) (by linarith)
  by_cases hc : p.1 ≤ δ ∨ 1 - δ ≤ p.1
  · have hc' : p'.1 ≤ δ ∨ 1 - δ ≤ p'.1 := by
      by_contra hcon
      obtain ⟨h1, h2⟩ := hmid p' (not_le.1 fun h0 => hcon (Or.inl h0))
        (not_le.1 fun h0 => hcon (Or.inr h0))
      have h3 := hfst p hp hc
      rw [heq] at h3
      rcases hc with hc | hc <;> linarith
    rw [h.collarStraighten_of_collar hη hη1 v (abs_le_of_mem_bandRect hp hc),
      h.collarStraighten_of_collar hη hη1 v (abs_le_of_mem_bandRect hp' hc')] at heq
    exact injOn_collarLift hη hη1 hv' hp hp' heq
  · have hc : δ < p.1 ∧ p.1 < 1 - δ :=
      ⟨not_le.1 fun h0 => hc (Or.inl h0), not_le.1 fun h0 => hc (Or.inr h0)⟩
    have hc' : δ < p'.1 ∧ p'.1 < 1 - δ := by
      by_contra hcon
      have hcon' : p'.1 ≤ δ ∨ 1 - δ ≤ p'.1 := by
        by_contra h0
        exact hcon ⟨not_le.1 fun h1 => h0 (Or.inl h1), not_le.1 fun h1 => h0 (Or.inr h1)⟩
      obtain ⟨h1, h2⟩ := hmid p hc.1 hc.2
      have h3 := hfst p' hp' hcon'
      rw [← heq] at h3
      rcases hcon' with h4 | h4 <;> linarith
    rw [collarStraighten_of_collarCut_eq_one (hcut p hc.1 hc.2),
      collarStraighten_of_collarCut_eq_one (hcut p' hc'.1 hc'.2)] at heq
    exact levelStraighten_injective h.isStripImmersion one_pos h.apply_add_one hη hη1 hA one_pos
      hv (abs_le.2 hp.2) (abs_le.2 hp'.2) heq

/-- **The second stage is an immersion** at the points of the rectangle, on a collar of the
upper edge on which the first coordinate increases along the levels and the Jacobian is
positive. -/
theorem injective_fderiv_collarStraighten (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η < 1)
    (hcol : ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 ∧
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).2 -
          (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).1 *
            (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).2)
    (hv : v ∈ Icc (0 : ℝ) 1) (hp : p ∈ bandRect) :
    Injective (fderiv ℝ (collarStraighten ψ δ η v) p) := by
  have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  by_cases hc : 2 * δ / 3 < p.1 ∧ p.1 < 1 - 2 * δ / 3
  · have hev : collarStraighten ψ δ η v =ᶠ[𝓝 p] levelStraighten ψ η 1 v := by
      have hU : {q : ℝ × ℝ | 2 * δ / 3 < q.1 ∧ q.1 < 1 - 2 * δ / 3} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)).mem_nhds hc
      filter_upwards [hU] with q hq
      exact collarStraighten_of_collarCut_eq_one (collarCut_eq_one hδ hq.1.le hq.2.le)
    rw [hev.fderiv_eq]
    exact injective_fderiv_levelStraighten h.isStripImmersion hη hη1 hcol one_pos hv
      (abs_le.2 hp.2)
  · have hc' : |p.1| < δ ∨ |p.1 - 1| < δ := by
      by_cases h1 : 2 * δ / 3 < p.1
      · have h2 : 1 - 2 * δ / 3 ≤ p.1 := not_lt.1 fun h2 => hc ⟨h1, h2⟩
        exact Or.inr (abs_lt.2 ⟨by linarith, by linarith [hp.1.2]⟩)
      · exact Or.inl (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [not_lt.1 h1]⟩)
    have hev : collarStraighten ψ δ η v =ᶠ[𝓝 p] collarLift δ η (1 - v) := by
      have hU : {q : ℝ × ℝ | |q.1| < δ ∨ |q.1 - 1| < δ} ∈ 𝓝 p :=
        ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).union
          (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
            continuous_const)).mem_nhds hc'
      filter_upwards [hU] with q hq
      exact h.collarStraighten_of_collar hη hη1 v (hq.imp le_of_lt le_of_lt)
    rw [hev.fderiv_eq]
    exact injective_fderiv_collarLift hη hη1 hv' (abs_le.2 hp.2)

/-- **The first two stages fit.**  At the end of the first stage, read through `ψ`, the points
of the rectangle are where they are at the beginning of the second. -/
theorem apply_collarLift_one (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η) (hη1 : η < 1)
    (hp : p ∈ bandRect) : ψ (collarLift δ η 1 p) = collarStraighten ψ δ η 0 p := by
  by_cases hc : 2 * δ / 3 ≤ p.1 ∧ p.1 ≤ 1 - 2 * δ / 3
  · have h1 := collarCut_eq_one hδ hc.1 hc.2
    rw [collarLift_one_of_collarCut_eq_one η h1, collarStraighten_of_collarCut_eq_one h1,
      levelStraighten_zero]
  · have hc' : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ := by
      by_cases h1 : 2 * δ / 3 ≤ p.1
      · have h2 : 1 - 2 * δ / 3 < p.1 := not_le.1 fun h2 => hc ⟨h1, h2⟩
        exact Or.inr (abs_le.2 ⟨by linarith, by linarith [hp.1.2]⟩)
      · exact Or.inl (abs_le.2 ⟨by linarith [hp.1.1], by linarith [not_le.1 h1]⟩)
    rw [h.collarStraighten_of_collar hη hη1 0 hc', sub_zero]
    exact h.apply_eq_self (collarLift δ η 1 p)
      (abs_le.2 (collarLift_mem hη hη1 ⟨zero_le_one, le_rfl⟩ hp).2) hc'

/-- The third stage keeps the rectangle. -/
theorem levelSlide_mem (h : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η) (hη1 : η < 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hp : p ∈ bandRect) : levelSlide ψ η 1 v p ∈ bandRect := by
  have h1 := h.fst_mem_Icc hδ (p := (p.1, topLevel η p.2)) (abs_topLevel_lt hη hη1 p.2).le hp.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change 0 ≤ (1 - v) * (ψ (p.1, topLevel η p.2)).1 + v * p.1
    nlinarith [mul_nonneg (sub_nonneg.2 hv.2) h1.1, mul_nonneg hv.1 hp.1.1]
  · change (1 - v) * (ψ (p.1, topLevel η p.2)).1 + v * p.1 ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.2 hv.2),
      mul_le_mul_of_nonneg_left hp.1.2 hv.1]
  · change (1 : ℝ) * p.2 ∈ Icc (-1 : ℝ) 1
    rw [one_mul]
    exact hp.2

/-- On the collars the third stage does not move the points. -/
theorem levelSlide_of_collar (h : IsCollaredStrip δ ψ) (hη : 0 < η) (hη1 : η < 1) (v : ℝ)
    (hp : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ) : levelSlide ψ η 1 v p = p := by
  rw [levelSlide, h.apply_topLevel hη hη1 hp]
  refine Prod.ext ?_ (one_mul _)
  change (1 - v) * p.1 + v * p.1 = p.1
  ring

end IsCollaredStrip

/-! ### The periodic extension of a map of the rectangle -/

namespace KRel

/-- The periodic extension of a map `θ` of the rectangle `[0, 1] × [-1, 1]`: on the cell
`k ≤ s < k + 1` it is `θ` moved by `k` along the strip. -/
def periodize (θ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((θ (Int.fract p.1, p.2)).1 + ⌊p.1⌋, (θ (Int.fract p.1, p.2)).2)

/-- On the cell `k ≤ s < k + 1` the periodic extension is `θ` moved by `k` along the strip. -/
theorem periodize_of_mem (θ : ℝ × ℝ → ℝ × ℝ) (k : ℤ) {p : ℝ × ℝ} (h1 : (k : ℝ) ≤ p.1)
    (h2 : p.1 < k + 1) :
    periodize θ p = ((θ (p.1 - k, p.2)).1 + k, (θ (p.1 - k, p.2)).2) := by
  have hk : ⌊p.1⌋ = k := Int.floor_eq_iff.2 ⟨h1, h2⟩
  have hf : Int.fract p.1 = p.1 - k := by rw [Int.fract, hk]
  rw [periodize, hf, hk]

/-- The periodic extension commutes with the translation by `1` along the strip. -/
theorem periodize_add_one (θ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    periodize θ (p.1 + 1, p.2) = ((periodize θ p).1 + 1, (periodize θ p).2) := by
  simp only [periodize, Int.fract_add_one, Int.floor_add_one]
  refine Prod.ext ?_ rfl
  change (θ (Int.fract p.1, p.2)).1 + ((⌊p.1⌋ + 1 : ℤ) : ℝ) = (θ (Int.fract p.1, p.2)).1 + ⌊p.1⌋ + 1
  push_cast
  ring

/-- **The periodic extension of a diffeomorphism of the rectangle which is the identity near the
two ends is a collared strip immersion.**  Let `θ` be smooth and injective on the rectangle, with
injective derivative, map the rectangle into itself, interior points to interior points and no
other point to an interior point, and be the identity on the collars `s ≤ δ` and `1 - δ ≤ s`.
Then its periodic extension is a collared strip immersion of size `δ` which agrees with `θ` on
the rectangle. -/
theorem isCollaredStrip_periodize {θ : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hmaps : MapsTo θ bandRect bandRect)
    (hinj : InjOn θ bandRect)
    (hd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p))
    (hint : ∀ p ∈ interior bandRect, θ p ∈ interior bandRect)
    (hbd : ∀ p ∈ bandRect, θ p ∈ interior bandRect → p ∈ interior bandRect)
    (hid : ∀ p ∈ bandRect, p.1 ≤ δ ∨ 1 - δ ≤ p.1 → θ p = p) :
    IsCollaredStrip δ (periodize θ) ∧ ∀ p ∈ bandRect, periodize θ p = θ p := by
  have hfr : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → (Int.fract p.1, p.2) ∈ bandRect := fun p hp =>
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hp⟩
  -- only the two ends are mapped to the two ends
  have hfst0 : ∀ q ∈ bandRect, (θ q).1 = 0 → q.1 = 0 := by
    intro q hq h0
    have h2 : θ q ∈ bandRect := hmaps hq
    have h3 : θ (θ q) = θ q := hid _ h2 (Or.inl (by rw [h0]; exact hδ.le))
    rw [← hinj h2 hq h3]
    exact h0
  have hfst1 : ∀ q ∈ bandRect, (θ q).1 = 1 → q.1 = 1 := by
    intro q hq h1
    have h2 : θ q ∈ bandRect := hmaps hq
    have h3 : θ (θ q) = θ q := hid _ h2 (Or.inr (by rw [h1]; linarith))
    rw [← hinj h2 hq h3]
    exact h1
  -- the long edges go to themselves
  have hedge : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ s ∈ Icc (0 : ℝ) 1, (θ (s, e)).2 = e := by
    intro e he
    have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    have heI : e ∈ Icc (-1 : ℝ) 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    have hcont : ContinuousOn (fun s : ℝ => e * (θ (s, e)).2) (Icc 0 1) :=
      continuousOn_const.mul (continuous_snd.comp_continuousOn (hθ.continuousOn.comp
        (by fun_prop : Continuous fun s : ℝ => ((s, e) : ℝ × ℝ)).continuousOn
        fun s hs => ⟨hs, heI⟩))
    have habs : ∀ s ∈ Icc (0 : ℝ) 1, (θ (s, e)).2 = 1 ∨ (θ (s, e)).2 = -1 := by
      intro s hs
      have hq : ((s, e) : ℝ × ℝ) ∈ bandRect := ⟨hs, heI⟩
      by_cases hc : s ≤ δ ∨ 1 - δ ≤ s
      · rw [hid _ hq hc]
        exact he
      · have hs0 : s ≠ 0 := fun h0 => hc (Or.inl (by rw [h0]; exact hδ.le))
        have hs1 : s ≠ 1 := fun h1 => hc (Or.inr (by rw [h1]; linarith))
        have h1 : θ (s, e) ∉ interior bandRect := fun h1 => by
          have h2 := hbd _ hq h1
          rw [interior_bandRect] at h2
          rcases he with h | h
          · exact absurd h2.2.2 (by rw [h]; exact lt_irrefl _)
          · exact absurd h2.2.1 (by rw [h]; exact lt_irrefl _)
        have h2 := hmaps hq
        rw [interior_bandRect] at h1
        have h3 : 0 < (θ (s, e)).1 := lt_of_le_of_ne h2.1.1 fun h0 => hs0 (hfst0 _ hq h0.symm)
        have h4 : (θ (s, e)).1 < 1 := lt_of_le_of_ne h2.1.2 fun h0 => hs1 (hfst1 _ hq h0)
        by_contra hcon
        exact h1 ⟨⟨h3, h4⟩, lt_of_le_of_ne h2.2.1 fun h0 => hcon (Or.inr h0.symm),
          lt_of_le_of_ne h2.2.2 fun h0 => hcon (Or.inl h0)⟩
    intro s hs
    by_contra hne
    have h0 : e * (θ ((0 : ℝ), e)).2 = 1 := by
      rw [hid _ ⟨⟨le_rfl, zero_le_one⟩, heI⟩ (Or.inl hδ.le)]
      exact hee
    have h1 : e * (θ (s, e)).2 = -1 := by
      have h2 : (θ (s, e)).2 = -e := by
        rcases habs s hs with h | h <;> rcases he with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [h, h', neg_neg]
        · rw [h, h']
        · exact absurd (h.trans h'.symm) hne
      rw [h2, mul_neg, hee]
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hcont.mono hsub)
      (show (0 : ℝ) ∈ Icc (e * (θ (s, e)).2) (e * (θ ((0 : ℝ), e)).2) by
        rw [h0, h1]
        norm_num)
    have hr0' : e * (θ (r, e)).2 = 0 := hr0
    rcases habs r (hsub hr) with h | h <;> rcases he with h' | h' <;> rw [h, h'] at hr0' <;>
      norm_num at hr0'
  -- the open rectangle together with the open ends goes into the open strip
  have hopen : ∀ q ∈ bandRect, |q.2| < 1 → |(θ q).2| < 1 := by
    intro q hq hq2
    by_cases hc : q.1 = 0 ∨ q.1 = 1
    · rw [hid _ hq (hc.imp (fun h => by rw [h]; exact hδ.le) fun h => by rw [h]; linarith)]
      exact hq2
    · have hq' : q ∈ interior bandRect := by
        rw [interior_bandRect]
        exact ⟨⟨lt_of_le_of_ne hq.1.1 fun h0 => hc (Or.inl h0.symm),
          lt_of_le_of_ne hq.1.2 fun h0 => hc (Or.inr h0)⟩, abs_lt.1 hq2⟩
      have h1 := hint q hq'
      rw [interior_bandRect] at h1
      exact abs_lt.2 h1.2
  -- near the integer lines the extension is the identity
  have hnear : ∀ (k : ℤ) (q : ℝ × ℝ), |q.2| ≤ 1 → |q.1 - k| ≤ δ → periodize θ q = q := by
    intro k q hq2 hq1
    obtain ⟨h1, h2⟩ := abs_le.1 hq1
    by_cases hk : (k : ℝ) ≤ q.1
    · rw [periodize_of_mem θ k hk (by linarith)]
      have hR : ((q.1 - k, q.2) : ℝ × ℝ) ∈ bandRect :=
        ⟨⟨by linarith, by linarith⟩, abs_le.1 hq2⟩
      rw [hid _ hR (Or.inl (by change q.1 - k ≤ δ; linarith))]
      exact Prod.ext (by change q.1 - k + k = q.1; ring) rfl
    · have hk' : q.1 < k := not_le.1 hk
      have hc : (((k - 1 : ℤ) : ℝ)) = k - 1 := by push_cast; ring
      rw [periodize_of_mem θ (k - 1) (by rw [hc]; linarith) (by rw [hc]; linarith), hc]
      have hR : ((q.1 - (k - 1), q.2) : ℝ × ℝ) ∈ bandRect :=
        ⟨⟨by linarith, by linarith⟩, abs_le.1 hq2⟩
      rw [hid _ hR (Or.inr (by change 1 - δ ≤ q.1 - (k - 1); linarith))]
      exact Prod.ext (by change q.1 - (k - 1) + (k - 1) = q.1; ring) rfl
  -- the local form of the extension at the points of the closed strip
  have hlocal : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      (∃ k : ℤ, |p.1 - k| < δ) ∨ ∃ k : ℤ, (k : ℝ) < p.1 ∧ p.1 < k + 1 := by
    intro p _
    by_cases hpk : p.1 = ⌊p.1⌋
    · exact Or.inl ⟨⌊p.1⌋, by rw [← hpk, sub_self, abs_zero]; exact hδ⟩
    · exact Or.inr ⟨⌊p.1⌋, lt_of_le_of_ne (Int.floor_le p.1) (Ne.symm hpk),
        Int.lt_floor_add_one p.1⟩
  have hnhds : ∀ (k : ℤ) (p : ℝ × ℝ), |p.1 - k| < δ →
      periodize θ =ᶠ[𝓝[univ ×ˢ Icc (-1 : ℝ) 1] p] id := by
    intro k p hp
    have hU : {q : ℝ × ℝ | |q.1 - k| < δ} ∈ 𝓝 p :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
        continuous_const).mem_nhds hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with q hq hqs
    exact hnear k q (abs_le.2 hqs.2) (le_of_lt hq)
  have hcellnhds : ∀ (k : ℤ) (p : ℝ × ℝ), (k : ℝ) < p.1 → p.1 < k + 1 →
      {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1} ∈ 𝓝 p := fun k p h1 h2 =>
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨h1, h2⟩
  have hmapscell : ∀ k : ℤ, MapsTo (fun q : ℝ × ℝ => ((q.1 - k, q.2) : ℝ × ℝ))
      ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1}) bandRect :=
    fun k q hq => ⟨⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩, hq.1.2⟩
  have hstrip : IsStripImmersion (periodize θ) := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' heq => ?_, fun p hp => ?_, fun s => ?_, fun s => ?_,
      fun p hp => ?_⟩
    · -- smoothness
      have hp2 : |p.2| ≤ 1 := abs_le.2 hp.2
      rcases hlocal p hp2 with ⟨k, hk⟩ | ⟨k, hk1, hk2⟩
      · exact contDiffWithinAt_id.congr_of_eventuallyEq (hnhds k p hk) (hnear k p hp2 hk.le)
      · have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1 - k, q.2) : ℝ × ℝ) := by fun_prop
        have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => θ (q.1 - k, q.2))
            ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1}) p :=
          (hθ (p.1 - k, p.2) ⟨⟨by linarith, by linarith⟩, hp.2⟩).comp p
            hsh.contDiffWithinAt (hmapscell k)
        have h2 : ContDiffWithinAt ℝ ∞
            (fun q : ℝ × ℝ => ((θ (q.1 - k, q.2)).1 + k, (θ (q.1 - k, q.2)).2))
            ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1}) p :=
          (h1.fst.add contDiffWithinAt_const).prodMk h1.snd
        exact (contDiffWithinAt_inter (hcellnhds k p hk1 hk2)).1
          (h2.congr (fun q hq => periodize_of_mem θ k hq.2.1.le hq.2.2)
            (periodize_of_mem θ k hk1.le hk2))
    · -- injectivity
      have hq := hfr p (abs_le.2 hp.2)
      have hq' := hfr p' (abs_le.2 hp'.2)
      have hx : ∀ r : ℝ × ℝ, |r.2| ≤ 1 → (θ (Int.fract r.1, r.2)).1 ∈ Ico (0 : ℝ) 1 :=
        fun r hr => ⟨(hmaps (hfr r hr)).1.1, lt_of_le_of_ne (hmaps (hfr r hr)).1.2 fun h1 =>
          (Int.fract_lt_one r.1).ne (hfst1 _ (hfr r hr) h1)⟩
      obtain ⟨h1, h2⟩ : (θ (Int.fract p.1, p.2)).1 + ⌊p.1⌋ =
          (θ (Int.fract p'.1, p'.2)).1 + ⌊p'.1⌋ ∧
          (θ (Int.fract p.1, p.2)).2 = (θ (Int.fract p'.1, p'.2)).2 := Prod.mk.inj heq
      have hfl : ⌊p.1⌋ = ⌊p'.1⌋ := by
        have e1 : ⌊(θ (Int.fract p.1, p.2)).1 + (⌊p.1⌋ : ℝ)⌋ = ⌊p.1⌋ := by
          rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 (hx p (abs_le.2 hp.2)), zero_add]
        have e2 : ⌊(θ (Int.fract p'.1, p'.2)).1 + (⌊p'.1⌋ : ℝ)⌋ = ⌊p'.1⌋ := by
          rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 (hx p' (abs_le.2 hp'.2)), zero_add]
        rw [← e1, ← e2, h1]
      rw [hfl] at h1
      have h4 := hinj hq hq' (Prod.ext (add_right_cancel h1) h2)
      obtain ⟨h5, h6⟩ := Prod.mk.inj h4
      refine Prod.ext ?_ h6
      rw [← Int.floor_add_fract p.1, ← Int.floor_add_fract p'.1, hfl, h5]
    · -- the derivative
      have hp2 : |p.2| ≤ 1 := abs_le.2 hp.2
      rcases hlocal p hp2 with ⟨k, hk⟩ | ⟨k, hk1, hk2⟩
      · rw [(hnhds k p hk).fderivWithin_eq (hnear k p hp2 hk.le),
          fderivWithin_id (uniqueDiffOn_closedStrip p hp)]
        exact fun _ _ h => h
      · have hR : ((p.1 - k, p.2) : ℝ × ℝ) ∈ bandRect := ⟨⟨by linarith, by linarith⟩, hp.2⟩
        have hL : HasFDerivWithinAt θ (fderivWithin ℝ θ bandRect (p.1 - k, p.2)) bandRect
            (p.1 - k, p.2) := (hθ.differentiableOn (by simp) _ hR).hasFDerivWithinAt
        have hshift : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 - k, q.2) : ℝ × ℝ))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
          have e : (fun q : ℝ × ℝ => ((q.1 - k, q.2) : ℝ × ℝ)) =
              fun q => q - ((k : ℝ), (0 : ℝ)) := by
            funext q
            ext <;> simp
          rw [e]
          exact (hasFDerivAt_id p).sub_const _
        have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => θ (q.1 - k, q.2))
            ((fderivWithin ℝ θ bandRect (p.1 - k, p.2)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
            ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1}) p :=
          hL.comp p hshift.hasFDerivWithinAt (hmapscell k)
        have h2 : HasFDerivWithinAt (periodize θ)
            ((fderivWithin ℝ θ bandRect (p.1 - k, p.2)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)))
            ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ | (k : ℝ) < q.1 ∧ q.1 < k + 1}) p := by
          refine (h1.add_const ((k : ℝ), (0 : ℝ))).congr (fun q hq => ?_) ?_
          · rw [periodize_of_mem θ k hq.2.1.le hq.2.2]
            ext <;> simp
          · rw [periodize_of_mem θ k hk1.le hk2]
            ext <;> simp
        have h3 := (hasFDerivWithinAt_inter (hcellnhds k p hk1 hk2)).1 h2
        rw [h3.fderivWithin (uniqueDiffOn_closedStrip p hp), ContinuousLinearMap.comp_id]
        exact hd _ hR
    · exact hedge 1 (Or.inl rfl) _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · exact hedge (-1) (Or.inr rfl) _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · exact hopen _ (hfr p hp.le) hp
  refine ⟨⟨hstrip, fun p _ => periodize_add_one θ p, fun p hp2 hp1 => ?_, fun p hp2 h1 h2 => ?_⟩,
    fun p hp => ?_⟩
  · rcases hp1 with h | h
    · exact hnear 0 p hp2 (by simpa using h)
    · exact hnear 1 p hp2 (by simpa using h)
  · have hR : p ∈ bandRect := ⟨⟨by linarith, by linarith⟩, abs_le.1 hp2⟩
    have e : periodize θ p = θ p := by
      rw [periodize_of_mem θ 0 (by simpa using by linarith) (by simpa using by linarith)]
      simp
    rw [e]
    have hRθ : θ p ∈ bandRect := hmaps hR
    constructor
    · by_contra hcon
      have h3 : θ (θ p) = θ p := hid _ hRθ (Or.inl (not_lt.1 hcon))
      have h4 := hinj hRθ hR h3
      rw [h4] at hcon
      exact hcon h1
    · by_contra hcon
      have h3 : θ (θ p) = θ p := hid _ hRθ (Or.inr (not_lt.1 hcon))
      have h4 := hinj hRθ hR h3
      rw [h4] at hcon
      exact hcon h2
  · by_cases h1 : p.1 < 1
    · rw [periodize_of_mem θ 0 (by simpa using hp.1.1) (by simpa using h1)]
      simp
    · have h2 : p.1 = 1 := le_antisymm hp.1.2 (not_lt.1 h1)
      rw [hnear 1 p (abs_le.2 hp.2) (by rw [h2]; simpa using hδ.le),
        hid p hp (Or.inr (by rw [h2]; linarith))]

end KRel

/-! ### The transition of two parametrisations which agree near the ends -/

namespace IsRectPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {B : Set W} {f g : ℝ × ℝ → W}

/-- The two parametrisations of a pair can be exchanged. -/
theorem symm (h : IsRectPair I B f g) : IsRectPair I B g f :=
  ⟨h.contMDiffOn_right, h.contMDiffOn_left, h.injective_right, h.injective_left, h.injOn_right,
    h.injOn_left, h.image_eq.symm, h.mem_right_iff, h.mem_left_iff⟩

variable [T2Space W] [IsManifold I ∞ W]

/-- The transition maps the interior points of the rectangle to interior points. -/
theorem transition_mem_interior (h : IsRectPair I B f g) {p : ℝ × ℝ}
    (hp : p ∈ interior bandRect) : rectTransition g f p ∈ interior bandRect :=
  rectTransition_mem_interior h.contMDiffOn_left h.contMDiffOn_right h.injOn_right
    h.image_eq.subset h.injective_right hp (h.injective_left p (interior_subset hp))

/-- **The periodic extension of the transition.**  Let `f` and `g` parametrise one embedded
rectangle and agree on the collars `s ≤ δ` and `1 - δ ≤ s`.  There is a collared strip immersion
`ψ` of size `δ` which maps the rectangle into itself with `g ∘ ψ = f` there. -/
theorem exists_isCollaredStrip (h : IsRectPair I B f g) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hcol : ∀ p ∈ bandRect, p.1 ≤ δ ∨ 1 - δ ≤ p.1 → f p = g p) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, IsCollaredStrip δ ψ ∧ ∀ p ∈ bandRect, ψ p ∈ bandRect ∧ g (ψ p) = f p := by
  obtain ⟨h1, h2⟩ := isCollaredStrip_periodize hδ hδ1 h.contDiffOn_transition
    (fun p hp => h.transition_mem hp) h.injOn_transition
    (fun p hp => h.injective_fderivWithin_transition hp)
    (fun p hp => h.transition_mem_interior hp)
    (fun p hp hθ => by
      have h3 := h.symm.transition_mem_interior hθ
      rwa [rectTransition_rectTransition h.injOn_left h.image_eq.subset hp] at h3)
    (fun p hp hc => rectTransition_eq h.injOn_right hp (hcol p hp hc).symm)
  exact ⟨_, h1, fun p hp => by
    rw [h2 p hp]
    exact ⟨h.transition_mem hp, h.apply_transition hp⟩⟩

end IsRectPair

end Skein
