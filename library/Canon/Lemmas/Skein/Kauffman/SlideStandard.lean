/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.SameSide
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.BallSign

/-!
# A Kauffman quadruple carried to standard position by a slide

A Kauffman quadruple of `ℝ³` is given in an arbitrary oriented coordinate ball `φ`.  A slide `J`
of `ℝ³` (`Skein.BallStandard.IsSlide`) moves each of the four links to an isotopic link.  This
file does the bookkeeping which turns a suitable slide into a quadruple in standard position
(`Skein.KauffmanSphere.IsStandardCrossing`) for the identity chart: if `J` undoes the chart on
the four standard pictures, sends the rest of the links outside the box of the crossing and the
rest of the cores outside the column over its shadow square, and the cores of the new bands
project regularly, then all the clauses of standard position hold for the images of the four
links.

## Main results

* `Skein.KauffmanSphere.image_inter_crossBox`, `Skein.KauffmanSphere.image_diff_crossBox_subset`:
  a picture in a chart, carried by a map which undoes the chart on the picture.
* `Skein.KauffmanSphere.isStandardCrossing_of_isSlide_of_smoothings`: a crossing and its two
  smoothings after the slide.
* `Skein.KauffmanSphere.isStandardCrossing_of_isSlide`: the quadruple after the slide.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### The chart with unit scales -/

/-- The chart `boxChart 0 1 1` is the identity. -/
theorem boxChart_zero_one_one (p : E3) : boxChart 0 1 1 p = p :=
  ext3 (by rw [boxChart_apply_zero]; simp) (by rw [boxChart_apply_one]; simp)
    (by rw [boxChart_apply_two]; simp)

/-- The image of a set under the chart `boxChart 0 1 1` is the set. -/
theorem image_boxChart_zero_one_one (s : Set E3) : boxChart 0 1 1 '' s = s := by
  have h : boxChart 0 1 1 = id := funext boxChart_zero_one_one
  rw [h, image_id]

/-- The box of half-side `5/2` lies in the standard ball. -/
theorem crossBox_subset_standardBall : crossBox ⊆ standardBall := fun p hp k =>
  (hp k).trans (by norm_num)

/-! ### The four pictures outside the box -/

/-- Where the first coordinate exceeds `5/2` in absolute value, the inequality of the
`0`-smoothing says that the second coordinate is at most `1/4` in absolute value. -/
theorem abs_sub_smoothAbs_le_iff {x y : ℝ} (hx : 5 / 2 < |x|) :
    |(|y - x|) - smoothAbs (x + y)| ≤ 1 / 2 ↔ |y| ≤ 1 / 4 := by
  have h1 := abs_le_smoothAbs (x + y)
  have h2 := smoothAbs_le (x + y)
  constructor
  · intro h
    have h3 := abs_le.1 h
    by_cases hxy : 3 / 2 ≤ |x + y|
    · rw [smoothAbs_eq_abs_of_le hxy] at h3
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3, e4] at h3 <;> rw [e1] at hx <;> rw [e2] <;> linarith [h3.1, h3.2]
    · exfalso
      rw [not_le] at hxy
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e3] at h3 <;> rw [e4] at h2 hxy <;> rw [e1] at hx <;> linarith [h3.1, h3.2]
  · intro h
    have hxy : 3 / 2 ≤ |x + y| := by
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
        rw [e4] <;> rw [e1] at hx <;> rw [e2] at h <;> linarith
    rw [smoothAbs_eq_abs_of_le hxy, abs_le]
    rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases (y - x) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases abs_cases (x + y) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
      rw [e3, e4] <;> rw [e1] at hx <;> rw [e2] at h <;> constructor <;> linarith

/-- The flat cross: the bands of half-width `1/4` about the first two coordinate axes in the
plane `z = 0`.  Outside the box of half-side `5/2` the four standard pictures are this cross. -/
def flatCross : Set E3 := {p | p 2 = 0 ∧ (|p 1| ≤ 1 / 4 ∨ |p 0| ≤ 1 / 4)}

/-- A point outside the box has a coordinate exceeding `5/2` in absolute value. -/
theorem exists_lt_abs_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    5 / 2 < |p 0| ∨ 5 / 2 < |p 1| ∨ 5 / 2 < |p 2| := by
  by_contra hc
  rw [not_or, not_or, not_lt, not_lt, not_lt] at hc
  refine hp fun k => ?_
  fin_cases k
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

/-- Outside the box the standard crossing is the flat cross. -/
theorem mem_crossingTangle_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ crossingTangle ↔ p ∈ flatCross := by
  have h0 := hill_nonneg (p 0)
  have h0' := hill_le_one (p 0)
  have h1 := hill_nonneg (p 1)
  have h1' := hill_le_one (p 1)
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have e : hill (p 0) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, h2⟩ | ⟨h, -⟩)
      · exact ⟨by rw [h2, e], Or.inl h⟩
      · linarith
    · rintro ⟨h2, h | h⟩
      · exact Or.inl ⟨h, by rw [h2, e]⟩
      · linarith
  · have e : hill (p 1) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, -⟩ | ⟨h, h2⟩)
      · linarith
      · exact ⟨by rw [h2, e, neg_zero], Or.inr h⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact Or.inr ⟨h, by rw [h2, e, neg_zero]⟩
  · constructor
    · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
      · rw [h2, abs_of_nonneg h0] at hk
        linarith
      · rw [h2, abs_neg, abs_of_nonneg h1] at hk
        linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-- Outside the box the standard crossing with the other strand on top is the flat cross. -/
theorem mem_oppositeCrossingTangle_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ oppositeCrossingTangle ↔ p ∈ flatCross := by
  have h0 := hill_nonneg (p 0)
  have h0' := hill_le_one (p 0)
  have h1 := hill_nonneg (p 1)
  have h1' := hill_le_one (p 1)
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have e : hill (p 0) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, h2⟩ | ⟨h, -⟩)
      · exact ⟨by rw [h2, e, neg_zero], Or.inl h⟩
      · linarith
    · rintro ⟨h2, h | h⟩
      · exact Or.inl ⟨h, by rw [h2, e, neg_zero]⟩
      · linarith
  · have e : hill (p 1) = 0 := hill_of_one_le (by linarith)
    constructor
    · rintro (⟨h, -⟩ | ⟨h, h2⟩)
      · linarith
      · exact ⟨by rw [h2, e], Or.inr h⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact Or.inr ⟨h, by rw [h2, e]⟩
  · constructor
    · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
      · rw [h2, abs_neg, abs_of_nonneg h0] at hk
        linarith
      · rw [h2, abs_of_nonneg h1] at hk
        linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-- Outside the box the standard `0`-smoothing is the flat cross. -/
theorem mem_zeroSmoothing_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ zeroSmoothing ↔ p ∈ flatCross := by
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have key := abs_sub_smoothAbs_le_iff (y := p 1) hk
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inl (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · exact ⟨h2, key.2 h⟩
      · linarith
  · have key := abs_sub_smoothAbs_le_iff (y := p 0) hk
    rw [abs_sub_comm (p 0) (p 1), add_comm (p 1) (p 0)] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inr (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact ⟨h2, key.2 h⟩
  · constructor
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-- Outside the box the standard `∞`-smoothing is the flat cross. -/
theorem mem_inftySmoothing_iff_of_notMem_crossBox {p : E3} (hp : p ∉ crossBox) :
    p ∈ inftySmoothing ↔ p ∈ flatCross := by
  rcases exists_lt_abs_of_notMem_crossBox hp with hk | hk | hk
  · have key := abs_sub_smoothAbs_le_iff (y := -p 1) hk
    have e1 : |-p 1 - p 0| = |p 0 + p 1| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : smoothAbs (p 0 + -p 1) = smoothAbs (p 1 - p 0) := by
      rw [← smoothAbs_neg]
      congr 1
      ring
    rw [e1, e2, abs_neg] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inl (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · exact ⟨h2, key.2 h⟩
      · linarith
  · have key := abs_sub_smoothAbs_le_iff (y := -p 0) hk
    have e1 : |-p 0 - p 1| = |p 0 + p 1| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : smoothAbs (p 1 + -p 0) = smoothAbs (p 1 - p 0) := by
      rw [sub_eq_add_neg]
    rw [e1, e2, abs_neg] at key
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, Or.inr (key.1 h)⟩
    · rintro ⟨h2, h | h⟩
      · linarith
      · exact ⟨h2, key.2 h⟩
  · constructor
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith
    · rintro ⟨h2, -⟩
      rw [h2, abs_zero] at hk
      linarith

/-! ### A picture carried by a map -/

section Sets

variable {L L' T T' : Set E3} {φ J : E3 → E3}

/-- Let `L` be a set which is the picture `T` in the chart `φ`, and `J` a map which undoes the
chart on the picture and sends the rest of `L` outside the box.  Then `J '' L` is the picture
`T` in the box. -/
theorem image_inter_crossBox (hT : L ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    (hfix : ∀ p ∈ standardBall, p ∈ T → J (φ p) = p)
    (hout : ∀ y ∈ L \ φ '' standardBall, J y ∉ crossBox) :
    J '' L ∩ crossBox = T ∩ crossBox := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    by_cases hyφ : y ∈ φ '' standardBall
    · have hy' : y ∈ φ '' (T ∩ standardBall) := by
        rw [← hT]
        exact ⟨hy, hyφ⟩
      obtain ⟨p, ⟨hpT, hpB⟩, rfl⟩ := hy'
      rw [hfix p hpB hpT] at hx ⊢
      exact ⟨hpT, hx⟩
    · exact (hout y ⟨hy, hyφ⟩ hx).elim
  · rintro ⟨hxT, hx⟩
    have hxB := crossBox_subset_standardBall hx
    have h : φ x ∈ L ∩ φ '' standardBall := by
      rw [hT]
      exact ⟨x, ⟨hxT, hxB⟩, rfl⟩
    exact ⟨⟨φ x, h.1, hfix x hxB hxT⟩, hx⟩

/-- Two sets which are the pictures `T` and `T'` in the chart `φ` and agree outside it, carried
by a map `J` which undoes the chart on the pictures, agree outside the box, if the pictures
do. -/
theorem image_diff_crossBox_subset
    (hT : L ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    (hT' : L' ∩ φ '' standardBall = φ '' (T' ∩ standardBall))
    (hfix : ∀ p ∈ standardBall, p ∈ T → J (φ p) = p)
    (hfix' : ∀ p ∈ standardBall, p ∈ T' → J (φ p) = p)
    (hLL' : L \ φ '' standardBall = L' \ φ '' standardBall)
    (hTT' : ∀ p, p ∉ crossBox → p ∈ T → p ∈ T') :
    J '' L \ crossBox ⊆ J '' L' \ crossBox := by
  rintro x ⟨⟨y, hy, rfl⟩, hx⟩
  refine ⟨?_, hx⟩
  by_cases hyφ : y ∈ φ '' standardBall
  · have hy' : y ∈ φ '' (T ∩ standardBall) := by
      rw [← hT]
      exact ⟨hy, hyφ⟩
    obtain ⟨p, ⟨hpT, hpB⟩, rfl⟩ := hy'
    rw [hfix p hpB hpT] at hx ⊢
    have hpT' := hTT' p hx hpT
    have h : φ p ∈ L' ∩ φ '' standardBall := by
      rw [hT']
      exact ⟨p, ⟨hpT', hpB⟩, rfl⟩
    exact ⟨φ p, h.1, hfix' p hpB hpT'⟩
  · have h : y ∈ L' \ φ '' standardBall := by
      rw [← hLL']
      exact ⟨hy, hyφ⟩
    exact ⟨y, h.1, rfl⟩

end Sets

/-! ### The quadruple after a slide -/

/-- A slide carries a family of bands to a family of bands. -/
theorem isBandFamily_comp_of_isSlide {J : E3 → E3} (hJ : BallStandard.IsSlide J) {n : ℕ}
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    IsBandFamily 𝓘(ℝ, E3) fun i p => J (b i p) :=
  hb.comp_of_preserves hJ.contMDiff hJ.2.1 hJ.preserves

/-- **A crossing and its two smoothings carried to standard position by a slide.**  Let three
framed links of `ℝ³` be a crossing and its two smoothings in the chart `φ` (a skein triple), with
`b` the bands of the first link, and let `J` be a slide which undoes the chart on the standard
pictures, sends the rest of the links outside the box, and the rest of the cores of `b` outside
the column over the shadow square of the box.  If the cores of the bands `J ∘ b` project regularly
onto the plane diagram `D`, then the images of the three links under `J`, which are isotopic to
the three links, are in standard position for the identity chart `boxChart 0 1 1`, with the same
side of the band up on both strands. -/
theorem isStandardCrossing_of_isSlide_of_smoothings {Lp L0 Li : FramedLink 𝓘(ℝ, E3) E3}
    {φ : E3 → E3} (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hLp : (Lp : Set E3) = bandSet b)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hp : (Lp : Set E3) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (h0 : (L0 : Set E3) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : (Li : Set E3) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (ho0 : (Lp : Set E3) \ φ '' standardBall = (L0 : Set E3) \ φ '' standardBall)
    (hoi : (Lp : Set E3) \ φ '' standardBall = (Li : Set E3) \ φ '' standardBall)
    {J : E3 → E3} (hJ : BallStandard.IsSlide J)
    (hfix : ∀ p ∈ standardBall,
      p ∈ crossingTangle ∪ oppositeCrossingTangle ∪ zeroSmoothing ∪ inftySmoothing →
        J (φ p) = p)
    (hout : ∀ y ∈ (Lp : Set E3) \ φ '' standardBall, J y ∉ crossBox)
    (hcol : ∀ i s, b i (s, 0) ∉ φ '' standardBall →
      5 / 2 < |J (b i (s, 0)) 0| ∨ 5 / 2 < |J (b i (s, 0)) 1|)
    (hb' : IsBandFamily 𝓘(ℝ, E3) fun i p => J (b i p)) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (coreLink (fun i p => J (b i p)) hb')) :
    Lp.IsotopicB (Lp.map J) ∧ L0.IsotopicB (L0.map J) ∧ Li.IsotopicB (Li.map J) ∧
      ((Lp.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = bandSet (fun i p => J (b i p)) ∧
      IsStandardCrossing (fun i p => J (b i p)) hb' D 0 1 1 ∧
      SameSideUp (fun i p => J (b i p)) (boxChart 0 1 1) ∧
      ((L0.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) ∩ boxChart 0 1 1 '' crossBox =
        boxChart 0 1 1 '' (zeroSmoothing ∩ crossBox) ∧
      ((Li.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) ∩ boxChart 0 1 1 '' crossBox =
        boxChart 0 1 1 '' (inftySmoothing ∩ crossBox) ∧
      bandSet (fun i p => J (b i p)) \ boxChart 0 1 1 '' crossBox =
        ((L0.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) \ boxChart 0 1 1 '' crossBox ∧
      bandSet (fun i p => J (b i p)) \ boxChart 0 1 1 '' crossBox =
        ((Li.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) \ boxChart 0 1 1 '' crossBox := by
  have hfixp : ∀ p ∈ standardBall, p ∈ crossingTangle → J (φ p) = p := fun p hp h =>
    hfix p hp (Or.inl (Or.inl (Or.inl h)))
  have hfix0 : ∀ p ∈ standardBall, p ∈ zeroSmoothing → J (φ p) = p := fun p hp h =>
    hfix p hp (Or.inl (Or.inr h))
  have hfixi : ∀ p ∈ standardBall, p ∈ inftySmoothing → J (φ p) = p := fun p hp h =>
    hfix p hp (Or.inr h)
  have hcp : ((Lp.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = J '' (Lp : Set E3) :=
    hJ.coe_map Lp
  have hc0 : ((L0.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = J '' (L0 : Set E3) :=
    hJ.coe_map L0
  have hci : ((Li.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = J '' (Li : Set E3) :=
    hJ.coe_map Li
  have hbs : bandSet (fun i p => J (b i p)) = J '' (Lp : Set E3) := by
    rw [bandSet_comp J b, hLp]
  have hoverJ : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      J (φ (overStrip (x, s))) = overStrip (x, s) := by
    intro x hx s hs
    refine hfixp _ (overStrip_mem_standardBall (p := (x, s)) ⟨hx, hs⟩) (Or.inl ⟨?_, ?_⟩)
    · rw [overStrip_apply_one, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rw [overStrip_apply_two, overStrip_apply_zero]
  have hunderJ : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      J (φ (underStrip (y, s))) = underStrip (y, s) := by
    intro y hy s hs
    refine hfixp _ (underStrip_mem_standardBall (p := (y, s)) ⟨hy, hs⟩) (Or.inr ⟨?_, ?_⟩)
    · rw [underStrip_apply_zero, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rw [underStrip_apply_two, underStrip_apply_one]
  have hout0 : ∀ y ∈ (L0 : Set E3) \ φ '' standardBall, J y ∉ crossBox := by
    rw [← ho0]
    exact hout
  have houti : ∀ y ∈ (Li : Set E3) \ φ '' standardBall, J y ∉ crossBox := by
    rw [← hoi]
    exact hout
  have hp0 : ∀ p, p ∉ crossBox → (p ∈ crossingTangle ↔ p ∈ zeroSmoothing) :=
    fun p hp' => (mem_crossingTangle_iff_of_notMem_crossBox hp').trans
      (mem_zeroSmoothing_iff_of_notMem_crossBox hp').symm
  have hpi : ∀ p, p ∉ crossBox → (p ∈ crossingTangle ↔ p ∈ inftySmoothing) :=
    fun p hp' => (mem_crossingTangle_iff_of_notMem_crossBox hp').trans
      (mem_inftySmoothing_iff_of_notMem_crossBox hp').symm
  refine ⟨hJ.2.2.2.1 Lp, hJ.2.2.2.1 L0, hJ.2.2.2.1 Li, by rw [hcp, hbs], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨one_pos, one_pos, ?_, ?_, ?_, hD, ?_⟩
    · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hover
      refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
      rw [boxChart_zero_one_one]
      show J (b i (t₀ + c * t, e * s)) = overStrip (t, s)
      rw [h t ht s hs, hoverJ t ht s hs]
    · obtain ⟨i, t₀, c, e, hc, he, h⟩ := hunder
      refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
      rw [boxChart_zero_one_one]
      show J (b i (t₀ + c * t, e * s)) = underStrip (t, s)
      rw [h t ht s hs, hunderJ t ht s hs]
    · rw [image_boxChart_zero_one_one, image_boxChart_zero_one_one, hbs]
      exact image_inter_crossBox hp hfixp hout
    · intro i s h0' h1'
      rw [image_boxChart_zero_one_one]
      have h0'' : |J (b i (s, 0)) 0| ≤ 5 / 2 := by simpa using h0'
      have h1'' : |J (b i (s, 0)) 1| ≤ 5 / 2 := by simpa using h1'
      by_cases hin : b i (s, 0) ∈ φ '' standardBall
      · have hmem : b i (s, 0) ∈ φ '' (crossingTangle ∩ standardBall) := by
          rw [← hp, hLp]
          exact ⟨mem_bandSet b i (by simp), hin⟩
        obtain ⟨p, ⟨hpT, hpB⟩, hpe⟩ := hmem
        show J (b i (s, 0)) ∈ crossBox
        rw [← hpe, hfixp p hpB hpT] at h0'' h1'' ⊢
        intro k
        fin_cases k
        · exact h0''
        · exact h1''
        · show |p 2| ≤ 5 / 2
          rcases hpT with ⟨-, h2⟩ | ⟨-, h2⟩
          · rw [h2]
            exact (abs_hill_le _).trans (by norm_num)
          · rw [h2, abs_neg]
            exact (abs_hill_le _).trans (by norm_num)
      · rcases hcol i s hin with h | h <;> linarith
  · have hS : SameSideUp b φ := sameSideUp_of_framedLinks hb hφ.contDiff hφ.2.2
      (by rw [← hLp]; exact hp) h0 hi (by rw [← hLp]; exact ho0) (by rw [← hLp]; exact hoi)
    exact hS.comp hJ.2.1
      (fun x hx s hs => by rw [boxChart_zero_one_one]; exact hoverJ x hx s hs)
      (fun y hy s hs => by rw [boxChart_zero_one_one]; exact hunderJ y hy s hs)
  · rw [image_boxChart_zero_one_one, image_boxChart_zero_one_one, hc0]
    exact image_inter_crossBox h0 hfix0 hout0
  · rw [image_boxChart_zero_one_one, image_boxChart_zero_one_one, hci]
    exact image_inter_crossBox hi hfixi houti
  · rw [image_boxChart_zero_one_one, hbs, hc0]
    exact Subset.antisymm
      (image_diff_crossBox_subset hp h0 hfixp hfix0 ho0 fun p hp' h => (hp0 p hp').1 h)
      (image_diff_crossBox_subset h0 hp hfix0 hfixp ho0.symm fun p hp' h => (hp0 p hp').2 h)
  · rw [image_boxChart_zero_one_one, hbs, hci]
    exact Subset.antisymm
      (image_diff_crossBox_subset hp hi hfixp hfixi hoi fun p hp' h => (hpi p hp').1 h)
      (image_diff_crossBox_subset hi hp hfixi hfixp hoi.symm fun p hp' h => (hpi p hp').2 h)

/-- **A Kauffman quadruple carried to standard position by a slide.**  Let four framed links of
`ℝ³` form a Kauffman quadruple in the chart `φ`, with `b` the bands of the first link, and let
`J` be a slide which undoes the chart on the four standard pictures, sends the rest of the links
outside the box, and the rest of the cores of `b` outside the column over the shadow square of
the box.  If the cores of the bands `J ∘ b` project regularly onto the plane diagram `D`, then
the images of the four links under `J`, which are isotopic to the four links, are in standard
position for the identity chart `boxChart 0 1 1`, with the same side of the band up on both
strands. -/
theorem isStandardCrossing_of_isSlide {Lp Lm L0 Li : FramedLink 𝓘(ℝ, E3) E3} {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (hLp : (Lp : Set E3) = bandSet b)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hp : (Lp : Set E3) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hm : (Lm : Set E3) ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (h0 : (L0 : Set E3) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hi : (Li : Set E3) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hom : (Lp : Set E3) \ φ '' standardBall = (Lm : Set E3) \ φ '' standardBall)
    (ho0 : (Lp : Set E3) \ φ '' standardBall = (L0 : Set E3) \ φ '' standardBall)
    (hoi : (Lp : Set E3) \ φ '' standardBall = (Li : Set E3) \ φ '' standardBall)
    {J : E3 → E3} (hJ : BallStandard.IsSlide J)
    (hfix : ∀ p ∈ standardBall,
      p ∈ crossingTangle ∪ oppositeCrossingTangle ∪ zeroSmoothing ∪ inftySmoothing →
        J (φ p) = p)
    (hout : ∀ y ∈ (Lp : Set E3) \ φ '' standardBall, J y ∉ crossBox)
    (hcol : ∀ i s, b i (s, 0) ∉ φ '' standardBall →
      5 / 2 < |J (b i (s, 0)) 0| ∨ 5 / 2 < |J (b i (s, 0)) 1|)
    (hb' : IsBandFamily 𝓘(ℝ, E3) fun i p => J (b i p)) {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (coreLink (fun i p => J (b i p)) hb')) :
    Lp.IsotopicB (Lp.map J) ∧ Lm.IsotopicB (Lm.map J) ∧ L0.IsotopicB (L0.map J) ∧
      Li.IsotopicB (Li.map J) ∧
      ((Lp.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = bandSet (fun i p => J (b i p)) ∧
      IsStandardCrossing (fun i p => J (b i p)) hb' D 0 1 1 ∧
      SameSideUp (fun i p => J (b i p)) (boxChart 0 1 1) ∧
      ((Lm.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) ∩ boxChart 0 1 1 '' crossBox =
        boxChart 0 1 1 '' (oppositeCrossingTangle ∩ crossBox) ∧
      ((L0.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) ∩ boxChart 0 1 1 '' crossBox =
        boxChart 0 1 1 '' (zeroSmoothing ∩ crossBox) ∧
      ((Li.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) ∩ boxChart 0 1 1 '' crossBox =
        boxChart 0 1 1 '' (inftySmoothing ∩ crossBox) ∧
      bandSet (fun i p => J (b i p)) \ boxChart 0 1 1 '' crossBox =
        ((Lm.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) \ boxChart 0 1 1 '' crossBox ∧
      bandSet (fun i p => J (b i p)) \ boxChart 0 1 1 '' crossBox =
        ((L0.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) \ boxChart 0 1 1 '' crossBox ∧
      bandSet (fun i p => J (b i p)) \ boxChart 0 1 1 '' crossBox =
        ((Li.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) \ boxChart 0 1 1 '' crossBox := by
  obtain ⟨ip, i0, ii, hbs', hstd, hside, h0', hi', ho0', hoi'⟩ :=
    isStandardCrossing_of_isSlide_of_smoothings hφ hb hLp hover hunder hp h0 hi ho0 hoi hJ hfix
      hout hcol hb' hD
  have hfixp : ∀ p ∈ standardBall, p ∈ crossingTangle → J (φ p) = p := fun p hp h =>
    hfix p hp (Or.inl (Or.inl (Or.inl h)))
  have hfixm : ∀ p ∈ standardBall, p ∈ oppositeCrossingTangle → J (φ p) = p := fun p hp h =>
    hfix p hp (Or.inl (Or.inl (Or.inr h)))
  have hcm : ((Lm.map J : FramedLink 𝓘(ℝ, E3) E3) : Set E3) = J '' (Lm : Set E3) :=
    hJ.coe_map Lm
  have hbs : bandSet (fun i p => J (b i p)) = J '' (Lp : Set E3) := by
    rw [bandSet_comp J b, hLp]
  have houtm : ∀ y ∈ (Lm : Set E3) \ φ '' standardBall, J y ∉ crossBox := by
    rw [← hom]
    exact hout
  have hpm : ∀ p, p ∉ crossBox → (p ∈ crossingTangle ↔ p ∈ oppositeCrossingTangle) :=
    fun p hp' => (mem_crossingTangle_iff_of_notMem_crossBox hp').trans
      (mem_oppositeCrossingTangle_iff_of_notMem_crossBox hp').symm
  refine ⟨ip, hJ.2.2.2.1 Lm, i0, ii, hbs', hstd, hside, ?_, h0', hi', ?_, ho0', hoi'⟩
  · rw [image_boxChart_zero_one_one, image_boxChart_zero_one_one, hcm]
    exact image_inter_crossBox hm hfixm houtm
  · rw [image_boxChart_zero_one_one, hbs, hcm]
    exact Subset.antisymm
      (image_diff_crossBox_subset hp hm hfixp hfixm hom fun p hp' h => (hpm p hp').1 h)
      (image_diff_crossBox_subset hm hp hfixm hfixp hom.symm fun p hp' h => (hpm p hp').2 h)

end KauffmanSphere

end Skein
