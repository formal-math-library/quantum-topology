/-
Flat coordinates on the ring between the two curves of the nice model.
-/
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPlane
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The flat ring

The two curves of the nice model of a slide are nested circles.  The circles between them, with
the two ends of their diameters moving linearly, sweep out the ring between the curves, and the
kept and the old circle cut each of them in two points each.  So the part of the ring outside the
old circle has coordinates in which the four curves are vertical and horizontal segments.

## Main results

* `RefinedNotions.exists_isFlatRing`: the coordinates.
-/

open Set Complex Filter Topology FloerAnalysis FloerAnalysis.HS FloerAnalysis.NiceModel
open scoped ContDiff ComplexConjugate

noncomputable section

namespace RefinedNotions

/-- **Flat coordinates of the ring** between the two curves of the nice model, up to the old
circle: a positive embedding of a window of the rectangle `[0, 2] × [0, 1]` into the thickened
pants in which the kept circle is the lines `1/2` and `1`, the old circle the lines `0` and `2`,
and the two curves are the heights `0` and `1`. -/
structure IsFlatRing (p : PantsShape) (e ε δ : ℝ) (E : ℂ → ℂ) : Prop where
  /-- The coordinates are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ E (Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ))
  /-- They are injective. -/
  injOn : InjOn E (Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ))
  /-- They keep the orientation. -/
  det_pos : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ), 0 < (fderiv ℝ E z).det
  /-- They stay in the thickened pants. -/
  mapsTo : MapsTo E (Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ)) (p.thickened ε)
  /-- The kept circle. -/
  keptForm_eq_zero_iff : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ),
    p.keptForm (E z) = 0 ↔ z.re = 1 / 2 ∨ z.re = 1
  /-- The old circle. -/
  oldForm_eq_zero_iff : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ),
    p.oldForm (E z) = 0 ↔ z.re = 0 ∨ z.re = 2
  /-- The inner curve. -/
  innerForm_eq_zero_iff : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ),
    p.innerForm e (E z) = 0 ↔ z.im = 0
  /-- The outer curve. -/
  outerForm_eq_zero_iff : ∀ z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ),
    p.outerForm e (E z) = 0 ↔ z.im = 1
  /-- The first rectangle is the lower region. -/
  image_lower : E '' (Ioo 0 (1 / 2) ×ℂ Ioo 0 1) = p.planeRegion e .lower
  /-- The second rectangle is the strip inside the kept circle. -/
  image_stripA : E '' (Ioo (1 / 2) 1 ×ℂ Ioo 0 1) = p.planeRegion e .stripA
  /-- The third rectangle is the upper region. -/
  image_upper : E '' (Ioo 1 2 ×ℂ Ioo 0 1) = p.planeRegion e .upper

/-- Flat coordinates on a smaller window. -/
theorem IsFlatRing.mono {p : PantsShape} {e ε δ δ' : ℝ} {E : ℂ → ℂ} (h : IsFlatRing p e ε δ E)
    (hsub : Ioo (-δ') (2 + δ') ×ℂ Ioo (-δ') (1 + δ') ⊆ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ)) :
    IsFlatRing p e ε δ' E where
  contDiffOn := h.contDiffOn.mono hsub
  injOn := h.injOn.mono hsub
  det_pos z hz := h.det_pos z (hsub hz)
  mapsTo := h.mapsTo.mono_left hsub
  keptForm_eq_zero_iff z hz := h.keptForm_eq_zero_iff z (hsub hz)
  oldForm_eq_zero_iff z hz := h.oldForm_eq_zero_iff z (hsub hz)
  innerForm_eq_zero_iff z hz := h.innerForm_eq_zero_iff z (hsub hz)
  outerForm_eq_zero_iff z hz := h.outerForm_eq_zero_iff z (hsub hz)
  image_lower := h.image_lower
  image_stripA := h.image_stripA
  image_upper := h.image_upper

namespace FlatRing

/-! ### A circle and its diameter -/

/-- The point of slope `s` on the circle with diameter `[a, b]`. -/
def slopePoint (a b s : ℝ) : ℂ :=
  ⟨(b + s ^ 2 * a) / (1 + s ^ 2), -((b - a) * s) / (1 + s ^ 2)⟩

/-- The form of another circle there. -/
theorem roundForm_slopePoint (x y a b s : ℝ) : roundForm x y (slopePoint a b s) =
    ((b - x) * (b - y) + s ^ 2 * ((a - x) * (a - y))) / (1 + s ^ 2) := by
  have : 1 + s ^ 2 ≠ 0 := by positivity
  rw [roundForm_eq]
  simp only [slopePoint]
  field_simp
  ring

/-- The slope is read on the point. -/
theorem slopePoint_injective {a b : ℝ} (h : a < b) : Function.Injective (slopePoint a b) := by
  have key : ∀ s, s * ((slopePoint a b s).re - a) = -(slopePoint a b s).im ∧
      (slopePoint a b s).re - a ≠ 0 := by
    intro s
    have h1 : 1 + s ^ 2 ≠ 0 := by positivity
    have h2 : (slopePoint a b s).re - a = (b - a) / (1 + s ^ 2) := by
      simp only [slopePoint]
      field_simp
      ring
    refine ⟨?_, h2 ▸ div_ne_zero (sub_ne_zero.2 h.ne') h1⟩
    rw [h2]
    simp only [slopePoint]
    field_simp
  intro s t hst
  have hs := key s
  have ht := key t
  rw [← hst, ← hs.1] at ht
  exact (mul_right_cancel₀ ht.2 ht.1).symm

/-- Every point of the circle but the left end has a slope. -/
theorem exists_slopePoint {a b : ℝ} {z : ℂ} (hz : roundForm a b z = 0) (ha : a < z.re) :
    ∃ s, slopePoint a b s = z := by
  rw [roundForm_eq] at hz
  have h0 : z.re - a ≠ 0 := by linarith
  refine ⟨-z.im / (z.re - a), ?_⟩
  have hs : (-z.im / (z.re - a)) ^ 2 = (b - z.re) / (z.re - a) := by
    rw [div_pow, neg_sq, show z.im ^ 2 = (z.re - a) * (b - z.re) by linarith]
    field_simp
  have hb : b - a ≠ 0 := by nlinarith [sq_nonneg z.im]
  have h1 : 1 + (b - z.re) / (z.re - a) = (b - a) / (z.re - a) := by
    field_simp
    ring
  apply Complex.ext
  · simp only [slopePoint]
    rw [hs, h1]
    field_simp
    ring
  · simp only [slopePoint]
    rw [hs, h1]
    field_simp

/-! ### Four levels -/

/-- Between the levels `-B`, `-A`, `A`, `B`, with `0 < A < B`, runs a smooth function that
increases in `l` and takes them at `0`, `1 / 2`, `1` and `2`. -/
def levelSlope (A B l : ℝ) : ℝ :=
  -B + (B - A) * (2 * A) / (B + A) * l +
    (B - A - (B - A) * (2 * A) / (B + A) / 2) * Real.smoothTransition (2 * l) +
    (2 * A - (B - A) * (2 * A) / (B + A) / 2) * Real.smoothTransition (2 * l - 1) +
    (B - A - (B - A) * (2 * A) / (B + A)) * Real.smoothTransition (l - 1)

/-- The values at the four points. -/
theorem levelSlope_values (A B : ℝ) : levelSlope A B 0 = -B ∧ levelSlope A B (1 / 2) = -A ∧
    levelSlope A B 1 = A ∧ levelSlope A B 2 = B := by
  have h0 : ∀ x ≤ 0, Real.smoothTransition x = 0 := fun x => Real.smoothTransition.zero_of_nonpos
  have h1 : ∀ x, 1 ≤ x → Real.smoothTransition x = 1 := fun x =>
    Real.smoothTransition.one_of_one_le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold levelSlope
  · rw [h0 (2 * 0) (by norm_num), h0 (2 * 0 - 1) (by norm_num), h0 (0 - 1) (by norm_num)]
    ring
  · rw [h1 (2 * (1 / 2)) (by norm_num), h0 (2 * (1 / 2) - 1) (by norm_num),
      h0 (1 / 2 - 1) (by norm_num)]
    ring
  · rw [h1 (2 * 1) (by norm_num), h1 (2 * 1 - 1) (by norm_num), h0 (1 - 1) (by norm_num)]
    ring
  · rw [h1 (2 * 2) (by norm_num), h1 (2 * 2 - 1) (by norm_num), h1 (2 - 1) (by norm_num)]
    ring

/-- It is a positive multiple of `l` and an increasing function. -/
theorem exists_levelSlope_eq {A B : ℝ} (hA : 0 < A) (hB : A < B) :
    ∃ c > 0, Monotone fun l => levelSlope A B l - c * l := by
  have hpos : 0 < (B - A) * (2 * A) / (B + A) :=
    div_pos (mul_pos (sub_pos.2 hB) (by linarith)) (by linarith)
  have h1 : (B - A) * (2 * A) / (B + A) ≤ B - A := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : (B - A) * (2 * A) / (B + A) ≤ 2 * A := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨_, hpos, fun l m hlm => ?_⟩
  have hT := Real.smoothTransition.monotone
  have t1 := hT (show 2 * l ≤ 2 * m by linarith)
  have t2 := hT (show 2 * l - 1 ≤ 2 * m - 1 by linarith)
  have t3 := hT (show l - 1 ≤ m - 1 by linarith)
  simp only [levelSlope]
  have u1 := mul_le_mul_of_nonneg_left t1
    (show 0 ≤ B - A - (B - A) * (2 * A) / (B + A) / 2 by linarith)
  have u2 := mul_le_mul_of_nonneg_left t2
    (show 0 ≤ 2 * A - (B - A) * (2 * A) / (B + A) / 2 by linarith)
  have u3 := mul_le_mul_of_nonneg_left t3
    (show 0 ≤ B - A - (B - A) * (2 * A) / (B + A) by linarith)
  linarith

/-- It increases. -/
theorem strictMono_levelSlope {A B : ℝ} (hA : 0 < A) (hB : A < B) :
    StrictMono (levelSlope A B) := by
  obtain ⟨c, hc, hm⟩ := exists_levelSlope_eq hA hB
  intro l m hlm
  have h1 := hm hlm.le
  have h2 := mul_lt_mul_of_pos_left hlm hc
  simp only at h1
  linarith

/-- It is smooth in all three. -/
theorem contDiffOn_levelSlope {A B : ℂ → ℝ} {U : Set ℂ} (hA : ContDiffOn ℝ ∞ A U)
    (hB : ContDiffOn ℝ ∞ B U) (h : ∀ z ∈ U, B z + A z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => levelSlope (A z) (B z) z.re) U := by
  have hre : ContDiffOn ℝ ∞ (fun z : ℂ => z.re) U := reCLM.contDiff.contDiffOn
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have he : ContDiffOn ℝ ∞ (fun z => (B z - A z) * (2 * A z) / (B z + A z)) U :=
    ((hB.sub hA).mul (contDiffOn_const.mul hA)).div (hB.add hA) h
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => Real.smoothTransition (2 * z.re)) U :=
    hT.comp_contDiffOn (contDiffOn_const.mul hre)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => Real.smoothTransition (2 * z.re - 1)) U :=
    hT.comp_contDiffOn ((contDiffOn_const.mul hre).sub contDiffOn_const)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℂ => Real.smoothTransition (z.re - 1)) U :=
    hT.comp_contDiffOn (hre.sub contDiffOn_const)
  exact ((((hB.neg.add (he.mul hre)).add (((hB.sub hA).sub (he.div_const 2)).mul h1))).add
    (((contDiffOn_const.mul hA).sub (he.div_const 2)).mul h2)).add (((hB.sub hA).sub he).mul h3)

/-- A strictly increasing function with the values `-A` and `A` at `x` and `y` is smaller than `A`
in size exactly between them. -/
theorem sq_lt_sq_iff_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) {x y A : ℝ} (hA : 0 < A)
    (hx : f x = -A) (hy : f y = A) (l : ℝ) :
    (f l ^ 2 < A ^ 2 ↔ x < l ∧ l < y) ∧ (f l ^ 2 = A ^ 2 ↔ l = x ∨ l = y) := by
  constructor
  · rw [sq_lt_sq, abs_of_pos hA, abs_lt]
    nth_rw 1 [← hx]
    rw [hf.lt_iff_lt]
    nth_rw 1 [← hy]
    rw [hf.lt_iff_lt]
  · rw [sq_eq_sq_iff_eq_or_eq_neg, ← hx, hf.injective.eq_iff, or_comm]
    nth_rw 1 [← hy]
    rw [hf.injective.eq_iff]

/-! ### The derivative of a moving point -/

/-- The determinant of a map of the plane with given coordinates. -/
theorem det_fderiv_mk {X Y : ℂ → ℝ} {P Q : ℂ →L[ℝ] ℝ} {z : ℂ} (hX : HasFDerivAt X P z)
    (hY : HasFDerivAt Y Q z) :
    (fderiv ℝ (fun w => (⟨X w, Y w⟩ : ℂ)) z).det = P 1 * Q I - Q 1 * P I := by
  have hE := ((ofRealCLM.hasFDerivAt.comp z hX).add
    ((ofRealCLM.hasFDerivAt.comp z hY).mul_const I)).congr_of_eventuallyEq
      (f₁ := fun w => (⟨X w, Y w⟩ : ℂ))
      (Eventually.of_forall fun w => by simp [Complex.mk_eq_add_mul_I])
  rw [hE.fderiv, det_eq_im_conj_mul]
  simp
  ring

/-- The determinant of the point of slope `σ` on a moving circle. -/
theorem det_fderiv_slopePoint {a b : ℝ → ℝ} {a' b' : ℝ} {σ : ℂ → ℝ} {z : ℂ}
    (hσ : DifferentiableAt ℝ σ z) (ha : HasDerivAt a a' z.im) (hb : HasDerivAt b b' z.im) :
    (fderiv ℝ (fun w => slopePoint (a w.im) (b w.im) (σ w)) z).det =
      fderiv ℝ σ z 1 * ((b z.im - a z.im) * (b' - σ z ^ 2 * a') / (1 + σ z ^ 2) ^ 2) := by
  have him : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  have hA := ha.comp_hasFDerivAt z him
  have hB := hb.comp_hasFDerivAt z him
  have hs := hσ.hasFDerivAt
  have hne : 1 + σ z ^ 2 ≠ 0 := by positivity
  have hR := (hasDerivAt_inv hne).comp_hasFDerivAt z ((hs.pow 2).const_add 1)
  have h := det_fderiv_mk ((hB.add ((hs.pow 2).mul hA)).mul hR) ((((hB.sub hA).mul hs).neg).mul hR)
  refine (congrArg (fun f => (fderiv ℝ f z).det) (funext fun w => ?_)).trans (h.trans ?_)
  · simp [slopePoint, div_eq_mul_inv]
  · simp only [add_apply, smul_apply,
      neg_apply, sub_apply, Function.comp_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, imCLM_apply, one_im, I_im,
      smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

/-! ### The circles between the two curves -/

section

variable (p : PantsShape) (e : ℝ)

/-- The left end of the circle at height `h`. -/
def ringLeft (h : ℝ) : ℝ := p.oldRight - e - h * (p.oldRight - p.oldLeft - 2 * e)

/-- The right end of the circle at height `h`. -/
def ringRight (h : ℝ) : ℝ := p.keptRight - 2 * e + h * e

/-- The heights at which the left end is in the old and the right end in the kept circle. -/
def ringHeights : Set ℝ := {h | (p.oldLeft < ringLeft p e h ∧ ringLeft p e h < p.oldRight) ∧
  p.keptLeft < ringRight p e h ∧ ringRight p e h < p.keptRight}

/-- The slope of the upper crossing with the kept circle. -/
def keptSlope (h : ℝ) : ℝ := √((ringRight p e h - p.keptLeft) * (p.keptRight - ringRight p e h) /
  ((p.keptLeft - ringLeft p e h) * (p.keptRight - ringLeft p e h)))

/-- The slope of the upper crossing with the old circle. -/
def oldSlope (h : ℝ) : ℝ := √((ringRight p e h - p.oldLeft) * (ringRight p e h - p.oldRight) /
  ((ringLeft p e h - p.oldLeft) * (p.oldRight - ringLeft p e h)))

/-- **The flat coordinates of the ring**: on the circle at height `im z` the point whose slope
runs through those of the four crossings. -/
def ringMap (z : ℂ) : ℂ := slopePoint (ringLeft p e z.im) (ringRight p e z.im)
  (levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re)

variable {p e}

/-- The inner curve has height `0` and the outer one height `1`. -/
theorem ringForm_eq : p.innerForm e = roundForm (ringLeft p e 0) (ringRight p e 0) ∧
    p.outerForm e = roundForm (ringLeft p e 1) (ringRight p e 1) := by
  unfold PantsShape.innerForm PantsShape.outerForm ringLeft ringRight
  constructor <;> congr 1 <;> ring

/-- The heights are open. -/
theorem isOpen_ringHeights : IsOpen (ringHeights p e) := by
  have hl : Continuous (ringLeft p e) := by unfold ringLeft; fun_prop
  have hr : Continuous (ringRight p e) := by unfold ringRight; fun_prop
  exact ((isOpen_lt continuous_const hl).inter (isOpen_lt hl continuous_const)).inter
    ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))

/-- The heights of the ring are among them. -/
theorem Icc_subset_ringHeights {ε : ℝ} (hp : p.IsPictureSmall e ε) :
    Icc 0 1 ⊆ ringHeights p e := by
  have := hp.pos; have := hp.old; have := hp.kept
  intro h hh
  have h1 : 0 ≤ h * (p.oldRight - p.oldLeft - 2 * e) := mul_nonneg hh.1 (by linarith)
  have h2 : h * (p.oldRight - p.oldLeft - 2 * e) ≤ p.oldRight - p.oldLeft - 2 * e :=
    mul_le_of_le_one_left (by linarith) hh.2
  have h3 : 0 ≤ h * e := mul_nonneg hh.1 hp.pos.le
  have h4 : h * e ≤ e := mul_le_of_le_one_left hp.pos.le hh.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ringLeft, ringRight] <;> linarith

variable {h : ℝ} (hh : h ∈ ringHeights p e)
include hh

/-- The kept form on a circle. -/
theorem exists_keptForm_slopePoint (s : ℝ) : ∃ c > 0,
    p.keptForm (slopePoint (ringLeft p e h) (ringRight p e h) s) =
      c * (s ^ 2 - keptSlope p e h ^ 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
  have h5 := p.oldRight_lt
  have hD : 0 < (p.keptLeft - ringLeft p e h) * (p.keptRight - ringLeft p e h) :=
    mul_pos (by linarith) (by linarith)
  have hN : 0 < (ringRight p e h - p.keptLeft) * (p.keptRight - ringRight p e h) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨(p.keptLeft - ringLeft p e h) * (p.keptRight - ringLeft p e h) / (1 + s ^ 2),
    by positivity, ?_⟩
  rw [PantsShape.keptForm, roundForm_slopePoint, keptSlope, Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination mul_div_cancel₀
    ((ringRight p e h - p.keptLeft) * (p.keptRight - ringRight p e h)) hD.ne'

/-- The old form on a circle. -/
theorem exists_oldForm_slopePoint (s : ℝ) : ∃ c > 0,
    p.oldForm (slopePoint (ringLeft p e h) (ringRight p e h) s) =
      c * (oldSlope p e h ^ 2 - s ^ 2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
  have h5 := p.oldRight_lt
  have hD : 0 < (ringLeft p e h - p.oldLeft) * (p.oldRight - ringLeft p e h) :=
    mul_pos (by linarith) (by linarith)
  have hN : 0 < (ringRight p e h - p.oldLeft) * (ringRight p e h - p.oldRight) :=
    mul_pos (by linarith) (by linarith)
  refine ⟨(ringLeft p e h - p.oldLeft) * (p.oldRight - ringLeft p e h) / (1 + s ^ 2),
    by positivity, ?_⟩
  rw [PantsShape.oldForm, roundForm_slopePoint, oldSlope, Real.sq_sqrt (by positivity)]
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination -mul_div_cancel₀
    ((ringRight p e h - p.oldLeft) * (ringRight p e h - p.oldRight)) hD.ne'

/-- The slopes of the crossings are in order. -/
theorem keptSlope_pos_lt : 0 < keptSlope p e h ∧ keptSlope p e h < oldSlope p e h := by
  obtain ⟨c, hc, hk⟩ := exists_keptForm_slopePoint hh (keptSlope p e h)
  obtain ⟨c', hc', ho⟩ := exists_oldForm_slopePoint hh (keptSlope p e h)
  constructor
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
    have h5 := p.oldRight_lt
    exact Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith)))
  · rw [sub_self, mul_zero] at hk
    have : 0 < p.oldForm (slopePoint (ringLeft p e h) (ringRight p e h) (keptSlope p e h)) :=
      not_le.1 fun hle => (PantsShape.keptForm_pos hle).ne' hk
    rw [ho] at this
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by nlinarith)

/-- The form of the circle at another height. -/
theorem exists_ringForm_slopePoint {ε : ℝ} (hp : p.IsPictureSmall e ε) {k : ℝ}
    (hk : k ∈ ringHeights p e) (s : ℝ) : ∃ c > 0,
    roundForm (ringLeft p e k) (ringRight p e k)
      (slopePoint (ringLeft p e h) (ringRight p e h) s) = c * (h - k) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hk
  have h5 := p.oldRight_lt
  have := hp.pos; have := hp.old
  refine ⟨(e * (ringRight p e h - ringLeft p e k) +
    s ^ 2 * ((p.oldRight - p.oldLeft - 2 * e) * (ringRight p e k - ringLeft p e h))) /
      (1 + s ^ 2), ?_, ?_⟩
  · have u1 : 0 < e * (ringRight p e h - ringLeft p e k) := mul_pos hp.pos (by linarith)
    have u2 : 0 < (p.oldRight - p.oldLeft - 2 * e) * (ringRight p e k - ringLeft p e h) :=
      mul_pos (by linarith) (by linarith)
    positivity
  · have : 1 + s ^ 2 ≠ 0 := by positivity
    rw [roundForm_slopePoint]
    have e1 : ringRight p e h - ringRight p e k = e * (h - k) := by
      simp only [ringRight]; ring
    have e2 : ringLeft p e h - ringLeft p e k =
        -((p.oldRight - p.oldLeft - 2 * e) * (h - k)) := by
      simp only [ringLeft]; ring
    rw [e1, e2]
    ring

/-- The signs of the forms in the flat coordinates. -/
theorem ringMap_signs {ε : ℝ} (hp : p.IsPictureSmall e ε) {z : ℂ} (hz : z.im = h) :
    ((p.keptForm (ringMap p e z) < 0 ↔ 1 / 2 < z.re ∧ z.re < 1) ∧
      (p.keptForm (ringMap p e z) = 0 ↔ z.re = 1 / 2 ∨ z.re = 1)) ∧
    ((0 < p.oldForm (ringMap p e z) ↔ 0 < z.re ∧ z.re < 2) ∧
      (p.oldForm (ringMap p e z) = 0 ↔ z.re = 0 ∨ z.re = 2)) ∧
    ((0 < p.innerForm e (ringMap p e z) ↔ 0 < z.im) ∧
      (p.innerForm e (ringMap p e z) = 0 ↔ z.im = 0)) ∧
    ((p.outerForm e (ringMap p e z) < 0 ↔ z.im < 1) ∧
      (p.outerForm e (ringMap p e z) = 0 ↔ z.im = 1)) ∧
    (z.re < 1 / 2 → 0 < (ringMap p e z).im) ∧ (1 < z.re → (ringMap p e z).im < 0) := by
  subst hz
  obtain ⟨hA, hB⟩ := keptSlope_pos_lt hh
  have hmono := strictMono_levelSlope hA hB
  obtain ⟨v0, v1, v2, v3⟩ := levelSlope_values (keptSlope p e z.im) (oldSlope p e z.im)
  obtain ⟨k1, k2⟩ := sq_lt_sq_iff_of_strictMono hmono hA v1 v2 z.re
  obtain ⟨o1, o2⟩ := sq_lt_sq_iff_of_strictMono hmono (hA.trans hB) v0 v3 z.re
  set s := levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re with hs
  have hH := Icc_subset_ringHeights hp
  have hE : ringMap p e z = slopePoint (ringLeft p e z.im) (ringRight p e z.im) s := rfl
  have hab : 0 < ringRight p e z.im - ringLeft p e z.im := by
    linarith [hh.1.2, hh.2.1, p.oldRight_lt]
  obtain ⟨c, hc, hk⟩ := exists_keptForm_slopePoint hh s
  obtain ⟨c', hc', ho⟩ := exists_oldForm_slopePoint hh s
  obtain ⟨b, hb, hi⟩ := exists_ringForm_slopePoint hh hp (hH (left_mem_Icc.2 zero_le_one)) s
  obtain ⟨b', hb', hu⟩ := exists_ringForm_slopePoint hh hp (hH (right_mem_Icc.2 zero_le_one)) s
  rw [ringForm_eq.1, ringForm_eq.2, hE, hi, hu, hk, ho, sub_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hl => ?_, fun hl => ?_⟩
  · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hc, neg_pos, sub_neg, k1]
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, k2]
  · rw [mul_pos_iff_of_pos_left hc', sub_pos, o1]
  · rw [mul_eq_zero, or_iff_right hc'.ne', sub_eq_zero, eq_comm, o2]
  · rw [mul_pos_iff_of_pos_left hb]
  · rw [mul_eq_zero, or_iff_right hb.ne']
  · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hb', neg_pos, sub_neg]
  · rw [mul_eq_zero, or_iff_right hb'.ne', sub_eq_zero]
  · have hs0 : s < -keptSlope p e z.im := v1 ▸ hmono hl
    exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hab (by linarith))) (by positivity)
  · have hs0 : keptSlope p e z.im < s := v2 ▸ hmono hl
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos hab (by linarith))) (by positivity)

end

variable {p : PantsShape} {e : ℝ}

/-- The ends of a diameter are in order. -/
theorem ringLeft_lt_ringRight {h : ℝ} (hh : h ∈ ringHeights p e) :
    0 < ringRight p e h - ringLeft p e h := by
  linarith [hh.1.2, hh.2.1, p.oldRight_lt]

/-- The ends of the diameters are smooth. -/
theorem contDiff_ringEnds : ContDiff ℝ ∞ (fun z : ℂ => ringLeft p e z.im) ∧
    ContDiff ℝ ∞ fun z : ℂ => ringRight p e z.im := by
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := imCLM.contDiff
  unfold ringLeft ringRight
  constructor <;> fun_prop

/-- The slope is smooth. -/
theorem contDiffOn_ringSlope : ContDiffOn ℝ ∞ (fun z : ℂ =>
    levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re) (im ⁻¹' ringHeights p e) := by
  obtain ⟨hl, hr⟩ := contDiff_ringEnds (p := p) (e := e)
  have h5 := p.oldRight_lt
  have key : ∀ z ∈ im ⁻¹' ringHeights p e,
      0 < (p.keptLeft - ringLeft p e z.im) * (p.keptRight - ringLeft p e z.im) ∧
      0 < (ringRight p e z.im - p.keptLeft) * (p.keptRight - ringRight p e z.im) ∧
      0 < (ringLeft p e z.im - p.oldLeft) * (p.oldRight - ringLeft p e z.im) ∧
      0 < (ringRight p e z.im - p.oldLeft) * (ringRight p e z.im - p.oldRight) := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨mul_pos ?_ ?_, mul_pos ?_ ?_, mul_pos ?_ ?_, mul_pos ?_ ?_⟩ <;> linarith
  refine contDiffOn_levelSlope (A := fun z => keptSlope p e z.im)
    (B := fun z => oldSlope p e z.im) ?_ ?_ fun z hz => ?_
  · exact ContDiffOn.sqrt (((hr.sub contDiff_const).mul (contDiff_const.sub hr)).contDiffOn.div
      ((contDiff_const.sub hl).mul (contDiff_const.sub hl)).contDiffOn
      fun z hz => (key z hz).1.ne') fun z hz => (div_pos (key z hz).2.1 (key z hz).1).ne'
  · exact ContDiffOn.sqrt (((hr.sub contDiff_const).mul (hr.sub contDiff_const)).contDiffOn.div
      ((hl.sub contDiff_const).mul (contDiff_const.sub hl)).contDiffOn
      fun z hz => (key z hz).2.2.1.ne') fun z hz =>
        (div_pos (key z hz).2.2.2 (key z hz).2.2.1).ne'
  · obtain ⟨hA, hB⟩ := keptSlope_pos_lt hz
    exact (add_pos (hA.trans hB) hA).ne'

/-- The flat coordinates are smooth. -/
theorem contDiffOn_ringMap : ContDiffOn ℝ ∞ (ringMap p e) (im ⁻¹' ringHeights p e) := by
  have hl := (contDiff_ringEnds (p := p) (e := e)).1.contDiffOn (s := im ⁻¹' ringHeights p e)
  have hr := (contDiff_ringEnds (p := p) (e := e)).2.contDiffOn (s := im ⁻¹' ringHeights p e)
  have hs := contDiffOn_ringSlope (p := p) (e := e)
  have hne : ∀ z ∈ im ⁻¹' ringHeights p e,
      1 + levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re ^ 2 ≠ 0 :=
    fun z _ => by positivity
  have hR := (contDiffOn_const (c := (1 : ℝ))).add (hs.pow 2)
  refine ((ofRealCLM.contDiff.comp_contDiffOn ((hr.add ((hs.pow 2).mul hl)).div hR hne)).add
    ((ofRealCLM.contDiff.comp_contDiffOn (((hr.sub hl).mul hs).neg.div hR hne)).mul
      (contDiffOn_const (c := I)))).congr fun z _ => ?_
  simp [ringMap, slopePoint, Complex.mk_eq_add_mul_I]

/-- They are injective. -/
theorem injOn_ringMap {ε : ℝ} (hp : p.IsPictureSmall e ε) :
    InjOn (ringMap p e) (im ⁻¹' ringHeights p e) := by
  intro z hz w hw hzw
  obtain ⟨c, hc, h1⟩ := exists_ringForm_slopePoint hz hp hw
    (levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re)
  obtain ⟨c', hc', h2⟩ := exists_ringForm_slopePoint hw hp hw
    (levelSlope (keptSlope p e w.im) (oldSlope p e w.im) w.re)
  have him : z.im = w.im := by
    have : roundForm (ringLeft p e w.im) (ringRight p e w.im) (ringMap p e z) = 0 := by
      rw [hzw]
      exact h2.trans (by rw [sub_self, mul_zero])
    have h3 : c * (z.im - w.im) = 0 := h1.symm.trans this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc.ne')
  obtain ⟨hA, hB⟩ := keptSlope_pos_lt hw
  unfold ringMap at hzw
  rw [him] at hzw
  exact Complex.ext ((strictMono_levelSlope hA hB).injective
    (slopePoint_injective (sub_pos.1 (ringLeft_lt_ringRight hw)) hzw)) him

/-- They keep the orientation. -/
theorem det_fderiv_ringMap_pos {ε : ℝ} (hp : p.IsPictureSmall e ε) {z : ℂ}
    (hz : z.im ∈ ringHeights p e) : 0 < (fderiv ℝ (ringMap p e) z).det := by
  have hσ : DifferentiableAt ℝ (fun z : ℂ =>
      levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re) z :=
    (contDiffOn_ringSlope.contDiffAt
      ((isOpen_ringHeights.preimage continuous_im).mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨hA, hB⟩ := keptSlope_pos_lt hz
  obtain ⟨c, hc, hm⟩ := exists_levelSlope_eq hA hB
  have hslope : 0 < fderiv ℝ (fun z : ℂ =>
      levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re) z 1 := by
    have hline : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
      simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have hd := (show HasFDerivAt _ _ (z + ((0 : ℝ) : ℂ)) by
      simpa using hσ.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
    have hd' := hd.sub ((hasDerivAt_id (0 : ℝ)).const_add z.re |>.const_mul c)
    have := hd'.nonneg_of_monotone fun s t hst => by
      simpa using hm (add_le_add_right hst z.re)
    linarith
  have hl : HasDerivAt (ringLeft p e) (-(1 * (p.oldRight - p.oldLeft - 2 * e))) z.im :=
    ((hasDerivAt_id z.im).mul_const _).const_sub _
  have hr : HasDerivAt (ringRight p e) (1 * e) z.im :=
    ((hasDerivAt_id z.im).mul_const e).const_add _
  have h := det_fderiv_slopePoint hσ hl hr
  refine lt_of_lt_of_eq (mul_pos hslope (div_pos (mul_pos (ringLeft_lt_ringRight hz) ?_)
    (by positivity))) h.symm
  have := hp.pos; have := hp.old
  nlinarith [mul_nonneg (sq_nonneg (levelSlope (keptSlope p e z.im) (oldSlope p e z.im) z.re))
    (show 0 ≤ p.oldRight - p.oldLeft - 2 * e by linarith)]

/-- Every point of the ring outside the old circle has flat coordinates. -/
theorem exists_ringMap {ε : ℝ} (hp : p.IsPictureSmall e ε) {w : ℂ} (ho : 0 < p.oldForm w)
    (hi : 0 < p.innerForm e w) (hu : p.outerForm e w < 0) :
    ∃ z ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1, ringMap p e z = w := by
  have hH := Icc_subset_ringHeights hp
  obtain ⟨h, hh, hf⟩ : ∃ h ∈ Ioo (0 : ℝ) 1, roundForm (ringLeft p e h) (ringRight p e h) w = 0 := by
    have hc : ContinuousOn (fun h => roundForm (ringLeft p e h) (ringRight p e h) w) (Icc 0 1) := by
      unfold roundForm ringLeft ringRight
      fun_prop
    rw [ringForm_eq.1] at hi
    rw [ringForm_eq.2] at hu
    exact intermediate_value_Ioo' zero_le_one hc ⟨hu, hi⟩
  have hh' := hH (Ioo_subset_Icc_self hh)
  have hab := ringLeft_lt_ringRight hh'
  have hw : ringLeft p e h < w.re := by
    have hf' := hf
    rw [roundForm_eq] at hf'
    have hle : ringLeft p e h ≤ w.re := by nlinarith [sq_nonneg w.im]
    refine hle.lt_of_ne fun heq => ?_
    rw [← heq, sub_self, zero_mul, zero_add] at hf'
    rw [PantsShape.oldForm, roundForm_eq, hf', ← heq, add_zero] at ho
    exact ho.not_gt (mul_neg_of_pos_of_neg (sub_pos.2 hh'.1.1) (sub_neg.2 hh'.1.2))
  obtain ⟨s, rfl⟩ := exists_slopePoint hf hw
  obtain ⟨c, hc, ho'⟩ := exists_oldForm_slopePoint hh' s
  obtain ⟨hA, hB⟩ := keptSlope_pos_lt hh'
  obtain ⟨v0, -, -, v3⟩ := levelSlope_values (keptSlope p e h) (oldSlope p e h)
  have hs : s ^ 2 < oldSlope p e h ^ 2 := by
    rw [ho', mul_pos_iff_of_pos_left hc] at ho
    linarith
  obtain ⟨l, hl, hls⟩ : ∃ l ∈ Ioo (0 : ℝ) 2,
      levelSlope (keptSlope p e h) (oldSlope p e h) l = s := by
    refine intermediate_value_Ioo zero_le_two (Continuous.continuousOn ?_) ?_
    · unfold levelSlope
      have := Real.smoothTransition.continuous
      fun_prop
    · rw [v0, v3]
      exact abs_lt.1 (abs_of_pos (hA.trans hB) ▸ sq_lt_sq.1 hs)
  exact ⟨⟨l, h⟩, ⟨hl, hh⟩, congrArg _ hls⟩

/-- An open set about a closed rectangle contains a larger one. -/
theorem exists_larger_rectangle {W : Set ℂ} (hW : IsOpen W)
    (h : Icc (0 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 ⊆ W) :
    ∃ δ > 0, Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ) ⊆ W := by
  obtain ⟨r, hr, hrW⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open hW h
  have key : ∀ b : ℝ, 0 ≤ b → ∀ x ∈ Ioo (-(r / 2)) (b + r / 2), ∃ y ∈ Icc 0 b, |x - y| < r / 2 := by
    intro b hb x hx
    rcases lt_or_ge x 0 with h0 | h0
    · exact ⟨0, ⟨le_rfl, hb⟩, by rw [sub_zero, abs_of_neg h0]; linarith [hx.1]⟩
    rcases le_or_gt x b with h1 | h1
    · exact ⟨x, ⟨h0, h1⟩, by simpa using hr⟩
    · exact ⟨b, ⟨hb, le_rfl⟩, by rw [abs_of_pos (by linarith)]; linarith [hx.2]⟩
  refine ⟨r / 2, by positivity, fun z hz => hrW (Metric.mem_thickening_iff.2 ?_)⟩
  obtain ⟨x, hx, hx'⟩ := key 2 zero_le_two z.re hz.1
  obtain ⟨y, hy, hy'⟩ := key 1 zero_le_one z.im hz.2
  refine ⟨⟨x, y⟩, ⟨hx, hy⟩, ?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, sub_im]
  linarith

end FlatRing

open FlatRing

/-- **The ring between the two curves of the nice model has flat coordinates.** -/
theorem exists_isFlatRing {p : PantsShape} {e ε : ℝ} (hp : p.IsPictureSmall e ε) :
    ∃ δ > 0, ∃ E : ℂ → ℂ, IsFlatRing p e ε δ E := by
  have hε : 0 < ε := by
    nlinarith [hp.pos, hp.margin, p.old_lt, p.oldRight_lt, p.kept_lt]
  have hH := Icc_subset_ringHeights hp
  obtain ⟨hA, hB, -, -⟩ := p.continuous_forms e
  have hC : Continuous (roundForm p.outLeft p.outRight) := by unfold roundForm; fun_prop
  have hopen : IsOpen (im ⁻¹' ringHeights p e) := isOpen_ringHeights.preimage continuous_im
  have hout : IsOpen {w | roundForm p.outLeft p.outRight w < ε} := isOpen_lt hC continuous_const
  have hold : IsOpen {w | -ε < p.oldForm w} := isOpen_lt continuous_const hB
  have hkept : IsOpen {w | -ε < p.keptForm w} := isOpen_lt continuous_const hA
  obtain ⟨δ, hδ, hW⟩ := exists_larger_rectangle
    (contDiffOn_ringMap.continuousOn.isOpen_inter_preimage hopen (hout.inter (hold.inter hkept)))
    fun z hz => by
      obtain ⟨-, ⟨o1, o2⟩, ⟨i1, i2⟩, ⟨u1, u2⟩, -⟩ := ringMap_signs (hH hz.2) hp rfl
      have hu : p.outerForm e (ringMap p e z) ≤ 0 :=
        hz.2.2.lt_or_eq.elim (fun h => (u1.2 h).le) fun h => (u2.2 h).le
      have hi : 0 ≤ p.innerForm e (ringMap p e z) :=
        hz.2.1.lt_or_eq.elim (fun h => (i1.2 h).le) fun h => (i2.2 h.symm).ge
      have ho : 0 ≤ p.oldForm (ringMap p e z) :=
        hz.1.1.lt_or_eq.elim (fun h => hz.1.2.lt_or_eq.elim (fun h' => (o1.2 ⟨h, h'⟩).le)
          fun h' => (o2.2 (Or.inr h')).ge) fun h => (o2.2 (Or.inl h.symm)).ge
      exact ⟨hH hz.2, (hp.out_neg (Or.inl hu)).trans hε, (neg_lt_zero.2 hε).trans_le ho,
        hp.neg_lt_keptForm (Or.inr hi)⟩
  have hsign := fun z (hz : z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ)) =>
    ringMap_signs (hW hz).1 hp rfl
  have hbox : ∀ z ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1, z ∈ Ioo (-δ) (2 + δ) ×ℂ Ioo (-δ) (1 + δ) :=
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have himage : ∀ {J : Set ℝ} {R : Set ℂ}, J ⊆ Ioo 0 2 →
      (∀ w ∈ R, 0 < p.oldForm w ∧ 0 < p.innerForm e w ∧ p.outerForm e w < 0) →
      (∀ z ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1, ringMap p e z ∈ R ↔ z.re ∈ J) →
      ringMap p e '' (J ×ℂ Ioo 0 1) = R := by
    intro J R hJ hR h
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (h z ⟨hJ hz.1, hz.2⟩).2 hz.1
    · obtain ⟨h1, h2, h3⟩ := hR w hw
      obtain ⟨z, hz, rfl⟩ := exists_ringMap hp h1 h2 h3
      exact ⟨z, ⟨(h z hz).1 hw, hz.2⟩, rfl⟩
  have hpos : ∀ z ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1, p.outerForm e (ringMap p e z) < 0 ∧
      0 < p.innerForm e (ringMap p e z) ∧ 0 < p.oldForm (ringMap p e z) ∧
      (0 < p.keptForm (ringMap p e z) ↔ z.re < 1 / 2 ∨ 1 < z.re) := fun z hz => by
    obtain ⟨⟨k1, k2⟩, ⟨o1, -⟩, ⟨i1, -⟩, ⟨u1, -⟩, -⟩ := hsign z (hbox z hz)
    refine ⟨u1.2 hz.2.2, i1.2 hz.2.1, o1.2 hz.1, ?_⟩
    rw [← not_le, le_iff_lt_or_eq, k1, k2]
    constructor
    · intro h
      by_contra! h'
      rcases h'.1.lt_or_eq with h1 | h1
      · rcases h'.2.lt_or_eq with h2 | h2
        · exact h (Or.inl ⟨h1, h2⟩)
        · exact h (Or.inr (Or.inr h2))
      · exact h (Or.inr (Or.inl h1.symm))
    · rintro (h | h) (h' | h' | h') <;> linarith
  exact ⟨δ, hδ, ringMap p e, {
    contDiffOn := contDiffOn_ringMap.mono fun z hz => (hW hz).1
    injOn := (injOn_ringMap hp).mono fun z hz => (hW hz).1
    det_pos := fun z hz => det_fderiv_ringMap_pos hp (hW hz).1
    mapsTo := fun z hz => ⟨(hW hz).2.1.le, (hW hz).2.2.1.le, (hW hz).2.2.2.le⟩
    keptForm_eq_zero_iff := fun z hz => (hsign z hz).1.2
    oldForm_eq_zero_iff := fun z hz => (hsign z hz).2.1.2
    innerForm_eq_zero_iff := fun z hz => (hsign z hz).2.2.1.2
    outerForm_eq_zero_iff := fun z hz => (hsign z hz).2.2.2.1.2
    image_lower := himage (Ioo_subset_Ioo_right (by norm_num))
      (fun w hw => ⟨hw.2.2.2.2, hw.2.2.1, hw.2.1⟩) fun z hz => by
        obtain ⟨-, -, -, -, m1, m2⟩ := hsign z (hbox z hz)
        obtain ⟨h1, h2, h3, h4⟩ := hpos z hz
        exact ⟨fun h => ⟨hz.1.1, (h4.1 h.2.2.2.1).resolve_right fun h' => (m2 h').not_gt h.1⟩,
          fun h => ⟨m1 h.2, h1, h2, h4.2 (Or.inl h.2), h3⟩⟩
    image_stripA := himage (Ioo_subset_Ioo (by norm_num) (by norm_num))
      (fun w hw => ⟨not_le.1 fun h => (PantsShape.keptForm_pos h).not_gt hw.1, hw.2.2, hw.2.1⟩)
      fun z hz => by
        obtain ⟨h1, h2, -⟩ := hpos z hz
        exact ⟨fun h => (hsign z (hbox z hz)).1.1.1 h.1,
          fun h => ⟨(hsign z (hbox z hz)).1.1.2 h, h1, h2⟩⟩
    image_upper := himage (Ioo_subset_Ioo_left (by norm_num))
      (fun w hw => ⟨hw.2.2.2.2, hw.2.2.1, hw.2.1⟩) fun z hz => by
        obtain ⟨-, -, -, -, m1, m2⟩ := hsign z (hbox z hz)
        obtain ⟨h1, h2, h3, h4⟩ := hpos z hz
        exact ⟨fun h => ⟨(h4.1 h.2.2.2.1).resolve_left fun h' => (m1 h').not_gt h.1, hz.1.2⟩,
          fun h => ⟨m2 h.1, h1, h2, h4.2 (Or.inr h.1), h3⟩⟩ }⟩

end RefinedNotions
