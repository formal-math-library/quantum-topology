/-
The maps of space that carry the closure of a vertical strand to a round circle.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Profile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The maps that round the closure of a vertical strand

Five parameters move the closure of a vertical strand: `c` straightens the crossing, and undoes
the full turn of the framing against it, `e` turns the framing towards the inner normal of the
plane loop, `f` to the normal of the plane, `b` makes the loop round and `a` turns the plane
horizontal.  The map `push` moves the loop by `target` and carries the framing `framing` of the
loop to `newFraming`; a coordinate `along` across the loop, which vanishes on it and grows at unit
speed along the framing, separates the two.

## Main definitions

* `RibbonDiagramB.UnknotLoop.push`: the map of space for the five parameters.

## Main results

* `RibbonDiagramB.UnknotLoop.fderiv_push`: its derivative on the loop.
-/

open Set RibbonGraphB Filter Topology
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-- The indicator, near the two strands, of the strand that runs upwards. -/
def upward (p : ℝ × ℝ × ℝ) : ℝ :=
  smoothStep (-(1 / 32)) (1 / 32)
    ((p.1 - 1 / 2) * crossOffset p.2.2 + (p.2.1 - 1 / 2) * crossSide p.2.2)

/-- The first coordinate of the framing of the closure. -/
def framingX (p : ℝ × ℝ × ℝ) : ℝ :=
  upward p * (Real.cos (2 * Real.pi * twistStep p.2.2) - 1) + 1

/-- The second coordinate of the framing of the closure. -/
def framingY (p : ℝ × ℝ × ℝ) : ℝ :=
  upward p * (Real.sin (2 * Real.pi * twistStep p.2.2) / 2)

/-- The framing of the closure, extended to space. -/
def framing (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (framingX p, framingY p, 0)

/-- The coordinate across the loop along its framing. -/
def along (p : ℝ × ℝ × ℝ) : ℝ :=
  ((p.1 - 1 / 2 - (2 * upward p - 1) * crossOffset p.2.2) * framingX p +
      (p.2.1 - 1 / 2 - (2 * upward p - 1) * crossSide p.2.2) * framingY p) /
    guard (1 / 4) (framingX p ^ 2 + framingY p ^ 2)

/-- The first coordinate of the new framing on the downward strand. -/
def downX (c z : ℝ) : ℝ :=
  (1 - c) + c * Real.sin (Real.pi * crossStep z) / 2

/-- The second coordinate of the new framing on the downward strand. -/
def downY (c z : ℝ) : ℝ :=
  c * Real.cos (Real.pi * crossStep z) / 2

/-- The new framing on the upward strand, before its turn by the angle `turnAngle`. -/
def upTwist (c z : ℝ) : ℝ × ℝ :=
  (downX c z * Real.cos (2 * Real.pi * twistStep z) -
      downY c z * ((1 + c) / 2 * Real.sin (2 * Real.pi * twistStep z)),
    downX c z * ((1 + c) / 2 * Real.sin (2 * Real.pi * twistStep z)) +
      downY c z * Real.cos (2 * Real.pi * twistStep z))

/-- The angle by which the framing of the upward strand is turned in the proportion `c`. -/
def turnAngle (c z : ℝ) : ℝ :=
  Real.pi * c * (crossStep z - twistStep z)

/-- The first coordinate of the new framing on the upward strand. -/
def upX (c z : ℝ) : ℝ :=
  (upTwist c z).1 * Real.cos (turnAngle c z) - (upTwist c z).2 * Real.sin (turnAngle c z)

/-- The second coordinate of the new framing on the upward strand. -/
def upY (c z : ℝ) : ℝ :=
  (upTwist c z).1 * Real.sin (turnAngle c z) + (upTwist c z).2 * Real.cos (turnAngle c z)

/-- The first coordinate of the new framing in the stage `c`. -/
def horizontalX (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  downX c p.2.2 + upward p * (upX c p.2.2 - downX c p.2.2)

/-- The second coordinate of the new framing in the stage `c`. -/
def horizontalY (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  downY c p.2.2 + upward p * (upY c p.2.2 - downY c p.2.2)

/-- The new framing, before the plane of the loop is turned. -/
def planeFraming (c e f : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - f) • ((1 - e) • (horizontalX c p, horizontalY c p, (0 : ℝ)) +
      e • (-flatX c p, (0 : ℝ), -(p.2.2 - 5 / 8))) +
    f • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))

/-- The rotation of space about the first axis by the angle `a π / 2`. -/
def tilt (a : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, Real.cos (Real.pi * a / 2) * v.2.1 + Real.sin (Real.pi * a / 2) * v.2.2,
    -Real.sin (Real.pi * a / 2) * v.2.1 + Real.cos (Real.pi * a / 2) * v.2.2)

/-- The factor by which the point is moved along its ray in the proportion `b`. -/
def radial (c b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - b) + b / (4 * Real.sqrt (guard (1 / 128) (flatX c p ^ 2 + (p.2.2 - 5 / 8) ^ 2)))

/-- The moved point, for the parameters `c`, `b`, `a`. -/
def target (c b a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2, 1 / 2, 5 / 8 - a / 8) : ℝ × ℝ × ℝ) +
    tilt a (radial c b p * flatX c p, flatY c p, radial c b p * (p.2.2 - 5 / 8))

/-- The new framing. -/
def newFraming (c e f a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  tilt a (planeFraming c e f p)

/-- The map of space for the parameters `c`, `e`, `f`, `b`, `a`. -/
def push (c e f b a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  target c b a (p - along p • framing p) + along p • newFraming c e f a p

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ × ℝ × ℝ}
  {c e f b a : E → ℝ}

theorem _root_.ContDiff.unknotLoop_height (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (g x).2.2 :=
  contDiff_snd.comp (contDiff_snd.comp hg)

theorem contDiff_upward : ContDiff ℝ ∞ upward := by
  have hb := contDiff_crossOffset
  have he := contDiff_crossSide
  exact (contDiff_smoothStep _ _).comp
    (((contDiff_fst.sub contDiff_const).mul (hb.comp (contDiff_snd.comp contDiff_snd))).add
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).mul
        (he.comp (contDiff_snd.comp contDiff_snd))))

theorem contDiff_framingX : ContDiff ℝ ∞ framingX := by
  have := contDiff_upward
  have := contDiff_twistStep
  unfold framingX
  fun_prop

theorem contDiff_framingY : ContDiff ℝ ∞ framingY := by
  have := contDiff_upward
  have := contDiff_twistStep
  unfold framingY
  fun_prop

theorem contDiff_framing : ContDiff ℝ ∞ framing :=
  contDiff_framingX.prodMk (contDiff_framingY.prodMk contDiff_const)

theorem contDiff_along : ContDiff ℝ ∞ along := by
  have := contDiff_upward
  have := contDiff_framingX
  have := contDiff_framingY
  have := contDiff_crossOffset
  have := contDiff_crossSide
  have hden : ContDiff ℝ ∞ fun p => guard (1 / 4) (framingX p ^ 2 + framingY p ^ 2) :=
    (contDiff_guard _).comp ((contDiff_framingX.pow 2).add (contDiff_framingY.pow 2))
  refine ContDiff.div ?_ hden fun p => (guard_pos (by norm_num) (by positivity)).ne'
  fun_prop

theorem _root_.ContDiff.unknotLoop_flatX (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => flatX (c x) (g x) := by
  have hb := contDiff_crossOffset.comp hg.unknotLoop_height
  have he := contDiff_crossSide.comp hg.unknotLoop_height
  have hn : ∀ x, 8 * (crossOffset (g x).2.2 ^ 2 + crossSide (g x).2.2 ^ 2) ≠ 0 := fun x => by
    have := sixteenth_le_normSq (g x).2.2
    positivity
  have hq := hb.div (contDiff_const.mul ((hb.pow 2).add (he.pow 2))) hn
  have hr := he.neg.div (contDiff_const.mul ((hb.pow 2).add (he.pow 2))) hn
  exact (((contDiff_const.sub hc).add (hc.mul hq)).mul (hg.fst.sub contDiff_const)).sub
    ((hc.mul hr).mul (hg.snd.fst.sub contDiff_const))

theorem _root_.ContDiff.unknotLoop_flatY (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => flatY (c x) (g x) := by
  have hb := contDiff_crossOffset.comp hg.unknotLoop_height
  have he := contDiff_crossSide.comp hg.unknotLoop_height
  have hn : ∀ x, 8 * (crossOffset (g x).2.2 ^ 2 + crossSide (g x).2.2 ^ 2) ≠ 0 := fun x => by
    have := sixteenth_le_normSq (g x).2.2
    positivity
  have hq := hb.div (contDiff_const.mul ((hb.pow 2).add (he.pow 2))) hn
  have hr := he.neg.div (contDiff_const.mul ((hb.pow 2).add (he.pow 2))) hn
  exact (((contDiff_const.sub hc).add (hc.mul hq)).mul (hg.snd.fst.sub contDiff_const)).add
    ((hc.mul hr).mul (hg.fst.sub contDiff_const))

theorem _root_.ContDiff.unknotLoop_radial (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => radial (c x) (b x) (g x) := by
  have hq : ContDiff ℝ ∞ fun x =>
      guard (1 / 128) (flatX (c x) (g x) ^ 2 + ((g x).2.2 - 5 / 8) ^ 2) :=
    (contDiff_guard _).comp
      (((hc.unknotLoop_flatX hg).pow 2).add ((hg.unknotLoop_height.sub contDiff_const).pow 2))
  have hpos : ∀ x, 0 < guard (1 / 128) (flatX (c x) (g x) ^ 2 + ((g x).2.2 - 5 / 8) ^ 2) :=
    fun x => guard_pos (by norm_num) (by positivity)
  exact (contDiff_const.sub hb).add
    (hb.div (contDiff_const.mul (hq.sqrt fun x => (hpos x).ne'))
      fun x => mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 (hpos x)))

theorem _root_.ContDiff.unknotLoop_tilt (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => tilt (a x) (g x) := by
  unfold tilt
  fun_prop

theorem _root_.ContDiff.unknotLoop_target (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => target (c x) (b x) (a x) (g x) :=
  (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.sub (ha.div_const _)))).add
    (ha.unknotLoop_tilt
      (((hc.unknotLoop_radial hb hg).mul (hc.unknotLoop_flatX hg)).prodMk
        ((hc.unknotLoop_flatY hg).prodMk
          ((hc.unknotLoop_radial hb hg).mul (hg.unknotLoop_height.sub contDiff_const)))))

theorem _root_.ContDiff.unknotLoop_newFraming (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => newFraming (c x) (e x) (f x) (a x) (g x) := by
  have hz := hg.unknotLoop_height
  have hs := contDiff_crossStep.comp hz
  have ht := contDiff_twistStep.comp hz
  have hu := contDiff_upward.comp hg
  have hX : ContDiff ℝ ∞ fun x => horizontalX (c x) (g x) := by
    simp only [horizontalX, upX, upTwist, downX, downY, turnAngle]
    simp only [Function.comp_def] at hs ht hu
    fun_prop
  have hY : ContDiff ℝ ∞ fun x => horizontalY (c x) (g x) := by
    simp only [horizontalY, upY, upTwist, downX, downY, turnAngle]
    simp only [Function.comp_def] at hs ht hu
    fun_prop
  exact ha.unknotLoop_tilt
    (((contDiff_const.sub hf).smul
      (((contDiff_const.sub he).smul (hX.prodMk (hY.prodMk (contDiff_const (c := (0 : ℝ)))))).add
        (he.smul ((hc.unknotLoop_flatX hg).neg.prodMk
          ((contDiff_const (c := (0 : ℝ))).prodMk (hz.sub contDiff_const).neg))))).add
      (hf.smul (contDiff_const (c := (((0 : ℝ), (-1 : ℝ), (0 : ℝ)))))))

theorem _root_.ContDiff.unknotLoop_push (hc : ContDiff ℝ ∞ c) (he : ContDiff ℝ ∞ e)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => push (c x) (e x) (f x) (b x) (a x) (g x) :=
  (hc.unknotLoop_target hb ha
      (hg.sub ((contDiff_along.comp hg).smul (contDiff_framing.comp hg)))).add
    ((contDiff_along.comp hg).smul (hc.unknotLoop_newFraming he hf ha hg))

theorem contDiff_target (c b a : ℝ) : ContDiff ℝ ∞ (target c b a) :=
  contDiff_const.unknotLoop_target contDiff_const contDiff_const contDiff_id

end Smooth

/-! ### The start -/

theorem radial_zero (c : ℝ) (p : ℝ × ℝ × ℝ) : radial c 0 p = 1 := by
  simp [radial]

theorem tilt_zero (v : ℝ × ℝ × ℝ) : tilt 0 v = v := by
  simp [tilt]

theorem target_zero (c : ℝ) (p : ℝ × ℝ × ℝ) :
    target c 0 0 p = (1 / 2 + flatX c p, 1 / 2 + flatY c p, p.2.2) := by
  simp [target, tilt_zero, radial_zero]

/-- At the start the new framing is the framing. -/
theorem newFraming_zero (p : ℝ × ℝ × ℝ) : newFraming 0 0 0 0 p = framing p := by
  simp only [newFraming, tilt_zero, planeFraming, horizontalX, horizontalY, upX, upY, upTwist,
    downX, downY, turnAngle, framing, framingX, framingY]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring_nf <;> simp

theorem push_zero (p : ℝ × ℝ × ℝ) : push 0 0 0 0 0 p = p := by
  have ht : ∀ q : ℝ × ℝ × ℝ, target 0 0 0 q = q := fun q => by
    rw [target_zero]
    simp [flatX, flatY, mulRe, mulIm]
  rw [push, newFraming_zero, ht, sub_add_cancel]

/-! ### The derivative on the loop -/

/-- The derivative, where `l` vanishes, of a map that shifts by `l` times a field before a map and
adds `l` times another field after it. -/
theorem fderiv_shift {G N T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {l : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p) (hN : DifferentiableAt ℝ N p) (hT : DifferentiableAt ℝ T p)
    (hl : DifferentiableAt ℝ l p) (h0 : l p = 0) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x => G (x - l x • N x) + l x • T x) p v =
      fderiv ℝ G p (v - fderiv ℝ l p v • N p) + fderiv ℝ l p v • T p := by
  have h1 : HasFDerivAt (fun x => x - l x • N x)
      (ContinuousLinearMap.id ℝ _ - (fderiv ℝ l p).smulRight (N p)) p := by
    refine ((hasFDerivAt_id p).sub (hl.hasFDerivAt.smul hN.hasFDerivAt)).congr_fderiv ?_
    simp [h0]
  have h2 : HasFDerivAt (fun x => l x • T x) ((fderiv ℝ l p).smulRight (T p)) p := by
    refine (hl.hasFDerivAt.smul hT.hasFDerivAt).congr_fderiv ?_
    simp [h0]
  have hG' : HasFDerivAt G (fderiv ℝ G p) (p - l p • N p) := by
    simpa [h0] using hG.hasFDerivAt
  have h := ((hG'.comp p h1).add h2).fderiv
  simp only [Function.comp_def, Pi.add_def] at h
  rw [h]
  simp

/-- At a point where the coordinate across the loop vanishes, the derivative of `push`. -/
theorem fderiv_push (c e f b a : ℝ) {p : ℝ × ℝ × ℝ} (h0 : along p = 0) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (push c e f b a) p v =
      fderiv ℝ (target c b a) p (v - fderiv ℝ along p v • framing p) +
        fderiv ℝ along p v • newFraming c e f a p :=
  fderiv_shift ((contDiff_target c b a).differentiable (by simp) p)
    (contDiff_framing.differentiable (by simp) p)
    (((contDiff_const (c := c)).unknotLoop_newFraming contDiff_const contDiff_const contDiff_const
      contDiff_id).differentiable (by simp) p)
    (contDiff_along.differentiable (by simp) p) h0 v

theorem push_eq_target (c e f b a : ℝ) {p : ℝ × ℝ × ℝ} (h0 : along p = 0) :
    push c e f b a p = target c b a p := by
  simp [push, h0]

/-- The rotation is injective and linear. -/
theorem tilt_add_smul (a x y : ℝ) (v w : ℝ × ℝ × ℝ) :
    tilt a (x • v + y • w) = x • tilt a v + y • tilt a w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [tilt] <;> ring

theorem eq_zero_of_tilt_eq_zero {a : ℝ} {v : ℝ × ℝ × ℝ} (h : tilt a v = 0) : v = 0 := by
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * a / 2)
  simp only [tilt, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · show v.2.1 = 0
    linear_combination Real.cos (Real.pi * a / 2) * h2 - Real.sin (Real.pi * a / 2) * h3 -
      v.2.1 * hcs
  · show v.2.2 = 0
    linear_combination Real.sin (Real.pi * a / 2) * h2 + Real.cos (Real.pi * a / 2) * h3 -
      v.2.2 * hcs

theorem tilt_injective (a : ℝ) : Function.Injective (tilt a) := by
  intro v w h
  have h0 := tilt_add_smul a 1 (-1) v w
  simp only [one_smul, neg_smul, h, add_neg_cancel] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using eq_zero_of_tilt_eq_zero h0)

end RibbonDiagramB.UnknotLoop

end
