import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ExchangeArcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The finger and the arc behind it in the plane of a band

A band joins a curve on the line `re = -1` to a parallel copy of the axis of a tube on the line
`re = 1`. In the coordinates `x + i y` of the band the height is `40/9` times the turn in the tube
and the radius `r` lies on the line `re = 1 - d (r - 1)`. The finger is the nearer arc continued to
the side `re = -1`; the tail runs from the copy along the further arc onto the finger.

## Main definitions

* `Canon.arcScale`: a scaling of the tube that puts the middle of the further arc on the circle.
* `Canon.fingerArc`, `Canon.tailArc`: the finger and the tail.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon

/-- The turn cosine turned half a turn. -/
private def oppositeCos (x : ℝ) : ℝ := -cos (2 * π * x)

/-- A scaling of the plane over each point of the axis, `-cos (2π x)` near the turn one half. -/
def arcScale (x : ℝ) : ℝ :=
  1 + smoothTransition ((oppositeCos x - 5 / 6) * 10) * (oppositeCos x - 1)

/-- The shift of the turn beyond the bend: odd, zero on `[-5/2, 5/2]`, then increasing. -/
def tailShift (y : ℝ) : ℝ :=
  ((y - 5 / 2) * smoothTransition (y - 5 / 2) + (y + 5 / 2) * smoothTransition (-y - 5 / 2)) / 20

/-- The share of the side `re = -1` along the finger. -/
def sideShare (y : ℝ) : ℝ := smoothTransition (y ^ 2 - 7)

/-- The turn of the finger. -/
def fingerTurn (y : ℝ) : ℝ := arcTurn y + tailShift y

/-- The turn of the tail. -/
def tailTurn (y : ℝ) : ℝ := 1 / 2 - arcTurn y + tailShift y

/-- The finger. -/
def fingerArc (d y : ℝ) : ℂ :=
  ⟨(1 - sideShare y) * (1 - d * (arcRadius y - 1)) - sideShare y, 40 / 9 * fingerTurn y⟩

/-- The tail. -/
def tailArc (d y : ℝ) : ℂ :=
  ⟨(1 - sideShare y) * (1 - d * (arcScale (tailTurn y) * arcRadius y - 1)) - sideShare y,
    40 / 9 * tailTurn y⟩

lemma contDiff_arcScale : ContDiff ℝ ∞ arcScale := by
  have h : ContDiff ℝ ∞ oppositeCos :=
    (contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
  exact contDiff_const.add ((smoothTransition.contDiff.comp
    ((h.sub contDiff_const).mul contDiff_const)).mul (h.sub contDiff_const))

lemma arcScale_add_one (x : ℝ) : arcScale (x + 1) = arcScale x := by
  simp [arcScale, oppositeCos, mul_add, cos_add_two_pi]

lemma arcScale_neg (x : ℝ) : arcScale (-x) = arcScale x := by
  simp [arcScale, oppositeCos, mul_neg, cos_neg]

lemma arcScale_mem (x : ℝ) : arcScale x ∈ Icc (5 / 6 : ℝ) 1 := by
  unfold arcScale
  have h0 := smoothTransition.nonneg ((oppositeCos x - 5 / 6) * 10)
  have h1 := smoothTransition.le_one ((oppositeCos x - 5 / 6) * 10)
  have hc : oppositeCos x ≤ 1 := neg_le.1 (neg_one_le_cos _)
  refine ⟨?_, by nlinarith⟩
  rcases le_or_gt (oppositeCos x) (5 / 6) with h | h
  · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]; norm_num
  · nlinarith

lemma arcScale_pos (x : ℝ) : 0 < arcScale x := lt_of_lt_of_le (by norm_num) (arcScale_mem x).1

lemma arcScale_eq_one {x : ℝ} (h : -(5 / 6) ≤ cos (2 * π * x)) : arcScale x = 1 := by
  rw [arcScale, smoothTransition.zero_of_nonpos (by unfold oppositeCos; linarith), zero_mul,
    add_zero]

/-- Where the further arc is nearly opposite the turn zero it lies on the scaled circle. -/
lemma arcScale_mul_arcRadius {y : ℝ} (h : 14 / 15 ≤ cos (2 * π * arcTurn y)) :
    arcScale (1 / 2 - arcTurn y) * arcRadius y = 1 := by
  obtain ⟨hc, hs⟩ := arcRadius_mul_cos_sin y
  have hR := arcRadius_pos y
  have hb : arcBend y = 1 := arcBend_eq_one (by
    have : 14 / 15 * arcRadius y ≤ arcBend y := by
      rw [← hc, mul_comm]; exact mul_le_mul_of_nonneg_left h hR.le
    nlinarith [sq_arcRadius y, arcBend_le_one y, arcBend_nonneg y])
  have ho : oppositeCos (1 / 2 - arcTurn y) = cos (2 * π * arcTurn y) := by
    rw [oppositeCos, show 2 * π * (1 / 2 - arcTurn y) = π - 2 * π * arcTurn y by ring,
      cos_pi_sub, neg_neg]
  rw [arcScale, ho, smoothTransition.one_of_one_le (by linarith), one_mul,
    add_sub_cancel, mul_comm, hc, hb]

lemma arcRadius_neg (y : ℝ) : arcRadius (-y) = arcRadius y := by
  have := sq_arcRadius (-y)
  rw [arcBend_neg, neg_sq, ← sq_arcRadius y] at this
  exact (pow_left_inj₀ (arcRadius_pos _).le (arcRadius_pos y).le two_ne_zero).1 this

lemma arcTurn_neg (y : ℝ) : arcTurn (-y) = -arcTurn y := by
  have e : (⟨arcBend (-y), -y⟩ : ℂ) = (starRingEnd ℂ) ⟨arcBend y, y⟩ := by
    rw [arcBend_neg]; rfl
  rw [arcTurn, arcTurn, e, Complex.arg_conj,
    if_neg (Complex.slitPlane_arg_ne_pi (arcPoint_mem_slitPlane y)), neg_div]

/-- In the middle the turn is an arctangent. -/
lemma arcTurn_eq_arctan {y : ℝ} (h : 2 * y ^ 2 ≤ 1) : arcTurn y = arctan y / (2 * π) := by
  have hb := arcBend_eq_one h
  have hlt : |Complex.arg ⟨arcBend y, y⟩| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hb]; exact one_pos))
  have ht := Complex.tan_arg ⟨arcBend y, y⟩
  rw [arcTurn]
  congr 1
  rw [← arctan_tan (abs_lt.1 hlt).1 (abs_lt.1 hlt).2, ht, hb, div_one]

/-- The radius is at most two where the arcs bend. -/
lemma sq_arcRadius_le {y : ℝ} (h : |y| ≤ 1) : arcRadius y ^ 2 ≤ 2 := by
  nlinarith [sq_arcRadius y, arcBend_le_one y, arcBend_nonneg y, sq_abs y, abs_nonneg y]

lemma half_le_sq_arcRadius (y : ℝ) : 1 / 2 ≤ arcRadius y ^ 2 := by
  rcases le_or_gt (2 * y ^ 2) 1 with h | h
  · rw [sq_arcRadius, arcBend_eq_one h]; nlinarith [sq_nonneg y]
  · nlinarith [sq_arcRadius y, sq_nonneg (arcBend y)]

lemma contDiff_tailShift : ContDiff ℝ ∞ tailShift :=
  (((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).add
      ((contDiff_id.add contDiff_const).mul
        (smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)))).div_const _

lemma tailShift_neg (y : ℝ) : tailShift (-y) = -tailShift y := by
  unfold tailShift
  rw [neg_neg, show -y + 5 / 2 = -(y - 5 / 2) by ring, show -y - 5 / 2 = -(y + 5 / 2) by ring]
  ring

lemma tailShift_eq_zero {y : ℝ} (h : |y| ≤ 5 / 2) : tailShift y = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  simp [tailShift, smoothTransition.zero_of_nonpos (x := y - 5 / 2) (by linarith),
    smoothTransition.zero_of_nonpos (x := -y - 5 / 2) (by linarith)]

lemma tailShift_of_ge {y : ℝ} (h : -(5 / 2) ≤ y) :
    tailShift y = (y - 5 / 2) * smoothTransition (y - 5 / 2) / 20 := by
  simp [tailShift, smoothTransition.zero_of_nonpos (x := -y - 5 / 2) (by linarith)]

lemma deriv_tailShift_pos {y : ℝ} (h : 5 / 2 < y) : 0 < deriv tailShift y := by
  have he : tailShift =ᶠ[𝓝 y] fun z => (z - 5 / 2) * smoothTransition (z - 5 / 2) / 20 := by
    filter_upwards [lt_mem_nhds (show -(5 / 2) < y by linarith)] with z hz
    exact tailShift_of_ge hz.le
  have h1 : HasDerivAt (fun z : ℝ => z - 5 / 2) 1 y := (hasDerivAt_id' y).sub_const _
  have h2 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (y - 5 / 2)).hasDerivAt.comp y h1
  have h3 : HasDerivAt (fun z => (z - 5 / 2) * smoothTransition (z - 5 / 2) / 20) _ y :=
    (h1.mul h2).div_const 20
  rw [he.deriv_eq, h3.deriv]
  have := smoothTransition.pos_of_pos (x := y - 5 / 2) (by linarith)
  have := smoothTransition.monotone.deriv_nonneg (x := y - 5 / 2)
  simp only [Function.comp_apply]
  nlinarith

lemma strictMonoOn_tailShift : StrictMonoOn tailShift (Ici (5 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_tailShift.continuous.continuousOn
    fun y hy => deriv_tailShift_pos (by simpa using hy)

lemma tailShift_pos {y : ℝ} (h : 5 / 2 < y) : 0 < tailShift y :=
  (tailShift_eq_zero (y := 5 / 2) (by norm_num)).symm.trans_lt
    (strictMonoOn_tailShift self_mem_Ici h.le h)

lemma tailShift_le {y : ℝ} (h : 5 / 2 ≤ y) : tailShift y ≤ (y - 5 / 2) / 20 := by
  rw [tailShift_of_ge (by linarith)]
  have := smoothTransition.le_one (y - 5 / 2)
  nlinarith

lemma contDiff_sideShare : ContDiff ℝ ∞ sideShare :=
  smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

lemma sideShare_mem (y : ℝ) : sideShare y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma sideShare_eq_zero {y : ℝ} (h : y ^ 2 ≤ 7) : sideShare y = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma sideShare_eq_one {y : ℝ} (h : 8 ≤ y ^ 2) : sideShare y = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma sideShare_neg (y : ℝ) : sideShare (-y) = sideShare y := by simp [sideShare]

lemma contDiff_fingerArc (d : ℝ) : ContDiff ℝ ∞ (fingerArc d) := by
  have hre : ContDiff ℝ ∞ fun y => (fingerArc d y).re :=
    ((contDiff_const.sub contDiff_sideShare).mul (contDiff_const.sub (contDiff_const.mul
      (contDiff_arcRadius.sub contDiff_const)))).sub contDiff_sideShare
  have him : ContDiff ℝ ∞ fun y => (fingerArc d y).im :=
    contDiff_const.mul (contDiff_arcTurn.add contDiff_tailShift)
  convert Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him) using 1
  funext y
  apply Complex.ext <;> simp [fingerArc, fingerTurn]

lemma contDiff_tailTurn : ContDiff ℝ ∞ tailTurn :=
  (contDiff_const.sub contDiff_arcTurn).add contDiff_tailShift

lemma contDiff_tailArc (d : ℝ) : ContDiff ℝ ∞ (tailArc d) := by
  have hre : ContDiff ℝ ∞ fun y => (tailArc d y).re :=
    ((contDiff_const.sub contDiff_sideShare).mul (contDiff_const.sub (contDiff_const.mul
      (((contDiff_arcScale.comp contDiff_tailTurn).mul contDiff_arcRadius).sub
        contDiff_const)))).sub contDiff_sideShare
  have him : ContDiff ℝ ∞ fun y => (tailArc d y).im := contDiff_const.mul contDiff_tailTurn
  convert Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk him) using 1
  funext y
  apply Complex.ext <;> simp [tailArc]

lemma fingerArc_re_neg (d y : ℝ) : (fingerArc d (-y)).re = (fingerArc d y).re := by
  simp [fingerArc, sideShare_neg, arcRadius_neg]

lemma fingerArc_im_neg (d y : ℝ) : (fingerArc d (-y)).im = -(fingerArc d y).im := by
  simp [fingerArc, fingerTurn, arcTurn_neg, tailShift_neg]
  ring

lemma fingerArc_neg (d y : ℝ) : fingerArc d (-y) = (starRingEnd ℂ) (fingerArc d y) :=
  Complex.ext (by simp [fingerArc_re_neg]) (by simp [fingerArc_im_neg])

/-- On the bend the finger is the nearer arc. -/
lemma fingerArc_of_abs_le (d : ℝ) {y : ℝ} (h : |y| ≤ 5 / 2) :
    fingerArc d y = ⟨1 - d * (arcRadius y - 1), 40 / 9 * arcTurn y⟩ := by
  have : y ^ 2 ≤ 7 := by nlinarith [sq_abs y, abs_nonneg y]
  simp [fingerArc, fingerTurn, tailShift_eq_zero h, sideShare_eq_zero this]

/-- On the bend the tail is the further arc. -/
lemma tailArc_of_abs_le (d : ℝ) {y : ℝ} (h : |y| ≤ 5 / 2) : tailArc d y =
    ⟨1 - d * (arcScale (1 / 2 - arcTurn y) * arcRadius y - 1), 40 / 9 * (1 / 2 - arcTurn y)⟩ := by
  have : y ^ 2 ≤ 7 := by nlinarith [sq_abs y, abs_nonneg y]
  simp [tailArc, tailTurn, tailShift_eq_zero h, sideShare_eq_zero this]

/-- From the end of the bend on the tail is the finger. -/
lemma tailArc_eq_fingerArc (d : ℝ) {y : ℝ} (h : 1 ≤ y) : tailArc d y = fingerArc d y := by
  have ht : tailTurn y = fingerTurn y := by
    rw [tailTurn, fingerTurn, arcTurn_of_ge h]; norm_num
  rcases le_or_gt 8 (y ^ 2) with h8 | h8
  · simp [tailArc, fingerArc, sideShare_eq_one h8, ht]
  suffices arcScale (tailTurn y) = 1 by simp [tailArc, fingerArc, ← ht, this]
  refine arcScale_eq_one ?_
  have hx : |tailShift y| ≤ 1 / 20 := by
    rcases le_or_gt y (5 / 2) with h' | h'
    · rw [tailShift_eq_zero (abs_le.2 ⟨by linarith, h'⟩)]; norm_num
    · rw [abs_of_pos (tailShift_pos h')]
      nlinarith [tailShift_le h'.le]
  rw [tailTurn, arcTurn_of_ge h,
    show 2 * π * (1 / 2 - 1 / 4 + tailShift y) = 2 * π * tailShift y + π / 2 by ring,
    cos_add_pi_div_two, neg_le_neg_iff]
  have := abs_sin_le_abs (x := 2 * π * tailShift y)
  rw [abs_mul, abs_mul, abs_two, abs_of_pos pi_pos] at this
  nlinarith [le_abs_self (sin (2 * π * tailShift y)), pi_le_four, pi_pos]

/-- Late on, the finger runs evenly up the side. -/
lemma fingerArc_of_ge (d : ℝ) {y : ℝ} (h : 7 / 2 ≤ y) :
    fingerArc d y = ⟨-1, (5 + 2 * y) / 9⟩ := by
  have h8 : 8 ≤ y ^ 2 := by nlinarith
  rw [fingerArc, fingerTurn, sideShare_eq_one h8, arcTurn_of_ge (by linarith),
    tailShift_of_ge (by linarith), smoothTransition.one_of_one_le (by linarith)]
  apply Complex.ext <;> simp
  ring

/-- Where the finger has reached the side. -/
lemma fingerArc_re_of_sq_ge (d : ℝ) {y : ℝ} (h : 8 ≤ y ^ 2) : (fingerArc d y).re = -1 := by
  simp [fingerArc, sideShare_eq_one h]

variable {d : ℝ}

/-- Beyond radius two the finger stays below the depth `d` under the copy. -/
lemma fingerArc_re_le (hd : 0 < d) (hd' : d ≤ 1 / 4) {y : ℝ} (h : 2 ≤ |y|) :
    (fingerArc d y).re ≤ 1 - d := by
  obtain ⟨h0, h1⟩ := sideShare_mem y
  simp only [fingerArc]
  rw [arcRadius_of_one_le (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show d ≤ d * (|y| - 1) by nlinarith)
    (sub_nonneg.2 h1)]

/-- The finger stays in the band. -/
lemma fingerArc_re_mem (hd : 0 < d) (hd' : d ≤ 1 / 4) (y : ℝ) :
    (fingerArc d y).re ∈ Icc (-1 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := sideShare_mem y
  rcases le_or_gt 8 (y ^ 2) with h8 | h8
  · rw [fingerArc_re_of_sq_ge d h8]; norm_num
  · simp only [fingerArc]
    have hR : arcRadius y ≤ 3 := by
      nlinarith [sq_arcRadius y, arcBend_le_one y, arcBend_nonneg y, arcRadius_pos y]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left (show d * (arcRadius y - 1) ≤ 1 / 2 by
          nlinarith [arcRadius_pos y]) (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left (show -(1 / 4) ≤ d * (arcRadius y - 1) by
          nlinarith [arcRadius_pos y]) (sub_nonneg.2 h1)]

/-- The turn of the finger and its bounds. -/
lemma fingerTurn_bounds {y : ℝ} :
    (|y| ≤ 5 / 2 → |fingerTurn y| ≤ 1 / 4) ∧ (5 / 2 < y → 1 / 4 < fingerTurn y) ∧
      (y < -(5 / 2) → fingerTurn y < -1 / 4) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [fingerTurn, tailShift_eq_zero h, add_zero]; exact abs_arcTurn_le y
  · rw [fingerTurn, arcTurn_of_ge (by linarith)]; linarith [tailShift_pos h]
  · have := tailShift_pos (y := -y) (by linarith)
    rw [tailShift_neg] at this
    rw [fingerTurn, arcTurn_of_le (by linarith)]
    linarith

lemma injective_fingerArc (hd : 0 < d) : Function.Injective (fingerArc d) := fun y z e => by
  have hx : fingerTurn y = fingerTurn z := by simpa [fingerArc] using congrArg Complex.im e
  obtain ⟨a₁, a₂, a₃⟩ := fingerTurn_bounds (y := y)
  obtain ⟨b₁, b₂, b₃⟩ := fingerTurn_bounds (y := z)
  rcases le_or_gt |y| (5 / 2) with hy | hy <;> rcases le_or_gt |z| (5 / 2) with hz | hz
  · refine injective_nearArc ?_
    rw [fingerArc_of_abs_le d hy, fingerArc_of_abs_le d hz] at e
    have e1 := congrArg Complex.re e
    simp only at e1
    rw [fingerTurn, fingerTurn, tailShift_eq_zero hy, tailShift_eq_zero hz] at hx
    simp only [add_zero] at hx
    simp [nearArc, hx, show arcRadius y = arcRadius z by nlinarith]
  · have := abs_le.1 (a₁ hy)
    rcases lt_abs.1 hz with h | h
    · linarith [b₂ h]
    · linarith [b₃ (by linarith)]
  · have := abs_le.1 (b₁ hz)
    rcases lt_abs.1 hy with h | h
    · linarith [a₂ h]
    · linarith [a₃ (by linarith)]
  · rcases lt_abs.1 hy with h | h <;> rcases lt_abs.1 hz with h' | h'
    · refine strictMonoOn_tailShift.injOn h.le h'.le ?_
      simpa [fingerTurn, arcTurn_of_ge (show 1 ≤ y by linarith),
        arcTurn_of_ge (show 1 ≤ z by linarith)] using hx
    · linarith [a₂ h, b₃ (show z < -(5 / 2) by linarith)]
    · linarith [b₂ h', a₃ (show y < -(5 / 2) by linarith)]
    · have := strictMonoOn_tailShift.injOn (show (5 / 2 : ℝ) ≤ -y by linarith)
        (show (5 / 2 : ℝ) ≤ -z by linarith) (by
          simpa [fingerTurn, tailShift_neg, arcTurn_of_le (show y ≤ -1 by linarith),
            arcTurn_of_le (show z ≤ -1 by linarith)] using hx)
      linarith

/-- If the turn of the arcs stands still, their radius does not. -/
lemma deriv_arcRadius_ne_zero {y : ℝ} (h : deriv arcTurn y = 0) : deriv arcRadius y ≠ 0 :=
  fun h' => by
    have hs := ((contDiff_arcRadius.differentiable (by simp) y).hasDerivAt.mul
      ((hasDerivAt_sin _).comp y ((contDiff_arcTurn.differentiable (by simp) y).hasDerivAt.const_mul
        (2 * π)))).deriv
    rw [show (arcRadius * (sin ∘ fun x => 2 * π * arcTurn x)) = id from
      funext fun x => (arcRadius_mul_cos_sin x).2, deriv_id, h, h'] at hs
    simp at hs

lemma deriv_fingerArc_ne_zero (hd : 0 < d) (y : ℝ) : deriv (fingerArc d) y ≠ 0 := fun e => by
  have hD := ((contDiff_fingerArc d).differentiable (by simp) y).hasDerivAt
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hD).deriv
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hD).deriv
  rw [e, map_zero] at him hre
  have hturn : deriv (fun z => fingerTurn z) y = 0 := by
    have : (Complex.imCLM ∘ fingerArc d) = fun z => 40 / 9 * fingerTurn z :=
      funext fun z => by simp [fingerArc]
    rw [this, deriv_const_mul_field] at him
    linarith
  rcases lt_or_ge 2 |y| with hy | hy
  · have hT : fingerTurn =ᶠ[𝓝 y] fun z => (if 0 ≤ y then 1 / 4 else -1 / 4) + tailShift z := by
      rcases lt_abs.1 hy with h | h
      · filter_upwards [lt_mem_nhds (show 1 < y by linarith)] with z hz
        rw [fingerTurn, arcTurn_of_ge hz.le, if_pos (by linarith)]
      · filter_upwards [gt_mem_nhds (show y < -1 by linarith)] with z hz
        rw [fingerTurn, arcTurn_of_le hz.le, if_neg (by linarith)]
    rw [hT.deriv_eq, deriv_const_add] at hturn
    rcases le_or_gt |y| (13 / 5) with h' | h'
    · -- the radius grows evenly there
      have hR : (Complex.reCLM ∘ fingerArc d) =ᶠ[𝓝 y]
          fun z => 1 - d * ((if 0 ≤ y then z else -z) - 1) := by
        have : ∀ᶠ z in 𝓝 y, 1 < |z| ∧ z ^ 2 < 7 ∧ (0 ≤ y ↔ 0 ≤ z) := by
          have h1 : ∀ᶠ z in 𝓝 y, 1 < |z| :=
            continuous_abs.continuousAt.eventually (lt_mem_nhds (by linarith))
          have h2 : ∀ᶠ z in 𝓝 y, z ^ 2 < 7 := (continuous_pow 2).continuousAt.eventually
            (gt_mem_nhds (by nlinarith [sq_abs y, abs_nonneg y]))
          rcases lt_abs.1 hy with h | h
          · filter_upwards [h1, h2, lt_mem_nhds (show 0 < y by linarith)] with z a b c
            exact ⟨a, b, iff_of_true (by linarith) c.le⟩
          · filter_upwards [h1, h2, gt_mem_nhds (show y < 0 by linarith)] with z a b c
            exact ⟨a, b, iff_of_false (by linarith) (by linarith)⟩
        filter_upwards [this] with z hz
        simp only [Function.comp_apply, Complex.reCLM_apply, fingerArc,
          sideShare_eq_zero hz.2.1.le, arcRadius_of_one_le hz.1.le]
        split_ifs with hp
        · rw [abs_of_nonneg (hz.2.2.1 hp)]; ring
        · rw [abs_of_neg (lt_of_not_ge fun h => hp (hz.2.2.2 h))]; ring
      rw [hR.deriv_eq] at hre
      rcases lt_abs.1 hy with h | h
      · simp only [if_pos (show 0 ≤ y by linarith)] at hre
        rw [((((hasDerivAt_id' y).sub_const 1).const_mul d).const_sub 1).deriv] at hre
        linarith
      · simp only [if_neg (show ¬0 ≤ y by linarith)] at hre
        rw [((((hasDerivAt_neg y).sub_const 1).const_mul d).const_sub 1).deriv] at hre
        linarith
    · rcases lt_abs.1 h' with h | h
      · exact (deriv_tailShift_pos (by linarith)).ne' hturn
      · have hodd : tailShift = fun z => -tailShift (-z) := funext fun z => by
          rw [tailShift_neg, neg_neg]
        rw [hodd, deriv.fun_neg, deriv_comp_neg, neg_neg] at hturn
        exact (deriv_tailShift_pos (y := -y) (by linarith)).ne' hturn
  · have hz : ∀ᶠ z in 𝓝 y, |z| < 5 / 2 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    have hT : fingerTurn =ᶠ[𝓝 y] arcTurn := by
      filter_upwards [hz] with z hz
      rw [fingerTurn, tailShift_eq_zero hz.le, add_zero]
    have hR : (Complex.reCLM ∘ fingerArc d) =ᶠ[𝓝 y] fun z => 1 - d * (arcRadius z - 1) := by
      filter_upwards [hz] with z hz
      simp [fingerArc_of_abs_le d hz.le]
    rw [hT.deriv_eq] at hturn
    rw [hR.deriv_eq, ((((contDiff_arcRadius.differentiable (by simp) y).hasDerivAt.sub_const
      1).const_mul d).const_sub 1).deriv] at hre
    exact deriv_arcRadius_ne_zero hturn (by
      rcases mul_eq_zero.1 (neg_eq_zero.1 hre) with h | h
      · exact absurd h hd.ne'
      · exact h)

/-- The parameter at which the tail leaves the copy at the height two. -/
def tailFoot : ℝ := tan (π / 10)

lemma tailFoot_pos : 0 < tailFoot :=
  tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])

lemma two_mul_sq_tailFoot_lt : 2 * tailFoot ^ 2 < 1 := by
  have h : tailFoot < tan (π / 6) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
    (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [tan_pi_div_six] at h
  have h2 : tailFoot ^ 2 < (1 / √3) ^ 2 := pow_lt_pow_left₀ h tailFoot_pos.le two_ne_zero
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h2
  linarith

lemma arcTurn_tailFoot : arcTurn tailFoot = 1 / 20 := by
  rw [arcTurn_eq_arctan two_mul_sq_tailFoot_lt.le, tailFoot,
    arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp
  norm_num

/-- Turns of at most a twentieth have cosine above `14/15`. -/
lemma lt_cos_of_abs_le {x : ℝ} (h : |x| ≤ 1 / 20) : 14 / 15 < cos (2 * π * x) := by
  have h1 := one_sub_sq_div_two_le_cos (x := 2 * π * x)
  have h2 : (2 * π * x) ^ 2 ≤ (π / 10) ^ 2 := by
    rw [sq_le_sq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      abs_of_pos (by positivity : (0 : ℝ) < π / 10)]
    nlinarith [pi_pos]
  nlinarith [pi_lt_d2, pi_pos]

/-- Between the feet the further arc turns at most a twentieth from the middle. -/
lemma abs_arcTurn_le_twentieth {y : ℝ} (h : |y| ≤ tailFoot) : |arcTurn y| ≤ 1 / 20 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hy : 2 * y ^ 2 ≤ 1 := by
    nlinarith [two_mul_sq_tailFoot_lt, sq_abs y, abs_nonneg y, tailFoot_pos]
  rw [arcTurn_eq_arctan hy, abs_le, ← arcTurn_tailFoot,
    arcTurn_eq_arctan two_mul_sq_tailFoot_lt.le, ← neg_div, ← arctan_neg]
  exact ⟨div_le_div_of_nonneg_right (arctan_mono h₁) (by positivity),
    div_le_div_of_nonneg_right (arctan_mono h₂) (by positivity)⟩

/-- Beyond its foot the further arc turns more than a twentieth. -/
lemma twentieth_lt_arcTurn {y : ℝ} (h : tailFoot < y) : 1 / 20 < arcTurn y := by
  rcases le_or_gt (2 * y ^ 2) 1 with hy | hy
  · rw [← arcTurn_tailFoot, arcTurn_eq_arctan hy, arcTurn_eq_arctan two_mul_sq_tailFoot_lt.le]
    exact div_lt_div_of_pos_right (arctan_strictMono h) (by positivity)
  by_contra hle
  have h0 : 0 ≤ arcTurn y := by
    rw [arcTurn]
    exact div_nonneg (Complex.arg_nonneg_iff.2 (tailFoot_pos.trans h).le) (by positivity)
  have hc := lt_cos_of_abs_le (abs_le.2 ⟨by linarith, not_lt.1 hle⟩)
  have := (arcRadius_mul_cos_sin y).1
  have hb : 14 / 15 * arcRadius y ≤ arcBend y :=
    this ▸ (mul_comm (14 / 15 : ℝ) _).trans_le
      (mul_le_mul_of_nonneg_left hc.le (arcRadius_pos y).le)
  nlinarith [sq_arcRadius y, arcBend_le_one y, arcBend_nonneg y, arcRadius_pos y]

lemma tailArc_tailFoot : tailArc d tailFoot = ⟨1, 2⟩ := by
  have h : |tailFoot| ≤ 5 / 2 := by
    rw [abs_of_pos tailFoot_pos]
    nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos]
  rw [tailArc_of_abs_le d h, arcScale_mul_arcRadius (lt_cos_of_abs_le (by
    rw [arcTurn_tailFoot]; norm_num)).le, arcTurn_tailFoot]
  apply Complex.ext <;> simp
  norm_num

lemma tailArc_top : tailArc d (13 / 2) = ⟨-1, 2⟩ := by
  rw [tailArc_eq_fingerArc d (by norm_num), fingerArc_of_ge d (by norm_num)]
  apply Complex.ext <;> norm_num

/-- Near its foot the tail runs up the copy. -/
lemma tailArc_eventually_re : ∀ᶠ y in 𝓝 tailFoot, (tailArc d y).re = 1 := by
  have hf : |tailFoot| < 5 / 2 := by
    rw [abs_of_pos tailFoot_pos]
    nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos]
  have h₁ : ∀ᶠ y in 𝓝 tailFoot, |y| < 5 / 2 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hf)
  have h₂ : ∀ᶠ y in 𝓝 tailFoot, 14 / 15 < cos (2 * π * arcTurn y) :=
    (continuous_cos.comp (continuous_const.mul contDiff_arcTurn.continuous)).continuousAt.eventually
      (lt_mem_nhds (lt_cos_of_abs_le (by rw [arcTurn_tailFoot]; norm_num)))
  filter_upwards [h₁, h₂] with y hy hc
  simp only [tailArc_of_abs_le d hy.le, arcScale_mul_arcRadius hc.le, sub_self, mul_zero, sub_zero]

lemma deriv_tailArc_im_tailFoot : (deriv (tailArc d) tailFoot).im < 0 := by
  have hD := ((contDiff_tailArc d).differentiable (by simp) tailFoot).hasDerivAt
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt tailFoot hD).deriv
  have hf : |tailFoot| < 5 / 2 ∧ 2 * tailFoot ^ 2 < 1 :=
    ⟨by rw [abs_of_pos tailFoot_pos]; nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos],
      two_mul_sq_tailFoot_lt⟩
  have he : (Complex.imCLM ∘ tailArc d) =ᶠ[𝓝 tailFoot]
      fun y => 40 / 9 * (1 / 2 - arctan y / (2 * π)) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hf.1),
      (continuous_const.mul (continuous_pow 2)).continuousAt.eventually (gt_mem_nhds hf.2)]
      with y hy hy'
    simp [tailArc_of_abs_le d hy.le, arcTurn_eq_arctan hy'.le]
  rw [he.deriv_eq, ((((hasDerivAt_arctan tailFoot).div_const (2 * π)).const_sub
    (1 / 2)).const_mul (40 / 9)).deriv, Complex.imCLM_apply] at him
  rw [← him]
  have : 0 < 1 / (1 + tailFoot ^ 2) / (2 * π) := by positivity
  linarith

/-- The tail stays in the upper half of the band. -/
lemma tailArc_im_mem {y : ℝ} (h : y ∈ Ioo tailFoot (13 / 2)) :
    (tailArc d y).im ∈ Ioo (0 : ℝ) 2 := by
  suffices tailTurn y ∈ Ioo (0 : ℝ) (9 / 20) by
    simp only [tailArc, mem_Ioo] at this ⊢
    constructor <;> linarith
  rcases le_or_gt y (5 / 2) with hy | hy
  · have hy0 := tailFoot_pos.trans h.1
    rw [tailTurn, tailShift_eq_zero (abs_le.2 ⟨by linarith, hy⟩), add_zero]
    have := abs_le.1 (abs_arcTurn_le y)
    exact ⟨by linarith, by linarith [twentieth_lt_arcTurn h.1]⟩
  · rw [tailTurn, arcTurn_of_ge (by linarith)]
    refine ⟨by linarith [tailShift_pos hy], ?_⟩
    rcases lt_or_ge y (7 / 2) with h' | h'
    · linarith [tailShift_le hy.le]
    · rw [tailShift_of_ge (by linarith), smoothTransition.one_of_one_le (by linarith)]
      linarith [h.2]

/-- The tail stays in the band. -/
lemma tailArc_re_mem (hd : 0 < d) (hd' : d ≤ 1 / 4) (y : ℝ) :
    (tailArc d y).re ∈ Icc (-1 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := sideShare_mem y
  rcases le_or_gt 8 (y ^ 2) with h8 | h8
  · simp [tailArc, sideShare_eq_one h8]; norm_num
  · simp only [tailArc]
    obtain ⟨hμ, hμ'⟩ := arcScale_mem (tailTurn y)
    have hR : arcRadius y ≤ 3 := by
      nlinarith [sq_arcRadius y, arcBend_le_one y, arcBend_nonneg y, arcRadius_pos y]
    have hP : 0 ≤ arcScale (tailTurn y) * arcRadius y := by positivity [arcRadius_pos y]
    have hP' : arcScale (tailTurn y) * arcRadius y ≤ 3 := by nlinarith [arcRadius_pos y]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left
          (show d * (arcScale (tailTurn y) * arcRadius y - 1) ≤ 1 / 2 by nlinarith)
          (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left
          (show -(1 / 4) ≤ d * (arcScale (tailTurn y) * arcRadius y - 1) by nlinarith)
          (sub_nonneg.2 h1)]

lemma injOn_tailArc (hd : 0 < d) (hd' : d ≤ 1 / 4) : InjOn (tailArc d) (Ici 0) := by
  intro y hy z hz e
  have key : ∀ {y z : ℝ}, 0 ≤ y → y ≤ 5 / 2 → 5 / 2 < z → tailArc d y ≠ tailArc d z := by
    intro y z hy hy' hz e
    rw [tailArc_eq_fingerArc d (show 1 ≤ z by linarith)] at e
    rcases le_or_gt 1 y with h1 | h1
    · rw [tailArc_eq_fingerArc d h1] at e
      exact absurd (injective_fingerArc hd e) (by linarith)
    have e1 := congrArg Complex.re e
    rw [tailArc_of_abs_le d (abs_le.2 ⟨by linarith, hy'⟩)] at e1
    simp only [fingerArc,
      arcRadius_of_one_le (show 1 ≤ |z| by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (show 0 < z by linarith)] at e1
    obtain ⟨hμ, hμ'⟩ := arcScale_mem (1 / 2 - arcTurn y)
    have hR : arcRadius y < 3 / 2 := by
      nlinarith [sq_arcRadius_le (abs_le.2 ⟨by linarith, h1.le⟩), arcRadius_pos y]
    obtain ⟨h0, h1'⟩ := sideShare_mem z
    have hμR : arcScale (1 / 2 - arcTurn y) * arcRadius y < 3 / 2 := by
      nlinarith [arcRadius_pos y]
    nlinarith [mul_nonneg h0 (show 0 ≤ 2 - d / 2 by linarith),
      mul_le_mul_of_nonneg_left (show d * (3 / 2) ≤ d * (z - 1) by nlinarith)
        (sub_nonneg.2 h1')]
  rcases le_or_gt y (5 / 2) with hy' | hy' <;> rcases le_or_gt z (5 / 2) with hz' | hz'
  · have hya : |y| ≤ 5 / 2 := abs_le.2 ⟨by linarith [show (0 : ℝ) ≤ y from hy], hy'⟩
    have hza : |z| ≤ 5 / 2 := abs_le.2 ⟨by linarith [show (0 : ℝ) ≤ z from hz], hz'⟩
    rw [tailArc_of_abs_le d hya, tailArc_of_abs_le d hza] at e
    have ht : arcTurn y = arcTurn z := by simpa using congrArg Complex.im e
    have hr := congrArg Complex.re e
    simp only [ht] at hr
    refine injective_nearArc ?_
    simp [nearArc, ht, mul_left_cancel₀ (arcScale_pos (1 / 2 - arcTurn z)).ne'
      (show arcScale (1 / 2 - arcTurn z) * arcRadius y =
        arcScale (1 / 2 - arcTurn z) * arcRadius z by nlinarith)]
  · exact absurd e (key hy hy' hz')
  · exact absurd e.symm (key hz hz' hy')
  · rw [tailArc_eq_fingerArc d (show 1 ≤ y by linarith),
      tailArc_eq_fingerArc d (show 1 ≤ z by linarith)] at e
    exact injective_fingerArc hd e

lemma deriv_tailArc_ne_zero (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) : deriv (tailArc d) y ≠ 0 := by
  rcases lt_or_ge 1 y with h | h
  · have : tailArc d =ᶠ[𝓝 y] fingerArc d := by
      filter_upwards [lt_mem_nhds h] with z hz using tailArc_eq_fingerArc d hz.le
    rw [this.deriv_eq]
    exact deriv_fingerArc_ne_zero hd y
  intro e
  have hD := ((contDiff_tailArc d).differentiable (by simp) y).hasDerivAt
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hD).deriv
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hD).deriv
  rw [e, map_zero] at him hre
  have hz : ∀ᶠ z in 𝓝 y, |z| < 5 / 2 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by rw [abs_of_nonneg hy]; linarith))
  have hT : (Complex.imCLM ∘ tailArc d) =ᶠ[𝓝 y] fun z => 40 / 9 * (1 / 2 - arcTurn z) := by
    filter_upwards [hz] with z hz
    simp [tailArc_of_abs_le d hz.le]
  have hR : (Complex.reCLM ∘ tailArc d) =ᶠ[𝓝 y]
      fun z => 1 - d * (arcScale (1 / 2 - arcTurn z) * arcRadius z - 1) := by
    filter_upwards [hz] with z hz
    simp [tailArc_of_abs_le d hz.le]
  have hturn := (contDiff_arcTurn.differentiable (by simp) y).hasDerivAt
  rw [hT.deriv_eq, ((hturn.const_sub (1 / 2)).const_mul (40 / 9 : ℝ)).deriv] at him
  have h0 : deriv arcTurn y = 0 := by linarith
  have hall : HasDerivAt (fun z => 1 - d * (arcScale (1 / 2 - arcTurn z) * arcRadius z - 1)) _ y :=
    (((((contDiff_arcScale.differentiable (by simp) _).hasDerivAt.comp y
      (hturn.const_sub (1 / 2))).mul (contDiff_arcRadius.differentiable (by simp) y).hasDerivAt
        ).sub_const 1).const_mul d |>.const_sub 1)
  rw [hR.deriv_eq, hall.deriv] at hre
  simp only [h0, neg_zero, mul_zero, zero_mul, zero_add, Function.comp_apply] at hre
  exact mul_ne_zero hd.ne' (mul_ne_zero (arcScale_pos _).ne' (deriv_arcRadius_ne_zero h0))
    (neg_eq_zero.1 hre)

end Canon
