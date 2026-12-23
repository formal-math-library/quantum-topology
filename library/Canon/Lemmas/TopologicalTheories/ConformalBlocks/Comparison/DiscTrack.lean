/-
The plane as the open unit disc, with the marks at the standard punctures.
-/
import Canon.Lemmas.Braid.DiscMotion.Conf
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnMotion

/-!
# Tracks of the marks as motions of the standard punctures

The plane is carried onto the open unit disc by two arc tangents, keeping the real axis, the
order along it and the sides of it.  The marks opposite the first standard point become the
equally spaced standard punctures, so tracks of the marks become paths of configurations of the
disc and the rotation of two neighbouring punctures is a pair track.

## Main definitions and results

* `BordismB.MarkedSurface.toDisc`, `BordismB.MarkedSurface.ofDisc`: the two maps.
* `BordismB.MarkedSurface.toDisc_markPoint`: the marks are the standard punctures.
* `BordismB.MarkedSurface.isPairTrack_rotPoint`, `BordismB.MarkedSurface.IsPairTrack.toDisc`: the
  two kinds of pair tracks in the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Braid
open Complex (I)

noncomputable section

namespace BordismB

namespace MarkedSurface

variable {m : ℕ}

/-- The interval `(-1, 1)` coordinate of a real number. -/
def squeeze (u : ℝ) : ℝ :=
  2 / Real.pi * Real.arctan u

/-- The coordinate lies between `-1` and `1`. -/
theorem squeeze_mem (u : ℝ) : squeeze u ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo u
  rw [squeeze, div_mul_eq_mul_div, mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith

/-- The coordinate increases. -/
theorem strictMono_squeeze : StrictMono squeeze := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (div_pos two_pos Real.pi_pos)

/-- The tangent undoes the coordinate. -/
theorem tan_squeeze (u : ℝ) : Real.tan (Real.pi / 2 * squeeze u) = u := by
  rw [squeeze, ← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul,
    Real.tan_arctan]

/-- The coordinate undoes the tangent. -/
theorem squeeze_tan {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    squeeze (Real.tan (Real.pi / 2 * u)) = u := by
  have hπ := Real.pi_pos
  rw [squeeze, Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2])]
  field_simp

/-- The map of the plane onto the open unit disc. -/
def toDisc (w : ℂ) : ℂ :=
  (squeeze w.re : ℂ) + (Real.sqrt (1 - squeeze w.re ^ 2) * squeeze w.im : ℝ) * I

/-- The map of the open unit disc onto the plane. -/
def ofDisc (z : ℂ) : ℂ :=
  (Real.tan (Real.pi / 2 * z.re) : ℂ) +
    (Real.tan (Real.pi / 2 * (z.im / Real.sqrt (1 - z.re ^ 2))) : ℝ) * I

/-- The real part in the disc. -/
theorem toDisc_re (w : ℂ) : (toDisc w).re = squeeze w.re := by
  simp [toDisc]

/-- The imaginary part in the disc. -/
theorem toDisc_im (w : ℂ) :
    (toDisc w).im = Real.sqrt (1 - squeeze w.re ^ 2) * squeeze w.im := by
  simp [toDisc]

/-- The height of the disc over a point of the interval is positive. -/
theorem sqrt_pos_of_mem {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < Real.sqrt (1 - u ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [hu.1, hu.2])

/-- The map onto the disc lands in it. -/
theorem norm_toDisc_lt (w : ℂ) : ‖toDisc w‖ < 1 := by
  have hu := squeeze_mem w.re
  have hv := squeeze_mem w.im
  have hs : Real.sqrt (1 - squeeze w.re ^ 2) ^ 2 = 1 - squeeze w.re ^ 2 :=
    Real.sq_sqrt (by nlinarith [hu.1, hu.2])
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, toDisc_re,
    toDisc_im]
  have h1 : squeeze w.im ^ 2 < 1 := by nlinarith [hv.1, hv.2]
  have h2 : 0 < 1 - squeeze w.re ^ 2 := by nlinarith [hu.1, hu.2]
  nlinarith

/-- The map onto the disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc := by
  unfold toDisc squeeze
  fun_prop

/-- The map back undoes the map onto the disc. -/
theorem ofDisc_toDisc (w : ℂ) : ofDisc (toDisc w) = w := by
  rw [ofDisc, toDisc_re, toDisc_im, mul_div_cancel_left₀ _ (sqrt_pos_of_mem (squeeze_mem w.re)).ne',
    tan_squeeze, tan_squeeze, Complex.re_add_im]

/-- The map onto the disc is injective. -/
theorem injective_toDisc : Function.Injective toDisc :=
  Function.LeftInverse.injective ofDisc_toDisc

/-- The coordinates of a point of the disc lie in the interval. -/
theorem mem_Ioo_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) :
    z.re ∈ Ioo (-1 : ℝ) 1 ∧ z.im / Real.sqrt (1 - z.re ^ 2) ∈ Ioo (-1 : ℝ) 1 := by
  have hre : z.re ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  refine ⟨hre, abs_lt.1 ?_⟩
  rw [abs_div, abs_of_pos (sqrt_pos_of_mem hre), div_lt_one (sqrt_pos_of_mem hre),
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have h := (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith

/-- The map onto the disc undoes the map back. -/
theorem toDisc_ofDisc {z : ℂ} (hz : ‖z‖ < 1) : toDisc (ofDisc z) = z := by
  obtain ⟨h1, h2⟩ := mem_Ioo_of_norm_lt hz
  apply Complex.ext
  · rw [toDisc_re, ofDisc]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    exact squeeze_tan h1
  · rw [toDisc_im, ofDisc]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add]
    rw [squeeze_tan h1, squeeze_tan h2, mul_div_cancel₀ _ (sqrt_pos_of_mem h1).ne']

/-- The map back is continuous on the disc. -/
theorem continuousOn_ofDisc : ContinuousOn ofDisc {z | ‖z‖ < 1} := by
  have htan : ∀ f : ℂ → ℝ, ContinuousOn f {z | ‖z‖ < 1} →
      (∀ z : ℂ, ‖z‖ < 1 → f z ∈ Ioo (-1 : ℝ) 1) →
      ContinuousOn (fun z => Real.tan (Real.pi / 2 * f z)) {z | ‖z‖ < 1} := fun f hf hm =>
    Real.continuousOn_tan_Ioo.comp (continuousOn_const.mul hf) fun z hz =>
      ⟨by nlinarith [(hm z hz).1, Real.pi_pos], by nlinarith [(hm z hz).2, Real.pi_pos]⟩
  refine ((Complex.continuous_ofReal.comp_continuousOn (htan _ Complex.continuous_re.continuousOn
    fun z hz => (mem_Ioo_of_norm_lt hz).1))).add ((Complex.continuous_ofReal.comp_continuousOn
      (htan _ ?_ fun z hz => (mem_Ioo_of_norm_lt hz).2)).mul continuousOn_const)
  exact Complex.continuous_im.continuousOn.div (by fun_prop) fun z hz =>
    (sqrt_pos_of_mem (mem_Ioo_of_norm_lt hz).1).ne'

/-- **The marks are the standard punctures.** -/
theorem toDisc_markPoint (l : Fin m) : toDisc (markPoint m l) = (standardCoord m l : ℂ) := by
  have h1 : squeeze (markCoord m l) = standardCoord m l := by
    have hc : (standardAngle (m + 1) l.succ - Real.pi) / 2 =
        Real.pi / 2 * standardCoord m l := by
      rw [standardAngle, standardCoord]
      simp
      field_simp
      ring
    rw [markCoord, hc]
    exact squeeze_tan (abs_lt.1 (abs_standardCoord_lt l.isLt))
  rw [markPoint_eq, toDisc, Complex.ofReal_re, Complex.ofReal_im, h1]
  simp [squeeze]

/-- Pair tracks in the plane are pair tracks in the disc. -/
theorem IsPairTrack.toDisc {i : Fin (m - 1)} {P : Fin m → ℝ → ℂ}
    (h : IsPairTrack (markCoord m) i P) :
    IsPairTrack (fun l => standardCoord m l) i fun l t => MarkedSurface.toDisc (P l t) := by
  have hx : ∀ l, squeeze (markCoord m l) = standardCoord m l := fun l => by
    have e := congrArg Complex.re (toDisc_markPoint l)
    rwa [toDisc_re, markPoint_eq, Complex.ofReal_re, Complex.ofReal_re] at e
  refine ⟨fun l h₁ h₂ t => ?_, fun l hl t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun l => ?_,
    fun l => ?_⟩
  · rw [h.rest l h₁ h₂ t, ← markPoint_eq]
    exact toDisc_markPoint l
  · obtain ⟨a, b⟩ := h.re_mem l hl t ht
    rw [toDisc_re, ← hx, ← hx]
    exact ⟨strictMono_squeeze.monotone a, strictMono_squeeze.monotone b⟩
  · rw [toDisc_im]
    exact mul_neg_of_pos_of_neg (sqrt_pos_of_mem (squeeze_mem _))
      ((strictMono_squeeze (h.left_im t ht)).trans_eq (by simp [squeeze]))
  · rw [toDisc_im]
    exact mul_pos (sqrt_pos_of_mem (squeeze_mem _))
      ((show squeeze 0 = 0 by simp [squeeze]).symm.trans_lt (strictMono_squeeze (h.right_im t ht)))
  · rw [h.start l, ← markPoint_eq]
    exact toDisc_markPoint l
  · rw [h.finish l, ← markPoint_eq]
    exact toDisc_markPoint _

/-- The transposition of two neighbours in both namings. -/
theorem adjSwap_eq (i : Fin (m - 1)) :
    BraidGroup.adjSwap m i = Equiv.swap (leftMark i) (rightMark i) :=
  rfl

/-- **The counterclockwise rotation of two neighbouring punctures is a pair track.** -/
theorem isPairTrack_rotPoint (i : Fin (m - 1)) :
    IsPairTrack (fun l => standardCoord m l) i fun l t => rotPoint m i true l t := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnear : ∀ l : Fin m, (l = leftMark i ∨ l = rightMark i) → ∀ t : ℝ,
      rotPoint m i true l t = (standardMid m i : ℂ) +
        ((standardCoord m l - standardMid m i : ℝ) : ℂ) * Complex.exp ((Real.pi * t : ℝ) * I) ∧
      (standardCoord m l - standardMid m i =
        if l = leftMark i then -(1 / ((m : ℝ) + 1)) else 1 / ((m : ℝ) + 1)) := fun l hl t => by
    have hd : standardCoord m l - standardMid m i =
        if l = leftMark i then -(1 / ((m : ℝ) + 1)) else 1 / ((m : ℝ) + 1) := by
      rcases hl with rfl | rfl
      · rw [if_pos rfl, standardCoord, standardMid, leftMark]
        field_simp
        ring
      · rw [if_neg (leftMark_ne_rightMark i).symm, standardCoord, standardMid, rightMark]
        push_cast
        field_simp
        ring
    refine ⟨?_, hd⟩
    rw [rotPoint, cond_true, DiscTwist.rotate_of_le_half (by positivity)]
    · push_cast
      ring
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hd,
        show 2 / ((m : ℝ) + 1) / 2 = 1 / ((m : ℝ) + 1) by ring]
      split_ifs <;> simp [abs_of_pos hn]
  refine ⟨fun l h₁ h₂ t => ?_, fun l hl t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun l => rotPoint_zero m i true l, fun l => ?_⟩
  · exact rotate_standardCoord_of_ne m (fun h => h₁ (Fin.ext h)) (fun h => h₂ (Fin.ext h))
      (by positivity) (two_div_le_three_div m) _
  · obtain ⟨e, hd⟩ := hnear l hl t
    have hc := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
    have hL := (hnear _ (.inl rfl) t).2
    have hR := (hnear _ (.inr rfl) t).2
    rw [if_pos rfl] at hL
    rw [if_neg (leftMark_ne_rightMark i).symm] at hR
    have hh : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [e, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, mem_Icc]
    rw [hd]
    split_ifs <;> constructor <;> nlinarith
  · obtain ⟨e, hd⟩ := hnear _ (.inl rfl) t
    have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
    have hh : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [e, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, zero_add]
    rw [hd, if_pos rfl]
    nlinarith
  · obtain ⟨e, hd⟩ := hnear _ (.inr rfl) t
    have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
    simp only [e, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, zero_add]
    rw [hd, if_neg (leftMark_ne_rightMark i).symm]
    positivity
  · rw [rotPoint_one, adjSwap_eq]

/-- The clockwise rotation runs the counterclockwise one backwards. -/
theorem rotPoint_false (i : Fin (m - 1)) (l : Fin m) (t : ℝ) :
    rotPoint m i false l t = rotPoint m i true (BraidGroup.adjSwap m i l) (1 - t) := by
  have h := rotPoint_one m i false l
  simp only [rotPoint, cond_false, cond_true] at h ⊢
  rw [← h, DiscTwist.rotate_rotate]
  congr 1
  ring

end MarkedSurface

end BordismB
