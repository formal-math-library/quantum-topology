/-
The linking number of two clasped circles.
-/
import Canon.Topology.Knot.LinkingNumber

/-!
# The linking number of two clasped circles

Two circles of radius `5 / 2` lie about the points `(c, 0)` and `(-c, 0)` of the plane, `c = ± 2`.
The second is flat, and the first is tilted about the first axis, so that it passes below the other
at one of the two crossings and above it at the other one.  Both run anticlockwise seen from above.
Their linking number is `1` or `-1`, as the tilt says.

## Main result

* `ClaspedCircles.isLinkingNumber_tilted`: the linking number.
-/

noncomputable section

namespace ClaspedCircles

open Function Set Metric Real ParametrizedKnot
open scoped ContDiff

/-- The derivative of `t ↦ p + cos t • e + sin t • f`. -/
theorem hasDerivAt_oval (p e f : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun t => p + (cos t • e + sin t • f)) (-sin t • e + cos t • f) t :=
  (((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const f)).const_add p

/-- The circle of radius `5 / 2` about `(c, 0)` in the plane, tilted about the first axis. -/
def tilted (c s : ℝ) : ParametrizedKnot where
  toFun z := !₂[c, 0, 0] + ((z : ℂ).re • !₂[5 / 2, 0, 0] + (z : ℂ).im • !₂[0, 5 / 2, s])
  injective' z w h := by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    exact Circle.ext (Complex.ext h0 h1)
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [(hasDerivAt_oval _ _ _ t).deriv]
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    have := sin_sq_add_cos_sq t
    rw [h0, h1] at this
    norm_num at this

/-- The tilted circle in coordinates. -/
theorem tilted_apply (c s : ℝ) (z : Circle) :
    tilted c s z = !₂[c + 5 / 2 * (z : ℂ).re, 5 / 2 * (z : ℂ).im, s * (z : ℂ).im] := by
  show !₂[c, 0, 0] + ((z : ℂ).re • !₂[5 / 2, 0, 0] + (z : ℂ).im • !₂[0, 5 / 2, s]) = _
  ext i
  fin_cases i <;> simp [mul_comm]

/-- The tilted circle is known by its values. -/
theorem eq_tilted {A : ParametrizedKnot} {c s : ℝ}
    (h : ∀ z : Circle, ((⟨A z 0, A z 1⟩ : ℂ), A z 2) =
      ((c + 5 / 2 * z : ℂ), s * (z : ℂ).im)) : A = tilted c s := by
  refine DFunLike.ext _ _ fun z => ?_
  have h0 := congrArg (fun p => p.1.re) (h z)
  have h1 := congrArg (fun p => p.1.im) (h z)
  have h2 := congrArg Prod.snd (h z)
  simp at h0 h1 h2
  rw [tilted_apply]
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The velocity of the tilted circle. -/
theorem tilted_velocity (c s t : ℝ) :
    (tilted c s).velocity t = -sin t • !₂[5 / 2, 0, 0] + cos t • !₂[0, 5 / 2, s] := by
  have h : (fun t => tilted c s (Circle.exp t)) =
      fun t => !₂[c, 0, 0] + (cos t • !₂[5 / 2, 0, 0] + sin t • !₂[0, 5 / 2, s]) := by
    funext t
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp]
    rfl
  rw [ParametrizedKnot.velocity, h]
  exact (hasDerivAt_oval _ _ _ t).deriv

/-- The tilted disc of radius `5 / 2` about `(c, 0)` in the plane. -/
def tiltedMap (s : ℝ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight !₂[5 / 2, 0, 0] + Complex.imCLM.smulRight !₂[0, 5 / 2, s]

/-- The tilted disc spans the tilted circle. -/
def tiltedDisk (c s : ℝ) : (tilted c s).SpanningDisk where
  toFun w := !₂[c, 0, 0] + tiltedMap s w
  contDiff' := contDiff_const.add (tiltedMap s).contDiff
  injective_fderiv' w _ a b h := by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv] at h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp [tiltedMap] at h0 h1
    exact Complex.ext h0 h1
  boundary' z := rfl

/-- The frame determinant of the tilted disc. -/
theorem frameDet_tiltedDisk (c s c' : ℝ) (w : ℂ) (t : ℝ) :
    (tiltedDisk c s).frameDet (tilted c' 0) w t = -(25 / 4) * s * cos t := by
  have h : fderiv ℝ (tiltedDisk c s).toFun w = tiltedMap s := by
    show fderiv ℝ (fun w => !₂[c, 0, 0] + tiltedMap s w) w = _
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  simp only [SpanningDisk.frameDet, h, tilted_velocity]
  simp [Matrix.det_fin_three, tiltedMap]
  ring

/-- A real number with the square `1` is `1` or `-1`. -/
theorem eq_one_or_neg_one {e : ℝ} (he : e ^ 2 = 1) : e = 1 ∨ e = -1 := by
  rcases mul_eq_zero.1 (show (e - 1) * (e + 1) = 0 by linear_combination he) with h | h
  exacts [.inl (by linarith), .inr (by linarith)]

/-- The tilted disc about `(2 e, 0)`, `e = ± 1`, meets the flat circle about `(-2 e, 0)` in one
point only, at the parameter `e` of the circle. -/
theorem cos_eq_of_mem {e s : ℝ} (he : e ^ 2 = 1) (hs : s ≠ 0) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) {t : ℝ}
    (h : (tiltedDisk (2 * e) s).toFun w = tilted (-(2 * e)) 0 (Circle.exp t)) :
    cos t = e ∧ w = ((-(3 / 5) * e : ℝ) : ℂ) := by
  have h' : !₂[2 * e, 0, 0] + tiltedMap s w = tilted (-(2 * e)) 0 (Circle.exp t) := h
  rw [tilted_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h'
  have h0 := congrArg (· 0) h'
  have h1 := congrArg (· 1) h'
  have h2 := congrArg (· 2) h'
  simp [tiltedMap, hs] at h0 h1 h2
  obtain ⟨hr₁, hr₂⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
  have hsin : sin t = 0 := by
    rw [h2] at h1
    linarith
  have hc : (cos t - e) * (cos t + e) = 0 := by
    have := sin_sq_add_cos_sq t
    rw [hsin] at this
    linear_combination this - he
  have hce : cos t = e := by
    rcases mul_eq_zero.1 hc with h3 | h3
    · linarith
    · rcases eq_one_or_neg_one he with rfl | rfl <;> linarith
  exact ⟨hce, Complex.ext (by simp; linarith) (by simp [h2])⟩

/-- It does meet it there. -/
theorem tiltedDisk_eq {e s : ℝ} (he : e ^ 2 = 1) {t : ℝ} (ht : cos t = e) :
    (tiltedDisk (2 * e) s).toFun ((-(3 / 5) * e : ℝ) : ℂ) = tilted (-(2 * e)) 0 (Circle.exp t) := by
  have hsin : sin t = 0 := by
    have := sin_sq_add_cos_sq t
    rw [ht, he] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  show !₂[2 * e, 0, 0] + tiltedMap s _ = _
  rw [tilted_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ht,
    hsin]
  ext i
  fin_cases i
  · simp [tiltedMap]
    ring
  · simp [tiltedMap]
  · simp [tiltedMap]

/-- **The linking number of two clasped circles.**  The circle about `(2 e, 0)`, `e = ± 1`, with the
tilt `s`, and the flat circle about `(-2 e, 0)` have the linking number `1` if `s e` is negative and
`-1` if it is positive. -/
theorem isLinkingNumber_tilted {e s : ℝ} (he : e ^ 2 = 1) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (h : s * e * n < 0) : (tilted (2 * e) s).IsLinkingNumber (tilted (-(2 * e)) 0) n := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨t, ht⟩ : ∃ t, cos t = e := by
    rcases eq_one_or_neg_one he with rfl | rfl
    exacts [⟨0, cos_zero⟩, ⟨π, cos_pi⟩]
  have hw : ((-(3 / 5) * e : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rcases eq_one_or_neg_one he with rfl | rfl <;> norm_num
  have hint : (tiltedDisk (2 * e) s).intersections (tilted (-(2 * e)) 0) =
      {((-(3 / 5) * e : ℝ) : ℂ)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hw, _, (tiltedDisk_eq he ht).symm⟩, ?_⟩
    rintro w ⟨hw', z, hz⟩
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z
    exact (cos_eq_of_mem he hs hw' hz.symm).2
  have hdet : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t',
      (tiltedDisk (2 * e) s).toFun w = tilted (-(2 * e)) 0 (Circle.exp t') →
        (tiltedDisk (2 * e) s).frameDet (tilted (-(2 * e)) 0) w t' = -(25 / 4) * (s * e) := by
    intro w hw' t' h'
    rw [frameDet_tiltedDisk, (cos_eq_of_mem he hs hw' h').1]
    ring
  refine ⟨?_, tiltedDisk (2 * e) s, ⟨hint ▸ finite_singleton _, fun w hw' t' h' => ?_⟩, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
    have h1 := (cos_eq_of_mem he hs (w := (z : ℂ)) (by simp [Circle.norm_coe])
      (((tiltedDisk (2 * e) s).boundary' z).trans hz'.symm)).2
    have h2 := Circle.norm_coe z
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul] at h2
    rcases eq_one_or_neg_one he with rfl | rfl <;> norm_num at h2
  · rw [hdet w hw'.1 t' h']
    exact mul_ne_zero (by norm_num) (mul_ne_zero hs fun h0 => by simp [h0] at he)
  · rw [SpanningDisk.intersectionNumber, hint, finsum_mem_singleton, SpanningDisk.localSign]
    rcases hn with rfl | rfl
    · push_cast at h
      refine if_pos ⟨t, tiltedDisk_eq he ht, ?_⟩
      rw [hdet _ hw _ (tiltedDisk_eq he ht)]
      linarith
    · push_cast at h
      refine (if_neg ?_).trans (if_pos ⟨t, tiltedDisk_eq he ht, ?_⟩)
      · rintro ⟨t', h', h''⟩
        rw [hdet _ hw _ h'] at h''
        linarith
      · rw [hdet _ hw _ (tiltedDisk_eq he ht)]
        linarith

end ClaspedCircles
