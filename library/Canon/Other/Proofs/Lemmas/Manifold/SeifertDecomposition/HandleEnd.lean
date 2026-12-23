import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.Basic

/-!
# The inverse of the coordinates at the end of a handle

Far out in the plane the coordinates `endCoord` of the torus near the puncture have a continuous
inverse, which tends to the puncture at infinity. Composed with an inversion it parametrises a
disc about the puncture whose boundary circle goes to a round circle of the plane.

## Main definitions

* `Canon.SeifertHandle.endInverse`: the inverse.
* `Canon.SeifertHandle.endDisc`: the disc about the puncture.

## Main results

* `Canon.SeifertHandle.endCoord_endInverse`, `Canon.SeifertHandle.norm_endInverse_le`;
* `Canon.SeifertHandle.injOn_endDisc`, `Canon.SeifertHandle.continuousOn_endDisc`.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon.SeifertHandle

/-- The larger of the two coordinates of `endInverse u` in absolute value, for `a` and `b` the
larger and the smaller of those of `u`. -/
def endSize (a b : ℝ) : ℝ := 2 / (1 + a + √((1 - a) ^ 2 + 4 * b))

/-- The point whose torus coordinates near the puncture are `u`, for `u` far out. -/
def endInverse (u : ℂ) : ℂ :=
  if |u.im| ≤ |u.re| then
    ⟨u.re * endSize |u.re| |u.im| / |u.re|,
      u.im * endSize |u.re| |u.im| ^ 2 / (1 - endSize |u.re| |u.im|)⟩
  else
    ⟨u.re * endSize |u.im| |u.re| ^ 2 / (1 - endSize |u.im| |u.re|),
      u.im * endSize |u.im| |u.re| / |u.im|⟩

variable {a b : ℝ}

/-- For `a ≥ 2` and `0 ≤ b ≤ a` the size is positive, at most `2 / 3` and at most `2 / a`, solves
`b m² = (1 - a m) (1 - m)` and satisfies `b m ≤ 1 - m`. -/
theorem endSize_spec (ha : 2 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    0 < endSize a b ∧ endSize a b ≤ 2 / 3 ∧ endSize a b ≤ 2 / a ∧
      b * endSize a b ^ 2 = (1 - a * endSize a b) * (1 - endSize a b) ∧
      b * endSize a b ≤ 1 - endSize a b := by
  have hs := Real.sq_sqrt (show 0 ≤ (1 - a) ^ 2 + 4 * b by positivity)
  have hs0 := Real.sqrt_nonneg ((1 - a) ^ 2 + 4 * b)
  unfold endSize
  generalize √((1 - a) ^ 2 + 4 * b) = S at hs hs0
  have hd : 0 < 1 + a + S := by positivity
  refine ⟨div_pos two_pos hd, ?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hd (by norm_num)]; linarith
  · exact div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
  · field_simp
    linear_combination -hs
  · rw [mul_div, one_sub_div hd.ne', div_le_div_iff_of_pos_right hd]
    nlinarith [sq_nonneg (1 - a + 2 * b - S), mul_nonneg hb (sub_nonneg.2 hba)]

/-- The coordinates of the point with larger coordinate `x` and smaller one `y`. -/
theorem max_coords {u v a m : ℝ} (ha : 2 ≤ a) (hu : |u| = a) (hv : |v| ≤ a)
    (hm : m = endSize a |v|) :
    max |u * m / a| |v * m ^ 2 / (1 - m)| = m ∧
      u * m / a * (1 - |v * m ^ 2 / (1 - m)|) / m ^ 2 = u ∧
      v * m ^ 2 / (1 - m) * (1 - |u * m / a|) / m ^ 2 = v := by
  obtain ⟨h0, h1, -, hq, hle⟩ := endSize_spec ha (abs_nonneg v) hv
  rw [← hm] at h0 h1 hq hle
  have h1' : (1 - m) ≠ 0 := by linarith
  have ha0 : a ≠ 0 := by linarith
  have hx : |u * m / a| = m := by
    rw [abs_div, abs_mul, hu, abs_of_pos h0, abs_of_pos (by linarith : 0 < a)]
    field_simp
  have hy : |v * m ^ 2 / (1 - m)| = |v| * m ^ 2 / (1 - m) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < m ^ 2),
      abs_of_pos (by linarith : 0 < 1 - m)]
  have hy' : |v| * m ^ 2 / (1 - m) = 1 - a * m := by
    rw [hq, mul_div_assoc, div_self h1', mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy, max_eq_left]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [hy, hy']
    field_simp
    ring
  · rw [hx]
    field_simp

theorem two_le_max {u : ℂ} (hu : 4 ≤ ‖u‖) : 2 ≤ max |u.re| |u.im| := by
  have := Complex.norm_le_abs_re_add_abs_im u
  have := le_max_left |u.re| |u.im|
  have := le_max_right |u.re| |u.im|
  linarith

/-- Far out the inverse is a right inverse of the coordinates. -/
theorem endCoord_endInverse {u : ℂ} (hu : 4 ≤ ‖u‖) : endCoord (endInverse u) = u := by
  have h2 := two_le_max hu
  rw [endInverse]
  split_ifs with h
  · rw [max_eq_left h] at h2
    obtain ⟨e, e₁, e₂⟩ := max_coords h2 rfl h (m := endSize |u.re| |u.im|) rfl
    apply Complex.ext <;> simp [endCoord, e, e₁, e₂]
  · rw [max_eq_right (not_le.1 h).le] at h2
    obtain ⟨e, e₁, e₂⟩ := max_coords h2 rfl (not_le.1 h).le (m := endSize |u.im| |u.re|) rfl
    rw [max_comm] at e
    apply Complex.ext <;> simp [endCoord, e, e₁, e₂]

/-- Far out the inverse is small. -/
theorem norm_endInverse_le {u : ℂ} (hu : 4 ≤ ‖u‖) : ‖endInverse u‖ ≤ 8 / ‖u‖ := by
  have h2 := two_le_max hu
  have hsum := Complex.norm_le_abs_re_add_abs_im u
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [endInverse]
  split_ifs with h
  · rw [max_eq_left h] at h2
    obtain ⟨e, -, -⟩ := max_coords h2 rfl h (m := endSize |u.re| |u.im|) rfl
    obtain ⟨-, -, hm, -⟩ := endSize_spec h2 (abs_nonneg u.im) h
    have h4 : 2 / |u.re| ≤ 4 / ‖u‖ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have l := le_of_eq e
    rw [max_le_iff] at l
    dsimp only
    have : 4 / ‖u‖ + 4 / ‖u‖ = 8 / ‖u‖ := by ring
    linarith [l.1, l.2]
  · have h' := (not_le.1 h).le
    rw [max_eq_right h'] at h2
    obtain ⟨e, -, -⟩ := max_coords h2 rfl h' (m := endSize |u.im| |u.re|) rfl
    obtain ⟨-, -, hm, -⟩ := endSize_spec h2 (abs_nonneg u.re) h'
    have h4 : 2 / |u.im| ≤ 4 / ‖u‖ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have l := le_of_eq e
    rw [max_le_iff] at l
    dsimp only
    have : 4 / ‖u‖ + 4 / ‖u‖ = 8 / ‖u‖ := by ring
    linarith [l.1, l.2]

/-- Far out the inverse is continuous. -/
theorem continuousOn_endInverse : ContinuousOn endInverse {u | 4 ≤ ‖u‖} := by
  have hsize : ∀ u : ℂ, ∀ a b : ℂ → ℝ, Continuous a → Continuous b → 0 ≤ a u →
      ContinuousAt (fun w => endSize (a w) (b w)) u := fun u a b ha hb h0 => by
    unfold endSize
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    positivity
  have hre := Complex.continuous_re.abs
  have him := Complex.continuous_im.abs
  unfold endInverse
  refine ContinuousOn.if (fun u hu => ?_) ?_ ?_
  · obtain ⟨hu, hf⟩ := hu
    have hab : |u.im| = |u.re| := frontier_le_subset_eq him hre hf
    have h2 := two_le_max hu
    rw [hab, max_self] at h2
    obtain ⟨h0, h1, -, hq, hle⟩ := endSize_spec h2 (abs_nonneg u.re) le_rfl
    rw [hab]
    set m := endSize |u.re| |u.re|
    have hkey : m / |u.re| = m ^ 2 / (1 - m) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      nlinarith
    apply Complex.ext
    · show u.re * m / |u.re| = u.re * m ^ 2 / (1 - m)
      rw [mul_div_assoc, hkey, mul_div_assoc]
    · show u.im * m ^ 2 / (1 - m) = u.im * m / |u.re|
      rw [mul_div_assoc, ← hkey, mul_div_assoc]
  all_goals
    intro u hu
    apply ContinuousAt.continuousWithinAt
    obtain ⟨hu, hc⟩ := hu
    have h2 := two_le_max hu
  · have h := (isClosed_le him hre).closure_subset hc
    rw [mem_ofPred_eq] at h
    rw [max_eq_left h] at h2
    obtain ⟨-, h1, -⟩ := endSize_spec h2 (abs_nonneg u.im) h
    have hs := hsize u _ _ hre him (abs_nonneg _)
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (((Complex.continuous_re.continuousAt.mul hs).div hre.continuousAt (by linarith)).prodMk
        ((Complex.continuous_im.continuousAt.mul (hs.pow 2)).div (continuousAt_const.sub hs)
          (sub_ne_zero.2 (by linarith : (1 : ℝ) ≠ _))))
  · have h : |u.re| ≤ |u.im| := by
      have := closure_lt_subset_le hre him (closure_mono (fun w hw => not_le.1 hw) hc)
      exact this
    rw [max_eq_right h] at h2
    obtain ⟨-, h1, -⟩ := endSize_spec h2 (abs_nonneg u.re) h
    have hs := hsize u _ _ him hre (abs_nonneg _)
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (((Complex.continuous_re.continuousAt.mul (hs.pow 2)).div (continuousAt_const.sub hs)
        (sub_ne_zero.2 (by linarith : (1 : ℝ) ≠ _))).prodMk
        ((Complex.continuous_im.continuousAt.mul hs).div him.continuousAt (by linarith)))

/-- The disc about the puncture whose point `w` has the coordinates `R / w`. -/
def endDisc (R : ℝ) (w : ℂ) : ℂ := if w = 0 then 0 else endInverse (R / w)

variable {R : ℝ}

theorem endDisc_zero : endDisc R 0 = 0 := if_pos rfl

theorem four_le_norm_div (hR : 8 ≤ R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) (h0 : w ≠ 0) :
    4 ≤ ‖(R : ℂ) / w‖ := by
  rw [mem_closedBall_zero_iff] at hw
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    le_div_iff₀ (norm_pos_iff.2 h0)]
  linarith

theorem endCoord_endDisc (hR : 8 ≤ R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) (h0 : w ≠ 0) :
    endCoord (endDisc R w) = R / w := by
  rw [endDisc, if_neg h0, endCoord_endInverse (four_le_norm_div hR hw h0)]

theorem norm_endDisc_le (hR : 8 ≤ R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) :
    ‖endDisc R w‖ ≤ 8 * ‖w‖ / R := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [endDisc_zero]
  rw [endDisc, if_neg h0]
  refine (norm_endInverse_le (four_le_norm_div hR hw h0)).trans (le_of_eq ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_div_eq_mul_div]

theorem endDisc_ne_zero (hR : 8 ≤ R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) (h0 : w ≠ 0) :
    endDisc R w ≠ 0 := fun e => by
  have h := endCoord_endDisc hR hw h0
  rw [e] at h
  have : (R : ℂ) / w = 0 := h.symm.trans (by apply Complex.ext <;> simp [endCoord])
  simp [h0] at this
  linarith

theorem injOn_endDisc (hR : 8 ≤ R) : InjOn (endDisc R) (closedBall (0 : ℂ) 2) := by
  intro v hv w hw e
  rcases eq_or_ne v 0 with rfl | hv0 <;> rcases eq_or_ne w 0 with rfl | hw0
  · rfl
  · exact absurd (e.symm.trans endDisc_zero) (endDisc_ne_zero hR hw hw0)
  · exact absurd (e.trans endDisc_zero) (endDisc_ne_zero hR hv hv0)
  · have := congrArg endCoord e
    rw [endCoord_endDisc hR hv hv0, endCoord_endDisc hR hw hw0] at this
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    exact inv_injective (mul_left_cancel₀ hR0 this)

theorem continuousOn_endDisc (hR : 8 ≤ R) : ContinuousOn (endDisc R) (closedBall (0 : ℂ) 2) := by
  intro w hw
  rcases eq_or_ne w 0 with rfl | h0
  · rw [ContinuousWithinAt, endDisc_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun v => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun v hv => norm_endDisc_le hR hv) ?_
    have : Continuous fun v : ℂ => 8 * ‖v‖ / R := by fun_prop
    simpa using this.continuousWithinAt.tendsto (x := (0 : ℂ)) (s := closedBall 0 2)
  · have hdiv : ContinuousWithinAt (fun v : ℂ => (R : ℂ) / v) (closedBall 0 2 ∩ {v | v ≠ 0}) w :=
      (continuousAt_const.div continuousAt_id h0).continuousWithinAt
    have h := ((continuousOn_endInverse _ (four_le_norm_div hR hw h0)).comp hdiv
      (fun v hv => four_le_norm_div hR hv.1 hv.2)).congr
      (g := endDisc R) (fun v hv => if_neg hv.2) (if_neg h0)
    exact (continuousWithinAt_inter (isOpen_ne.mem_nhds h0)).1 h

end Canon.SeifertHandle

end
