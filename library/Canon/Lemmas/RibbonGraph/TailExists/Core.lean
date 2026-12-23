/-
The core curve of a tail: it leaves a plaque along a column, falls to an affine descent and follows
a prescribed path of positions, up to a small horizontal push.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Column
import Canon.Lemmas.RibbonGraph.TailExists.Pushes
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The core curve of a tail

Let `κ` be a map of the plane into space, `x₀` a column, `m > 0` a scale and `Q` a path of
positions. The core is the curve `t ↦ core t` of space with the horizontal position `Q t`, up to
a push, and the following height, defined for `t ≤ 0` by zones of length `m`:

* for `t ≥ -3m` it is the height of the column `κ (x₀, t)` of the surface;
* between `-4m` and `-3m` it passes from the height of the column to the affine function
  `t + Λ`, where `Λ = coreDepth` is chosen so that the height keeps growing with `t`;
* for `t ≤ -4m` it is `t + Λ`.

Between the heights `m` and `Λ - 4m` the core is pushed horizontally by `pushWeight t • v`. Where
the path `Q` is the position of the column, above `-3m`, the core is the column of the surface.
For `t ≤ -4m` the core is a pushed graph over the height in the sense of
`RibbonGraphB.TailExists.pushedGraph`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

/-! ### Steps -/

/-- The smooth step down: `1` on `(-∞, a]` and `0` on `[b, ∞)`, for `a < b`. -/
def stepDown (a b t : ℝ) : ℝ :=
  1 - smoothStep a b t

theorem contDiff_stepDown (a b : ℝ) : ContDiff ℝ ∞ (stepDown a b) :=
  contDiff_const.sub (contDiff_smoothStep a b)

theorem stepDown_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : stepDown a b t = 1 := by
  rw [stepDown, smoothStep_of_le hab h, sub_zero]

theorem stepDown_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : stepDown a b t = 0 := by
  rw [stepDown, smoothStep_of_ge hab h, sub_self]

theorem stepDown_nonneg (a b t : ℝ) : 0 ≤ stepDown a b t :=
  sub_nonneg.2 (smoothStep_le_one a b t)

theorem stepDown_le_one (a b t : ℝ) : stepDown a b t ≤ 1 :=
  sub_le_self 1 (smoothStep_nonneg a b t)

/-- The smooth step is positive after its start. -/
theorem smoothStep_pos {a b t : ℝ} (hab : a < b) (h : a < t) : 0 < smoothStep a b t := by
  rcases le_or_gt t b with h1 | h1
  · rw [← smoothStep_of_le hab (le_refl a)]
    exact strictMonoOn_smoothStep hab ⟨le_rfl, hab.le⟩ ⟨h.le, h1⟩ h
  · rw [smoothStep_of_ge hab h1.le]
    exact one_pos

/-- The smooth step down is positive before its end. -/
theorem stepDown_pos {a b t : ℝ} (hab : a < b) (h : t < b) : 0 < stepDown a b t := by
  rw [stepDown, sub_pos]
  rcases le_or_gt a t with h1 | h1
  · rw [← smoothStep_of_ge hab (le_refl b)]
    exact strictMonoOn_smoothStep hab ⟨h1, h.le⟩ ⟨hab.le, le_rfl⟩ h
  · rw [smoothStep_of_le hab h1.le]
    exact one_pos

/-- The smooth step down does not grow. -/
theorem deriv_stepDown_nonpos {a b : ℝ} (hab : a < b) (t : ℝ) : deriv (stepDown a b) t ≤ 0 := by
  have h : HasDerivAt (stepDown a b) (0 - deriv (smoothStep a b) t) t :=
    (hasDerivAt_const t (1 : ℝ)).sub
      ((contDiff_smoothStep a b).differentiable (by simp) t).hasDerivAt
  rw [h.deriv, zero_sub]
  exact neg_nonpos.2 (deriv_smoothStep_nonneg hab t)

variable (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ m : ℝ)

/-! ### The height of the core -/

/-- The depth of the core: the constant `Λ` such that the core has the height `t + Λ` below the
zone in which it leaves the column. -/
def coreDepth : ℝ :=
  colHeight κ x₀ (-(4 * m)) + 3 * m

/-- The height of the core: the height of the column for `t ≥ -3m` and `t + Λ` for `t ≤ -4m`. -/
def coreHeight (t : ℝ) : ℝ :=
  colHeight κ x₀ t +
    stepDown (-(4 * m)) (-(3 * m)) t * (t + coreDepth κ x₀ m - colHeight κ x₀ t)

variable {κ x₀ m}

theorem contDiff_coreHeight (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (coreHeight κ x₀ m) :=
  (contDiff_colHeight hκ).add ((contDiff_stepDown _ _).mul
    ((contDiff_id.add contDiff_const).sub (contDiff_colHeight hκ)))

theorem coreHeight_of_ge (hm : 0 < m) {t : ℝ} (ht : -(3 * m) ≤ t) :
    coreHeight κ x₀ m t = colHeight κ x₀ t := by
  rw [coreHeight, stepDown_of_ge (by linarith) ht, zero_mul, add_zero]

theorem coreHeight_of_le (hm : 0 < m) {t : ℝ} (ht : t ≤ -(4 * m)) :
    coreHeight κ x₀ m t = t + coreDepth κ x₀ m := by
  rw [coreHeight, stepDown_of_le (by linarith) ht, one_mul]
  ring

/-- The height of the column grows on the zone where its derivative is positive. -/
theorem strictMonoOn_colHeight (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) :
    StrictMonoOn (colHeight κ x₀) (Icc (-(6 * m)) 0) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_colHeight hκ).continuous.continuousOn
    fun s hs => hup s (interior_subset hs)

/-- In the zone where the core leaves the column, the affine height is below the height of the
column. -/
theorem add_coreDepth_le_colHeight (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {t : ℝ}
    (h1 : -(4 * m) ≤ t) (h2 : t ≤ -(3 * m)) : t + coreDepth κ x₀ m ≤ colHeight κ x₀ t := by
  have hmono := (strictMonoOn_colHeight hκ hup).monotoneOn
    (show -(4 * m) ∈ Icc (-(6 * m)) 0 from ⟨by linarith, by linarith⟩)
    (show t ∈ Icc (-(6 * m)) 0 from ⟨by linarith, by linarith⟩) h1
  rw [coreDepth]
  linarith

/-- The height of the core is at most the height of the column, above `-4m`. -/
theorem coreHeight_le_colHeight (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {t : ℝ}
    (h1 : -(4 * m) ≤ t) : coreHeight κ x₀ m t ≤ colHeight κ x₀ t := by
  rcases le_or_gt t (-(3 * m)) with h2 | h2
  · have h3 := add_coreDepth_le_colHeight hm hκ hup h1 h2
    have h4 := stepDown_nonneg (-(4 * m)) (-(3 * m)) t
    rw [coreHeight]
    nlinarith
  · rw [coreHeight_of_ge hm h2.le]

/-- The height of the core is at least the affine height, above `-4m` and below `-3m`. -/
theorem add_coreDepth_le_coreHeight (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {t : ℝ}
    (h1 : -(4 * m) ≤ t) (h2 : t ≤ -(3 * m)) : t + coreDepth κ x₀ m ≤ coreHeight κ x₀ m t := by
  have h3 := add_coreDepth_le_colHeight hm hκ hup h1 h2
  have h4 := stepDown_le_one (-(4 * m)) (-(3 * m)) t
  rw [coreHeight]
  nlinarith

/-- The height of the core grows with `t ≤ 0`. -/
theorem deriv_coreHeight_pos (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {t : ℝ} (ht : t ≤ 0) :
    0 < deriv (coreHeight κ x₀ m) t := by
  rcases lt_or_ge t (-(4 * m)) with h1 | h1
  · have : coreHeight κ x₀ m =ᶠ[nhds t] fun s => s + coreDepth κ x₀ m := by
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact coreHeight_of_le hm (le_of_lt hs)
    rw [this.deriv_eq, deriv_add_const, deriv_id'']
    exact one_pos
  rcases lt_or_ge (-(3 * m)) t with h2 | h2
  · have : coreHeight κ x₀ m =ᶠ[nhds t] colHeight κ x₀ := by
      filter_upwards [Ioi_mem_nhds h2] with s hs
      exact coreHeight_of_ge hm (le_of_lt hs)
    rw [this.deriv_eq]
    exact hup t ⟨by linarith, ht⟩
  have hh : HasDerivAt (colHeight κ x₀) (deriv (colHeight κ x₀) t) t :=
    ((contDiff_colHeight hκ).differentiable (by simp) t).hasDerivAt
  have hs : HasDerivAt (stepDown (-(4 * m)) (-(3 * m)))
      (deriv (stepDown (-(4 * m)) (-(3 * m))) t) t :=
    ((contDiff_stepDown _ _).differentiable (by simp) t).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ => s + coreDepth κ x₀ m - colHeight κ x₀ s)
      (1 - deriv (colHeight κ x₀) t) t := ((hasDerivAt_id t).add_const _).sub hh
  have hd : HasDerivAt (coreHeight κ x₀ m) (deriv (colHeight κ x₀) t +
      (deriv (stepDown (-(4 * m)) (-(3 * m))) t * (t + coreDepth κ x₀ m - colHeight κ x₀ t) +
        stepDown (-(4 * m)) (-(3 * m)) t * (1 - deriv (colHeight κ x₀) t))) t :=
    hh.add (hs.mul hlin)
  rw [hd.deriv]
  have h3 := add_coreDepth_le_colHeight hm hκ hup h1 h2
  have h4 := deriv_stepDown_nonpos (show -(4 * m) < -(3 * m) by linarith) t
  have h5 := stepDown_nonneg (-(4 * m)) (-(3 * m)) t
  have h6 := stepDown_le_one (-(4 * m)) (-(3 * m)) t
  have h7 := hup t ⟨by linarith, ht⟩
  have h8 : 0 ≤ deriv (stepDown (-(4 * m)) (-(3 * m))) t *
      (t + coreDepth κ x₀ m - colHeight κ x₀ t) :=
    mul_nonneg_of_nonpos_of_nonpos h4 (by linarith)
  have h9 : 0 < (1 - stepDown (-(4 * m)) (-(3 * m)) t) * deriv (colHeight κ x₀) t +
      stepDown (-(4 * m)) (-(3 * m)) t := by
    rcases h5.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h7
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h7.le) h0
  nlinarith

/-- The height of the core grows strictly on `(-∞, 0]`. -/
theorem strictMonoOn_coreHeight (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) :
    StrictMonoOn (coreHeight κ x₀ m) (Iic 0) :=
  strictMonoOn_of_deriv_pos (convex_Iic 0) (contDiff_coreHeight hκ).continuous.continuousOn
    fun _ hs => deriv_coreHeight_pos hm hκ hup (mem_Iic.1 (interior_subset hs))

/-! ### The core -/

variable (κ x₀ m)

/-- The weight of the push of the core: positive exactly for `m - Λ < t < -4m`. -/
def pushWeight (t : ℝ) : ℝ :=
  smoothStep (m - coreDepth κ x₀ m) (2 * m - coreDepth κ x₀ m) t *
    stepDown (-(5 * m)) (-(4 * m)) t

/-- The core along the path of positions `Q`: the curve with the horizontal position
`Q t + pushWeight t • v` and the height `coreHeight t`. -/
def core (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((Q t).1 + pushWeight κ x₀ m t * v.1, (Q t).2 + pushWeight κ x₀ m t * v.2, coreHeight κ x₀ m t)

variable {κ x₀ m}

theorem contDiff_pushWeight : ContDiff ℝ ∞ (pushWeight κ x₀ m) :=
  (contDiff_smoothStep _ _).mul (contDiff_stepDown _ _)

theorem pushWeight_nonneg (t : ℝ) : 0 ≤ pushWeight κ x₀ m t :=
  mul_nonneg (smoothStep_nonneg _ _ _) (stepDown_nonneg _ _ _)

theorem pushWeight_le_one (t : ℝ) : pushWeight κ x₀ m t ≤ 1 :=
  mul_le_one₀ (smoothStep_le_one _ _ _) (stepDown_nonneg _ _ _) (stepDown_le_one _ _ _)

theorem pushWeight_of_ge (hm : 0 < m) {t : ℝ} (ht : -(4 * m) ≤ t) : pushWeight κ x₀ m t = 0 := by
  rw [pushWeight, stepDown_of_ge (by linarith) ht, mul_zero]

theorem pushWeight_of_le (hm : 0 < m) {t : ℝ} (ht : t ≤ m - coreDepth κ x₀ m) :
    pushWeight κ x₀ m t = 0 := by
  rw [pushWeight, smoothStep_of_le (by linarith) ht, zero_mul]

theorem pushWeight_pos (hm : 0 < m) {t : ℝ} (h1 : m - coreDepth κ x₀ m < t)
    (h2 : t < -(4 * m)) : 0 < pushWeight κ x₀ m t :=
  mul_pos (smoothStep_pos (by linarith) h1) (stepDown_pos (by linarith) h2)

theorem contDiff_core (hκ : ContDiff ℝ ∞ κ) {Q : ℝ → ℝ × ℝ} (hQ : ContDiff ℝ ∞ Q) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (core κ x₀ m Q v) :=
  ((contDiff_fst.comp hQ).add (contDiff_pushWeight.mul contDiff_const)).prodMk
    (((contDiff_snd.comp hQ).add (contDiff_pushWeight.mul contDiff_const)).prodMk
      (contDiff_coreHeight hκ))

@[simp]
theorem core_height (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    (core κ x₀ m Q v t).2.2 = coreHeight κ x₀ m t :=
  rfl

/-- Above `-4m` the core is not pushed. -/
theorem core_of_ge (hm : 0 < m) (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) {t : ℝ} (ht : -(4 * m) ≤ t) :
    core κ x₀ m Q v t = ((Q t).1, (Q t).2, coreHeight κ x₀ m t) := by
  rw [core, pushWeight_of_ge hm ht]
  simp

/-- Above `-3m` the core is the column of the surface, where its path is the position of the
column. -/
theorem core_of_ge' (hm : 0 < m) {Q : ℝ → ℝ × ℝ} (v : ℝ × ℝ) {t : ℝ} (ht : -(3 * m) ≤ t)
    (hQ : Q t = colPos κ x₀ t) : core κ x₀ m Q v t = κ (x₀, t) := by
  rw [core_of_ge hm Q v (by linarith), coreHeight_of_ge hm ht, hQ]
  rfl

/-- Below `-4m` the core is a pushed graph over the height. -/
theorem core_of_le (hm : 0 < m) (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) {t : ℝ} (ht : t ≤ -(4 * m)) :
    core κ x₀ m Q v t = pushedGraph (fun τ => Q (τ - coreDepth κ x₀ m))
      (fun τ => pushWeight κ x₀ m (τ - coreDepth κ x₀ m)) v (t + coreDepth κ x₀ m) := by
  rw [core, pushedGraph, coreHeight_of_le hm ht, add_sub_cancel_right]

/-- Below `m - Λ` the core descends over the point at which its path stays. -/
theorem core_foot (hm : 0 < m) (hΛ : 7 * m ≤ coreDepth κ x₀ m) {Q : ℝ → ℝ × ℝ} {f : ℝ × ℝ}
    (v : ℝ × ℝ) {t : ℝ} (ht : t ≤ m - coreDepth κ x₀ m) (hQ : Q t = f) :
    core κ x₀ m Q v t = (f.1, f.2, t + coreDepth κ x₀ m) := by
  rw [core, pushWeight_of_le hm ht, hQ, coreHeight_of_le hm (by linarith)]
  simp

/-- The growth of the height of the core is the height of its velocity. -/
theorem deriv_core_height (hκ : ContDiff ℝ ∞ κ) {Q : ℝ → ℝ × ℝ} (hQ : ContDiff ℝ ∞ Q)
    (v : ℝ × ℝ) (t : ℝ) :
    (deriv (core κ x₀ m Q v) t).2.2 = deriv (coreHeight κ x₀ m) t := by
  have h1 : HasDerivAt (core κ x₀ m Q v) (deriv (core κ x₀ m Q v) t) t :=
    ((contDiff_core hκ hQ v).differentiable (by simp) t).hasDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (core κ x₀ m Q v t) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  exact (h2.comp_hasDerivAt t h1).deriv.symm

/-- The push moves the core horizontally by at most the norm of the vector `v`. -/
theorem dist_core_le (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ) :
    dist ((core κ x₀ m Q v t).1, (core κ x₀ m Q v t).2.1) (Q t) ≤ ‖v‖ := by
  have hw0 := pushWeight_nonneg (κ := κ) (x₀ := x₀) (m := m) t
  have hw1 := pushWeight_le_one (κ := κ) (x₀ := x₀) (m := m) t
  rw [Prod.dist_eq]
  simp only [core, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hw0]
  exact max_le ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans (norm_fst_le v))
    ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans (norm_snd_le v))

/-- Above `-4m` the height of the core lies between the height of the column at `-4m`, lowered by
`m`, and the height of the column. -/
theorem coreHeight_mem (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {t : ℝ}
    (h1 : -(4 * m) ≤ t) (h2 : t ≤ 0) :
    coreHeight κ x₀ m t ∈ Icc (colHeight κ x₀ (-(4 * m)) - m) (colHeight κ x₀ t) := by
  refine ⟨?_, coreHeight_le_colHeight hm hκ hup h1⟩
  rcases le_or_gt t (-(3 * m)) with h3 | h3
  · have := add_coreDepth_le_coreHeight hm hκ hup h1 h3
    rw [coreDepth] at this
    linarith
  · rw [coreHeight_of_ge hm h3.le]
    have := (strictMonoOn_colHeight hκ hup).monotoneOn
      (show -(4 * m) ∈ Icc (-(6 * m)) 0 from ⟨by linarith, by linarith⟩)
      (show t ∈ Icc (-(6 * m)) 0 from ⟨by linarith, h2⟩) h1
    linarith

end RibbonGraphB.TailExists

end
