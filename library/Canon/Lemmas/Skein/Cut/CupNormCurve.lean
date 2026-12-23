/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormDefs

/-!
# The normalisation of the cup move at a wall: the new curves

The elementary facts of the curves `s ↦ (cupNormX d q s, cupNormY q s)` of
`Canon/Lemmas/Skein/Cut/CupNormDefs.lean`, for an inner parameter `q` (`Skein.IsCupNormInner d q`)
with offset `d = 1/2` (the finger) or `d = -3/2` (the strand): smoothness, the coincidence of all
of them on the legs, monotonicity of the second coordinate, regularity, injectivity and bounds.

The derivative of the second coordinate is

  `η' s * (s - capCoord (q s) / 8) + (1 - η s) * capCoord' (q s) * q' s / 8 + η s`

with `η = cupNormBlend`: three nonnegative terms, and the sum is positive where `η s ≠ 0` or
`q s = 0`.  Where `η s = 0` the derivative of the first coordinate is `-q s * q' s / 4`.

## Main statements

* `Skein.monotone_capCoord`: the cap coordinate does not decrease.
* `Skein.IsCupNormInner.cupNorm_eq`: on the legs a new curve is the finger, point by point.
* `Skein.IsCupNormInner.monotone_cupNormY`, `Skein.IsCupNormInner.deriv_cupNorm`,
  `Skein.IsCupNormInner.cupNorm_injective`: a new curve is a regular injective curve whose second
  coordinate does not decrease.
* `Skein.IsCupNormInner.cupNormX_mem`, `Skein.abs_cupNormY_le`, `Skein.cupNormX_neg`,
  `Skein.abs_cupNormHeight_le`, `Skein.cupNormFingerHeight_mem`: the bounds.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The cap coordinate does not decrease -/

theorem monotone_capProfile : Monotone capProfile := by
  intro a b hab
  have h := Real.smoothTransition.monotone (show 1 / 2 - b ≤ 1 / 2 - a by linarith)
  rw [capProfile, capProfile]
  linarith

theorem monotone_capCoord : Monotone capCoord := by
  have key : ∀ p p' : ℝ, 0 ≤ p → p ≤ p' → capCoord p ≤ capCoord p' := by
    intro p p' hp hpp
    have h1 : capCoord p ^ 2 ≤ capCoord p' ^ 2 := by
      rw [capCoord_sq, capCoord_sq]
      exact monotone_capProfile (pow_le_pow_left₀ hp hpp 2)
    have h2 : 0 ≤ capCoord p' := mul_nonneg (hp.trans hpp) (Real.sqrt_nonneg _)
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h1 h2)
  intro p p' hpp
  rcases le_total 0 p with hp | hp
  · exact key p p' hp hpp
  · rcases le_total 0 p' with hp' | hp'
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (Real.sqrt_nonneg _)).trans
        (mul_nonneg hp' (Real.sqrt_nonneg _))
    · have h := key (-p') (-p) (neg_nonneg.2 hp') (neg_le_neg hpp)
      rw [capCoord_neg, capCoord_neg] at h
      exact neg_le_neg_iff.1 h

/-! ### The blending function -/

theorem contDiff_cupNormBlend : ContDiff ℝ ∞ cupNormBlend :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

theorem cupNormBlend_of_sq_le {s : ℝ} (h : s ^ 2 ≤ 4) : cupNormBlend s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cupNormBlend_of_le_sq {s : ℝ} (h : 5 ≤ s ^ 2) : cupNormBlend s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cupNormBlend_nonneg (s : ℝ) : 0 ≤ cupNormBlend s :=
  Real.smoothTransition.nonneg _

theorem cupNormBlend_le_one (s : ℝ) : cupNormBlend s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Where the blending function vanishes it has a minimum, so its derivative vanishes. -/
theorem deriv_cupNormBlend_of_eq_zero {s : ℝ} (h : cupNormBlend s = 0) :
    deriv cupNormBlend s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
  rw [h]
  exact cupNormBlend_nonneg t

/-- The blending function increases with `|s|`, and is constant where `|s| ≤ 2`. -/
theorem deriv_cupNormBlend_mul_nonneg (s : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    0 ≤ deriv cupNormBlend s * (s - c / 8) := by
  by_cases hs : s ^ 2 ≤ 4
  · rw [deriv_cupNormBlend_of_eq_zero (cupNormBlend_of_sq_le hs), zero_mul]
  · have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 4) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).sub_const 4
    have h1 : HasDerivAt cupNormBlend (deriv Real.smoothTransition (s ^ 2 - 4) * (2 * s)) s :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero
        (s ^ 2 - 4)).hasDerivAt.comp s h2
    have hk : 0 ≤ deriv Real.smoothTransition (s ^ 2 - 4) :=
      Real.smoothTransition.monotone.deriv_nonneg
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    have h3 : 0 ≤ 2 * s * (s - c / 8) := by
      nlinarith [sq_nonneg (s - c), sq_nonneg (s + c), mul_nonneg (sub_nonneg.2 hc2)
        (sub_nonneg.2 hc1)]
    rw [h1.deriv, mul_assoc]
    exact mul_nonneg hk h3

/-! ### The new curves: smoothness and derivatives -/

section Curve

variable {d : ℝ} {q : ℝ → ℝ}

theorem IsCupNormInner.contDiff_cupNormX (h : IsCupNormInner d q) :
    ContDiff ℝ ∞ (cupNormX d q) :=
  ((contDiff_const.sub contDiff_cupNormBlend).mul
    ((contDiff_const.sub (h.contDiff.pow 2)).div_const 8)).sub contDiff_cupNormBlend

theorem IsCupNormInner.contDiff_cupNormY (h : IsCupNormInner d q) :
    ContDiff ℝ ∞ (cupNormY q) :=
  ((contDiff_const.sub contDiff_cupNormBlend).mul
    ((contDiff_capCoord.comp h.contDiff).div_const 8)).add (contDiff_cupNormBlend.mul contDiff_id)

theorem contDiff_cupNormHeight {ε : ℝ} {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (cupNormHeight ε μ) :=
  ((contDiff_const.sub contDiff_cupNormBlend).mul (hμ.sub contDiff_const)).add
    (contDiff_cupNormBlend.mul ((contDiff_const.mul contDiff_id).div_const 2))

theorem contDiff_cupNormFingerHeight (ε : ℝ) : ContDiff ℝ ∞ (cupNormFingerHeight ε) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_capCoord)))

/-- The derivative of the first coordinate of a new curve. -/
theorem hasDerivAt_cupNormX (d : ℝ) {s : ℝ} (hq : DifferentiableAt ℝ q s) :
    HasDerivAt (cupNormX d q)
      (-(deriv cupNormBlend s * (1 + (d - q s ^ 2) / 8)) -
        (1 - cupNormBlend s) * (q s * deriv q s / 4)) s := by
  have hη : HasDerivAt cupNormBlend (deriv cupNormBlend s) s :=
    (contDiff_cupNormBlend.differentiable (by simp) s).hasDerivAt
  have h1 := (((hasDerivAt_const s (1 : ℝ)).sub hη).mul
    (((hasDerivAt_const s d).sub (hq.hasDerivAt.pow 2)).div_const 8)).sub hη
  refine HasDerivAt.congr_deriv (f := cupNormX d q) h1 ?_
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

/-- The derivative of the second coordinate of a new curve. -/
theorem hasDerivAt_cupNormY {s : ℝ} (hq : DifferentiableAt ℝ q s) :
    HasDerivAt (cupNormY q)
      (deriv cupNormBlend s * (s - capCoord (q s) / 8) +
        (1 - cupNormBlend s) * (deriv capCoord (q s) * deriv q s / 8) + cupNormBlend s) s := by
  have hη : HasDerivAt cupNormBlend (deriv cupNormBlend s) s :=
    (contDiff_cupNormBlend.differentiable (by simp) s).hasDerivAt
  have hc : HasDerivAt capCoord (deriv capCoord (q s)) (q s) :=
    (contDiff_capCoord.differentiable (by simp) (q s)).hasDerivAt
  have hcq : HasDerivAt (fun t => capCoord (q t)) (deriv capCoord (q s) * deriv q s) s :=
    hc.comp s hq.hasDerivAt
  have h1 := (((hasDerivAt_const s (1 : ℝ)).sub hη).mul (hcq.div_const 8)).add
    (hη.mul (hasDerivAt_id s))
  refine HasDerivAt.congr_deriv (f := cupNormY q) h1 ?_
  simp only [Pi.sub_apply, id]
  ring

theorem IsCupNormInner.differentiableAt (h : IsCupNormInner d q) (s : ℝ) :
    DifferentiableAt ℝ q s :=
  h.contDiff.differentiable (by simp) s

/-- The derivative of the second coordinate of a new curve is at least its last two terms. -/
theorem IsCupNormInner.le_deriv_cupNormY (h : IsCupNormInner d q) (s : ℝ) :
    (1 - cupNormBlend s) * (deriv capCoord (q s) * deriv q s / 8) + cupNormBlend s ≤
      deriv (cupNormY q) s := by
  have hc : |capCoord (q s)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
    exact capProfile_le_one _
  have h1 := deriv_cupNormBlend_mul_nonneg s hc
  rw [(hasDerivAt_cupNormY (h.differentiableAt s)).deriv]
  linarith

/-- The second coordinate of a new curve increases where the blending function does not vanish
and where the inner parameter vanishes. -/
theorem IsCupNormInner.deriv_cupNormY_pos (h : IsCupNormInner d q) {s : ℝ}
    (hs : cupNormBlend s ≠ 0 ∨ q s = 0) : 0 < deriv (cupNormY q) s := by
  refine lt_of_lt_of_le ?_ (h.le_deriv_cupNormY s)
  have h2 : 0 ≤ deriv capCoord (q s) := monotone_capCoord.deriv_nonneg
  have h3 := h.deriv_pos s
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  by_cases h0 : cupNormBlend s = 0
  · rw [h0, hs.resolve_left (not_not.2 h0), deriv_capCoord_zero]
    linarith
  · have h6 : 0 ≤ (1 - cupNormBlend s) * (deriv capCoord (q s) * deriv q s / 8) :=
      mul_nonneg (by linarith) (by positivity)
    have h7 : 0 < cupNormBlend s := lt_of_le_of_ne h4 (Ne.symm h0)
    linarith

/-! ### The new curves: the statements -/

/-- On the legs and beyond all the new curves are the finger, point by point. -/
theorem IsCupNormInner.cupNorm_eq (h : IsCupNormInner d q) (hd : d = 1 / 2 ∨ d = -(3 / 2))
    {s : ℝ} (hs : 9 / 5 ≤ |s|) :
    cupNormX d q s = cupNormX (1 / 2) (fun s => s) s ∧
      cupNormY q s = cupNormY (fun s => s) s := by
  have hs2 : (9 / 5 : ℝ) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (by norm_num) hs 2
  have hr : 1 / 2 ≤ s ^ 2 + d - 1 / 2 := by
    rcases hd with rfl | rfl <;> norm_num at hs2 ⊢ <;> linarith
  have hq2 : q s ^ 2 = s ^ 2 + d - 1 / 2 := by
    rcases le_abs.1 hs with h1 | h1
    · rw [h.eq_of_le s h1, Real.sq_sqrt (by linarith)]
    · rw [h.eq_of_ge s (by linarith), neg_sq, Real.sq_sqrt (by linarith)]
  have hc : capCoord (q s) = capCoord s := by
    rcases le_abs.1 hs with h1 | h1
    · have hq0 : 0 < q s := by
        rw [h.eq_of_le s h1]
        exact Real.sqrt_pos.2 (by linarith)
      rw [capCoord_eq_one hq0 (by rw [hq2]; exact hr),
        capCoord_eq_one (by linarith) (by linarith)]
    · have hq0 : q s < 0 := by
        rw [h.eq_of_ge s (by linarith)]
        exact neg_neg_of_pos (Real.sqrt_pos.2 (by linarith))
      rw [capCoord_eq_neg_one hq0 (by rw [hq2]; exact hr),
        capCoord_eq_neg_one (by linarith) (by linarith)]
  constructor
  · simp only [cupNormX, hq2]
    ring
  · simp only [cupNormY, hc]

/-- The second coordinate of a new curve does not decrease. -/
theorem IsCupNormInner.monotone_cupNormY (h : IsCupNormInner d q) : Monotone (cupNormY q) := by
  refine monotone_of_deriv_nonneg (h.contDiff_cupNormY.differentiable (by simp)) fun s => ?_
  refine le_trans ?_ (h.le_deriv_cupNormY s)
  have h2 : 0 ≤ deriv capCoord (q s) := monotone_capCoord.deriv_nonneg
  have h3 := h.deriv_pos s
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  have h6 : 0 ≤ (1 - cupNormBlend s) * (deriv capCoord (q s) * deriv q s / 8) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- A new curve is regular. -/
theorem IsCupNormInner.deriv_cupNorm (h : IsCupNormInner d q) (s : ℝ) :
    deriv (cupNormX d q) s ≠ 0 ∨ 0 < deriv (cupNormY q) s := by
  by_cases hs : cupNormBlend s ≠ 0 ∨ q s = 0
  · exact Or.inr (h.deriv_cupNormY_pos hs)
  · rw [not_or, not_not] at hs
    refine Or.inl ?_
    rw [(hasDerivAt_cupNormX d (h.differentiableAt s)).deriv,
      deriv_cupNormBlend_of_eq_zero hs.1, hs.1]
    have h3 := (h.deriv_pos s).ne'
    have h4 : q s * deriv q s / 4 ≠ 0 := div_ne_zero (mul_ne_zero hs.2 h3) (by norm_num)
    simpa using h4

/-- A new curve is injective. -/
theorem IsCupNormInner.cupNorm_injective (h : IsCupNormInner d q) {s s' : ℝ}
    (hX : cupNormX d q s = cupNormX d q s') (hY : cupNormY q s = cupNormY q s') : s = s' := by
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hX.symm hY.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hmono := h.monotone_cupNormY
  have hconst : ∀ t ∈ Icc s s', cupNormY q t = cupNormY q s := fun t ht =>
    le_antisymm ((hmono ht.2).trans hY.ge) (hmono ht.1)
  have hin : ∀ t ∈ Ioo s s', cupNormBlend t = 0 ∧ q t ≠ 0 := by
    intro t ht
    by_contra hcon
    have h1 : cupNormY q =ᶠ[𝓝 t] fun _ => cupNormY q s := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using hconst x hx
    have h2 := h.deriv_cupNormY_pos (s := t) (by tauto)
    rw [h1.deriv_eq, deriv_const] at h2
    exact lt_irrefl _ h2
  have hcl : Icc s s' ⊆ {t | cupNormBlend t = 0} := by
    have hclosed : IsClosed {t | cupNormBlend t = 0} :=
      isClosed_eq contDiff_cupNormBlend.continuous continuous_const
    have hsub : Ioo s s' ⊆ {t | cupNormBlend t = 0} := fun t ht => (hin t ht).1
    have h1 := closure_minimal hsub hclosed
    rwa [closure_Ioo hlt.ne] at h1
  have e1 : cupNormBlend s = 0 := hcl (left_mem_Icc.2 hlt.le)
  have e2 : cupNormBlend s' = 0 := hcl (right_mem_Icc.2 hlt.le)
  have hqs : (q s - q s') * (q s + q s') = 0 := by
    simp only [cupNormX, e1, e2] at hX
    linarith
  have hq : q s < q s' := strictMono_of_deriv_pos h.deriv_pos hlt
  have hq0 : q s + q s' = 0 := (mul_eq_zero.1 hqs).resolve_left (by linarith)
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo hlt.le h.contDiff.continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo (q s) (q s') from ⟨by linarith, by linarith⟩)
  exact (hin t ht).2 ht0

/-- A new curve lies between the old strand and the line `x₀ = 1/16`. -/
theorem IsCupNormInner.cupNormX_mem (h : IsCupNormInner d q) (hd : d = 1 / 2 ∨ d = -(3 / 2))
    (s : ℝ) : cupNormX d q s ∈ Icc (-1 : ℝ) (1 / 16) := by
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  have hd1 : d ≤ 1 / 2 := by rcases hd with rfl | rfl <;> norm_num
  have hd2 : -(3 / 2) ≤ d := by rcases hd with rfl | rfl <;> norm_num
  constructor
  · by_cases hs : 5 ≤ s ^ 2
    · rw [cupNormX, cupNormBlend_of_le_sq hs]
      norm_num
    · have hs1 : |s| ≤ 9 / 4 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
      obtain ⟨hs2, hs3⟩ := abs_le.1 hs1
      have hmono : Monotone q := (strictMono_of_deriv_pos h.deriv_pos).monotone
      have hr : 0 ≤ (9 / 4 : ℝ) ^ 2 + d - 1 / 2 := by norm_num; linarith
      have hq1 : q s ≤ √((9 / 4 : ℝ) ^ 2 + d - 1 / 2) :=
        (hmono hs3).trans (h.eq_of_le _ (by norm_num)).le
      have hq2 : -√((9 / 4 : ℝ) ^ 2 + d - 1 / 2) ≤ q s := by
        have h1 := h.eq_of_ge (-(9 / 4)) (by norm_num)
        rw [neg_sq] at h1
        exact h1.ge.trans (hmono hs2)
      have hq : q s ^ 2 ≤ (9 / 4 : ℝ) ^ 2 + d - 1 / 2 := by
        have h1 := sq_le_sq' hq2 hq1
        rwa [Real.sq_sqrt hr] at h1
      have h6 : 0 ≤ (1 - cupNormBlend s) * (1 + (d - q s ^ 2) / 8) :=
        mul_nonneg (by linarith) (by norm_num at hq; linarith)
      rw [cupNormX]
      linarith
  · have h6 : (d - q s ^ 2) / 8 ≤ 1 / 16 := by nlinarith [sq_nonneg (q s)]
    have h7 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h5)
    rw [cupNormX]
    linarith

theorem abs_cupNormY_le (q : ℝ → ℝ) (s : ℝ) : |cupNormY q s| ≤ max (1 / 8) |s| := by
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  have hc : |capCoord (q s)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
    exact capProfile_le_one _
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have hM1 : (1 / 8 : ℝ) ≤ max (1 / 8) |s| := le_max_left _ _
  obtain ⟨hs1, hs2⟩ := abs_le.1 (le_max_right (1 / 8 : ℝ) |s|)
  rw [cupNormY, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show -max (1 / 8) |s| ≤ capCoord (q s) / 8 by linarith)
      (sub_nonneg.2 h5), mul_le_mul_of_nonneg_left hs1 h4]
  · nlinarith [mul_le_mul_of_nonneg_left (show capCoord (q s) / 8 ≤ max (1 / 8) |s| by linarith)
      (sub_nonneg.2 h5), mul_le_mul_of_nonneg_left hs2 h4]

/-- The strand in normal form stays on its side of the wall, whatever the inner parameter. -/
theorem cupNormX_neg (q : ℝ → ℝ) (s : ℝ) : cupNormX (-(3 / 2)) q s < 0 := by
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  have h6 : (-(3 / 2) - q s ^ 2) / 8 ≤ -(3 / 16) := by nlinarith [sq_nonneg (q s)]
  have h7 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h5)
  rw [cupNormX]
  linarith

/-- The heights of a new ribbon, for an inner height between `0` and `1`. -/
theorem abs_cupNormHeight_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {μ : ℝ → ℝ}
    (hμ : ∀ s, μ s ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : |s| ≤ 3) : |cupNormHeight ε μ s| ≤ 3 / 2 := by
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  obtain ⟨hμ1, hμ2⟩ := hμ s
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have h6 : -(3 / 2) ≤ ε * s / 2 ∧ ε * s / 2 ≤ 3 / 2 := by
    rcases hε with rfl | rfl <;> constructor <;> linarith
  rw [cupNormHeight, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show -(3 / 2) ≤ μ s - 1 / 2 by linarith)
      (sub_nonneg.2 h5), mul_le_mul_of_nonneg_left h6.1 h4]
  · nlinarith [mul_le_mul_of_nonneg_left (show μ s - 1 / 2 ≤ 3 / 2 by linarith)
      (sub_nonneg.2 h5), mul_le_mul_of_nonneg_left h6.2 h4]

theorem cupNormFingerHeight_mem (ε s : ℝ) : cupNormFingerHeight ε s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

end Curve

end Skein
