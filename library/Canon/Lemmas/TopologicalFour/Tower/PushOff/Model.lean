/-
Pushing sheets off the contraction of a capped torus: the model.
-/
import Canon.Lemmas.TopologicalFour.Tower.PushOff.Profile
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The push-off in the crossing box

The crossing box has coordinates `((x, y), z, t)`: near `z = 2` it is the tube of the first cap,
near `z = -2` that of the second.  A sheet crossing the first cap at `((a, ·), 2, ·)` is replaced
by the tube `pushedFirst a`, a graph which descends below the saddle, one crossing the second at
`((·, b), -2, ·)` by `pushedSecond b`, which rises above it.  Both miss every set that lies as
the contraction of the capped torus does, sheets pushed from one cap stay disjoint, and two
sheets pushed from different caps meet in two exchanged squares.

## Main results

* `TopologicalFour.PushOff.pushedFirst`, `TopologicalFour.PushOff.pushedSecond`: the tubes.
* `TopologicalFour.PushOff.pushedFirst_of_outside`, `pushedSecond_of_outside`: no change outside.
* `TopologicalFour.PushOff.injective_fderiv_pushedFirst`, `injective_fderiv_pushedSecond`:
  immersions along the cores.
* `TopologicalFour.PushOff.pushedFirst_notMem`, `pushedSecond_notMem`: they miss the contraction.
* `TopologicalFour.PushOff.pushedFirst_core_eq_second_iff`: the cores meet in two points.
* `TopologicalFour.PushOff.pushedFirst_eq_second`: the squares at these are exchanged.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.PushOff

/-- The height of the plateau to which the sheets of the second cap rise. -/
def level : ℝ := 2 - 3 * exp (-1)

/-- The height of a sheet of the first cap after the push. -/
def descent (q : ℝ × ℝ) : ℝ := 2 - 3 * plateau q.1 * profile q.2

/-- The height of a sheet of the second cap after the push. -/
def ascent (q : ℝ × ℝ) : ℝ := -2 + (level + 2) * plateau q.1 * plateau (q.2 / 2)

/-- The tilt of the fibres of a descended sheet towards the time axis. -/
def tilt (q : ℝ × ℝ) : ℝ := -(plateau (4 * q.1) * band q.2 * sgnStep q.2)

/-- The sign and cutoff of the time change of a risen sheet. -/
def swing (q : ℝ × ℝ) : ℝ := plateau (4 * q.1) * sgnStep q.2 * plateau q.2

/-- The tube of the sheet crossing the first cap at `a`, pushed off: the core coordinates are
`(y, t)` and the fibre coordinates are the displacements along `x` and `z`. -/
def pushedFirst (a : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((a + p.2.1, p.1.1), descent p.1 + (1 - tilt p.1 ^ 2) * p.2.2, p.1.2 + tilt p.1 * p.2.2)

/-- The tube of the sheet crossing the second cap at `b`, pushed off: the core coordinates are
`(x, t)` and the fibre coordinates are the displacements along `y` and `z`. -/
def pushedSecond (b : ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((p.1.1, b + p.2.1), ascent p.1 + p.2.2, p.1.2 + swing p.1 * shift p.2.2)

theorem level_mem : level ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨h, h'⟩ := exp_neg_one_mem
  exact ⟨by rw [level]; linarith, by rw [level]; linarith⟩

theorem contDiff_descent : ContDiff ℝ ∞ descent :=
  contDiff_const.sub ((contDiff_const.mul (contDiff_plateau.comp contDiff_fst)).mul
    (contDiff_profile.comp contDiff_snd))

theorem contDiff_ascent : ContDiff ℝ ∞ ascent :=
  contDiff_const.add ((contDiff_const.mul (contDiff_plateau.comp contDiff_fst)).mul
    (contDiff_plateau.comp (contDiff_snd.div_const 2)))

theorem contDiff_tilt : ContDiff ℝ ∞ tilt :=
  (((contDiff_plateau.comp (contDiff_const.mul contDiff_fst)).mul
    (contDiff_band.comp contDiff_snd)).mul (contDiff_sgnStep.comp contDiff_snd)).neg

theorem contDiff_swing : ContDiff ℝ ∞ swing :=
  ((contDiff_plateau.comp (contDiff_const.mul contDiff_fst)).mul
    (contDiff_sgnStep.comp contDiff_snd)).mul (contDiff_plateau.comp contDiff_snd)

theorem contDiff_pushedFirst (a : ℝ) : ContDiff ℝ ∞ (pushedFirst a) := by
  have hd := contDiff_descent.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ))
  have ht := contDiff_tilt.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ))
  exact ((contDiff_const.add contDiff_snd.fst).prodMk contDiff_fst.fst).prodMk
    ((hd.add ((contDiff_const.sub (ht.pow 2)).mul contDiff_snd.snd)).prodMk
      (contDiff_fst.snd.add (ht.mul contDiff_snd.snd)))

theorem contDiffOn_pushedSecond (b : ℝ) :
    ContDiffOn ℝ ∞ (pushedSecond b) {p | |p.2.2| < 1} := by
  have hs : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ × ℝ => shift p.2.2) {p | |p.2.2| < 1} :=
    contDiffOn_shift.comp contDiff_snd.snd.contDiffOn fun p hp => abs_lt.1 hp
  exact ((contDiff_fst.fst.prodMk (contDiff_const.add contDiff_snd.fst)).contDiffOn).prodMk
    (((contDiff_ascent.comp contDiff_fst).add contDiff_snd.snd).contDiffOn.prodMk
      (contDiff_fst.snd.contDiffOn.add ((contDiff_swing.comp contDiff_fst).contDiffOn.mul hs)))

/-- Outside `|y| < 2`, `|t| < 1` a pushed sheet of the first cap is the original one. -/
theorem pushedFirst_of_outside {a : ℝ} {p : (ℝ × ℝ) × ℝ × ℝ}
    (h : 4 ≤ p.1.1 ^ 2 ∨ 1 ≤ |p.1.2|) :
    pushedFirst a p = ((a + p.2.1, p.1.1), 2 + p.2.2, p.1.2) := by
  have h0 : plateau p.1.1 * profile p.1.2 = 0 := by
    rcases h with h | h
    · rw [plateau_of_le_sq h, zero_mul]
    · rw [profile_of_one_le_abs h, mul_zero]
  have h1 : tilt p.1 = 0 := by
    rcases h with h | h
    · rw [tilt, plateau_of_le_sq (by rw [mul_pow]; linarith), zero_mul, zero_mul, neg_zero]
    · have : band p.1.2 = 0 := by
        by_contra hb
        nlinarith [(sq_mem_of_band_ne_zero hb).2, sq_abs p.1.2]
      rw [tilt, this, mul_zero, zero_mul, neg_zero]
  simp [pushedFirst, descent, h1, mul_assoc, h0]

/-- Outside `|x| < 2`, `|t| < 4` a pushed sheet of the second cap is the original one. -/
theorem pushedSecond_of_outside {b : ℝ} {p : (ℝ × ℝ) × ℝ × ℝ}
    (h : 4 ≤ p.1.1 ^ 2 ∨ 16 ≤ p.1.2 ^ 2) :
    pushedSecond b p = ((p.1.1, b + p.2.1), -2 + p.2.2, p.1.2) := by
  have h0 : plateau p.1.1 * plateau (p.1.2 / 2) = 0 := by
    rcases h with h | h
    · rw [plateau_of_le_sq h, zero_mul]
    · rw [plateau_of_le_sq (y := p.1.2 / 2) (by rw [div_pow]; linarith), mul_zero]
  have h1 : swing p.1 = 0 := by
    rcases h with h | h
    · rw [swing, plateau_of_le_sq (by rw [mul_pow]; linarith), zero_mul, zero_mul]
    · rw [swing, plateau_of_le_sq (y := p.1.2) (by linarith), mul_zero]
  simp [pushedSecond, ascent, h1, mul_assoc, h0]

theorem abs_tilt_le_one (q : ℝ × ℝ) : |tilt q| ≤ 1 := by
  rw [tilt, abs_neg, abs_mul, abs_mul, abs_of_nonneg (plateau_nonneg _),
    abs_of_nonneg (band_nonneg _)]
  exact mul_le_one₀ (mul_le_one₀ (plateau_le_one _) (band_nonneg _) (band_le_one _))
    (abs_nonneg _) (abs_sgnStep_le_one _)

/-- Along the core of a descended sheet the tilted fibre is transverse to the sheet. -/
theorem tilt_mul_fderiv_descent (q : ℝ × ℝ) :
    tilt q * fderiv ℝ descent q (0, 1) - (1 - tilt q ^ 2) < 0 := by
  have hc : 0 ≤ 1 - tilt q ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one]
    exact abs_tilt_le_one q
  by_cases h0 : tilt q = 0
  · simp [h0]
  have hy : plateau q.1 = 1 := by
    have : plateau (4 * q.1) ≠ 0 := fun h => h0 (by simp [tilt, h])
    have := sq_lt_of_plateau_ne_zero this
    exact plateau_of_sq_le (by nlinarith)
  have hb : band q.2 ≠ 0 := fun h => h0 (by simp [tilt, h])
  obtain ⟨ht1, ht2⟩ := sq_mem_of_band_ne_zero hb
  have ht : |q.2| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have hder : fderiv ℝ descent q (0, 1) =
      3 * (2 * q.2 / (1 - q.2 ^ 2) ^ 2 * profile q.2) := by
    have hline : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (q.1, s)) q.2
      ((contDiff_descent.differentiable (by simp)) q).hasFDerivAt hline
    refine h1.unique ((((hasDerivAt_profile ht).const_mul (3 * plateau q.1)).const_sub 2
      ).congr_deriv ?_)
    rw [hy]
    ring
  have hpr : 0 < profile q.2 := by rw [profile_of_abs_lt_one ht]; exact exp_pos _
  set k : ℝ := 3 * (2 / (1 - q.2 ^ 2) ^ 2 * profile q.2) with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < (1 - q.2 ^ 2) ^ 2 := by nlinarith
    positivity
  have hprod : tilt q * fderiv ℝ descent q (0, 1) =
      -(plateau (4 * q.1) * band q.2 * (q.2 * sgnStep q.2) * k) := by
    rw [hder, tilt, hk]
    ring
  rw [hprod]
  have hne : plateau (4 * q.1) * band q.2 * (q.2 * sgnStep q.2) * k ≠ 0 := by
    have hq : q.2 ≠ 0 := fun h => by rw [h] at ht1; norm_num at ht1
    have hs : sgnStep q.2 ≠ 0 := fun h => h0 (by simp [tilt, h])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (fun h => h0 (by simp [tilt, h])) hb) (mul_ne_zero hq hs)) hk0.ne'
  have hnn : 0 ≤ plateau (4 * q.1) * band q.2 * (q.2 * sgnStep q.2) * k :=
    mul_nonneg (mul_nonneg (mul_nonneg (plateau_nonneg _) (band_nonneg _))
      (mul_sgnStep_nonneg _)) hk0.le
  linarith [lt_of_le_of_ne hnn hne.symm]

/-- A descended sheet is immersed along its core. -/
theorem injective_fderiv_pushedFirst (a : ℝ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (pushedFirst a) (q, 0, 0)) := by
  set p : (ℝ × ℝ) × ℝ × ℝ := (q, 0, 0) with hp
  have hf := (contDiff_descent.differentiable (by simp)) q
  have hμ := (contDiff_tilt.differentiable (by simp)) q
  have hw : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  have hμ' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => tilt p.1) _ p :=
    HasFDerivAt.comp (g := tilt) p hμ.hasFDerivAt hasFDerivAt_fst
  have hf' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => descent p.1) _ p :=
    HasFDerivAt.comp (g := descent) p hf.hasFDerivAt hasFDerivAt_fst
  have hX : HasFDerivAt (pushedFirst a) _ p :=
    ((hasFDerivAt_snd.fst.const_add a).prodMk hasFDerivAt_fst.fst).prodMk
      ((hf'.add (((hμ'.pow 2).const_sub 1).mul hw)).prodMk
        (hasFDerivAt_fst.snd.add (hμ'.mul hw)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [hX.fderiv] at hv
  simp only [Prod.ext_iff, hp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, zero_smul, add_zero, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  have hlin : fderiv ℝ descent q v.1 = v.1.2 * fderiv ℝ descent q (0, 1) := by
    rw [show v.1 = v.1.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simp [h2]) (by simp), map_smul,
      smul_eq_mul]
    simp
  rw [hlin] at h3
  have hv22 : v.2.2 * (tilt q * fderiv ℝ descent q (0, 1) - (1 - tilt q ^ 2)) = 0 := by
    linear_combination fderiv ℝ descent q (0, 1) * h4 - h3
  have hw0 : v.2.2 = 0 :=
    (mul_eq_zero.1 hv22).resolve_right (tilt_mul_fderiv_descent q).ne
  rw [hw0, mul_zero, add_zero] at h4
  exact Prod.ext (Prod.ext h2 h4) (Prod.ext h1 hw0)

/-- A risen sheet is immersed along its core. -/
theorem injective_fderiv_pushedSecond (b : ℝ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (pushedSecond b) (q, 0, 0)) := by
  set p : (ℝ × ℝ) × ℝ × ℝ := (q, 0, 0) with hp
  have hg := (contDiff_ascent.differentiable (by simp)) q
  have hν := (contDiff_swing.differentiable (by simp)) q
  have hψ : HasFDerivAt shift (fderiv ℝ shift 0) 0 :=
    ((contDiffOn_shift.contDiffAt (Ioo_mem_nhds neg_one_lt_zero one_pos)).differentiableAt
      (by simp)).hasFDerivAt
  have hw : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  have hs : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => shift p.2.2) _ p :=
    HasFDerivAt.comp (g := shift) p (by simpa [hp] using hψ) hw
  have hν' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => swing p.1) _ p :=
    HasFDerivAt.comp (g := swing) p hν.hasFDerivAt hasFDerivAt_fst
  have hg' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ × ℝ => ascent p.1) _ p :=
    HasFDerivAt.comp (g := ascent) p hg.hasFDerivAt hasFDerivAt_fst
  have hX : HasFDerivAt (pushedSecond b) _ p :=
    (hasFDerivAt_fst.fst.prodMk (hasFDerivAt_snd.fst.const_add b)).prodMk
      ((hg'.add hw).prodMk (hasFDerivAt_fst.snd.add (hν'.mul hs)))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [hX.fderiv] at hv
  simp only [Prod.ext_iff, hp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, shift_zero, zero_mul, add_zero, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  have hzero : swing q * fderiv ℝ ascent q (0, 1) = 0 := by
    by_cases h0 : swing q = 0
    · rw [h0, zero_mul]
    have ht : q.2 ^ 2 < 4 := sq_lt_of_plateau_ne_zero fun h => h0 (by simp [swing, h])
    have hline : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (q.1, s)) q.2 hg.hasFDerivAt hline
    have hev : (ascent ∘ fun s : ℝ => (q.1, s)) =ᶠ[𝓝 q.2]
        fun _ => -2 + (level + 2) * plateau q.1 := by
      filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds
        (show q.2 ^ 2 < 12 by linarith)] with s hs'
      simp [ascent, plateau_of_sq_le (y := s / 2) (by rw [div_pow]; linarith [hs'.le])]
    rw [(hc.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const _ _), mul_zero]
  have hlin : fderiv ℝ ascent q v.1 = v.1.2 * fderiv ℝ ascent q (0, 1) := by
    rw [show v.1 = v.1.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simp [h1]) (by simp), map_smul,
      smul_eq_mul]
    simp
  rw [hlin] at h3
  have hv12 : v.1.2 = 0 := by
    rcases eq_or_ne (swing q) 0 with h0 | h0
    · rw [h0, zero_mul, add_zero] at h4
      exact h4
    rw [(mul_eq_zero.1 hzero).resolve_left h0, mul_zero, zero_add] at h3
    rw [h3, map_zero, mul_zero, add_zero] at h4
    exact h4
  rw [hv12, zero_mul, zero_add] at h3
  exact Prod.ext (Prod.ext h1 hv12) (Prod.ext h2 h3)

/-- A thin descended sheet misses every set in the plane `t = 0` which near the first cap lies
above height `-1/4` and within `|y| ≤ 1`. -/
theorem pushedFirst_notMem {S : Set ((ℝ × ℝ) × ℝ × ℝ)} (hS : ∀ s ∈ S, s.2.2 = 0)
    (hA : ∀ s ∈ S, |s.1.1| ≤ 1 / 2 → s.2.1 ≤ 3 → |s.1.2| ≤ 1 ∧ -(1 / 4) ≤ s.2.1)
    {a : ℝ} (ha : |a| ≤ 1 / 4) {p : (ℝ × ℝ) × ℝ × ℝ} (h0 : |p.2.1| ≤ 1 / 4)
    (h1 : |p.2.2| ≤ 1 / 4) : pushedFirst a p ∉ S := by
  intro hs
  have ht : p.1.2 + tilt p.1 * p.2.2 = 0 := hS _ hs
  have hμ : tilt p.1 = 0 := by
    by_contra h
    have hb := (sq_mem_of_band_ne_zero (t := p.1.2) fun hb => h (by simp [tilt, hb])).1
    have hm : |tilt p.1 * p.2.2| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_tilt_le_one _) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hle : |p.1.2| ≤ 1 / 4 := by
      rw [show p.1.2 = -(tilt p.1 * p.2.2) by linarith, abs_neg]
      exact hm
    nlinarith [sq_abs p.1.2, abs_nonneg p.1.2]
  rw [hμ, zero_mul, add_zero] at ht
  have hz : (pushedFirst a p).2.1 = 2 - 3 * plateau p.1.1 + p.2.2 := by
    simp [pushedFirst, descent, hμ, ht, profile_zero]
  have := plateau_nonneg p.1.1
  obtain ⟨ha1, ha2⟩ := abs_le.1 h1
  obtain ⟨hy, hlow⟩ := hA _ hs ((abs_add_le _ _).trans (by linarith))
    (by rw [hz]; linarith)
  rw [hz, plateau_of_sq_le (by nlinarith [sq_abs p.1.1, abs_nonneg p.1.1,
    show |p.1.1| ≤ 1 from hy])] at hlow
  linarith

/-- A thin risen sheet misses every set in the plane `t = 0` which near the second cap lies below
height `1/4` and within `|x| ≤ 1`. -/
theorem pushedSecond_notMem {S : Set ((ℝ × ℝ) × ℝ × ℝ)} (hS : ∀ s ∈ S, s.2.2 = 0)
    (hB : ∀ s ∈ S, |s.1.2| ≤ 1 / 2 → -3 ≤ s.2.1 → |s.1.1| ≤ 1 ∧ s.2.1 ≤ 1 / 4)
    {b : ℝ} (hb : |b| ≤ 1 / 4) {p : (ℝ × ℝ) × ℝ × ℝ} (h0 : |p.2.1| ≤ 1 / 4)
    (h1 : |p.2.2| ≤ 1 / 4) : pushedSecond b p ∉ S := by
  intro hs
  have ht : p.1.2 + swing p.1 * shift p.2.2 = 0 := hS _ hs
  have hν : |swing p.1| ≤ 1 := by
    rw [swing, abs_mul, abs_mul, abs_of_nonneg (plateau_nonneg _),
      abs_of_nonneg (plateau_nonneg _)]
    exact mul_le_one₀ (mul_le_one₀ (plateau_le_one _) (abs_nonneg _) (abs_sgnStep_le_one _))
      (plateau_nonneg _) (plateau_le_one _)
  have hle : |p.1.2| ≤ 1 := by
    rw [show p.1.2 = -(swing p.1 * shift p.2.2) by linarith, abs_neg, abs_mul]
    exact mul_le_one₀ hν (abs_nonneg _) (abs_shift_le_one (h1.trans_lt (by norm_num)))
  have hz : (pushedSecond b p).2.1 = -2 + (level + 2) * plateau p.1.1 + p.2.2 := by
    simp [pushedSecond, ascent, plateau_of_sq_le (y := p.1.2 / 2)
      (by rw [div_pow]; nlinarith [sq_abs p.1.2, abs_nonneg p.1.2])]
  obtain ⟨hl, -⟩ := level_mem
  have hnn : 0 ≤ (level + 2) * plateau p.1.1 := mul_nonneg (by linarith) (plateau_nonneg _)
  obtain ⟨hb1, hb2⟩ := abs_le.1 h1
  obtain ⟨hx, hhigh⟩ := hB _ hs ((abs_add_le _ _).trans (by linarith))
    (by rw [hz]; linarith)
  rw [hz, plateau_of_sq_le (by nlinarith [sq_abs p.1.1, abs_nonneg p.1.1,
    show |p.1.1| ≤ 1 from hx])] at hhigh
  linarith

/-- The cores of two pushed sheets from different caps meet in exactly two points. -/
theorem pushedFirst_core_eq_second_iff {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4)
    (q q' : ℝ × ℝ) :
    pushedFirst a (q, 0, 0) = pushedSecond b (q', 0, 0) ↔
      ∃ s ∈ ({1, -1} : Set ℝ), q = (b, s * meetTime) ∧ q' = (a, s * meetTime) := by
  have hpa : plateau a = 1 := plateau_of_sq_le (by nlinarith [sq_abs a, abs_nonneg a])
  have hpb : plateau b = 1 := plateau_of_sq_le (by nlinarith [sq_abs b, abs_nonneg b])
  obtain ⟨hm, hm'⟩ := meetTime_mem
  have hsm : meetTime ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have hpm : profile meetTime = exp (-1) := by
    rw [profile_of_abs_lt_one (by rw [abs_of_pos (by linarith)]; linarith), hsm]
    norm_num
  constructor
  · intro h
    simp only [pushedFirst, pushedSecond, add_zero, mul_zero, shift_zero, Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, hz, ht⟩ := h
    rw [descent, ascent, ← hx, hy, hpa, hpb, mul_one, mul_one, ← ht] at hz
    obtain ⟨hl, hl'⟩ := level_mem
    have h2 : plateau (q.2 / 2) = 1 := by
      by_cases hq : |q.2| < 1
      · exact plateau_of_sq_le (by nlinarith [sq_abs q.2, abs_nonneg q.2])
      · rw [profile_of_one_le_abs (not_lt.1 hq), mul_zero] at hz
        nlinarith [plateau_le_one (q.2 / 2), plateau_nonneg (q.2 / 2)]
    rw [h2, mul_one] at hz
    have hpr : profile q.2 = exp (-1) := by rw [level] at hz; linarith
    have hlt : |q.2| < 1 := not_le.1 fun h1 => by
      rw [profile_of_one_le_abs h1] at hpr
      exact (exp_pos _).ne' hpr.symm
    have habs := shift_profile hlt
    rw [hpr, sub_self, mul_zero, shift_zero] at habs
    rcases abs_eq (by linarith) |>.1 (sub_eq_zero.1 habs.symm) with h' | h'
    · exact ⟨1, by simp, Prod.ext hy (by simp [h']), Prod.ext hx.symm (by simp [← ht, h'])⟩
    · exact ⟨-1, by simp, Prod.ext hy (by simp [h']), Prod.ext hx.symm (by simp [← ht, h'])⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    have hp : profile (s * meetTime) = exp (-1) := by
      rcases hs with rfl | rfl
      · rw [one_mul, hpm]
      · rw [profile, neg_one_mul, neg_sq, ← profile, hpm]
    have hss : (s * meetTime) ^ 2 = 1 / 2 := by
      rcases hs with rfl | rfl <;> rw [mul_pow] <;> norm_num [hsm]
    simp only [pushedFirst, pushedSecond, descent, ascent, hpa, hpb, hp, level, add_zero,
      mul_zero, mul_one, shift_zero, plateau_of_sq_le (y := s * meetTime / 2)
      (by rw [div_pow, hss]; norm_num), Prod.mk.injEq, true_and, and_true]
    ring

/-- Near each meeting point the squares of the two pushed sheets are exchanged: with core
parameter `(v₀, v₁)` and fibre `(w₀, w₁)` on the first sheet, the fibre is `(v₀, v₁)` and the
core parameter is `(w₀, w₁)` on the second. -/
theorem pushedFirst_eq_second {a b s v₀ v₁ w₀ w₁ : ℝ} (hs : s ∈ ({1, -1} : Set ℝ))
    (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) (hv₀ : |v₀| ≤ 1 / 8) (hv₁ : |v₁| ≤ 1 / 8)
    (hw₀ : |w₀| ≤ 1 / 8) (hw₁ : |w₁| ≤ 1 / 8) :
    pushedFirst a ((b + v₀, s * (meetTime + shift v₁)), w₀, w₁) =
      pushedSecond b ((a + w₀, s * (meetTime - w₁)), v₀, v₁) := by
  obtain ⟨he, he'⟩ := exp_neg_one_mem
  obtain ⟨hm, hm'⟩ := meetTime_mem
  obtain ⟨hv, hv'⟩ := abs_le.1 hv₁
  obtain ⟨hw, hw'⟩ := abs_le.1 hw₁
  set L := 1 - log (exp (-1) - v₁ / 3) with hL
  set T := √(1 - L⁻¹) with hTd
  have hTs : meetTime + shift v₁ = T := by rw [shift, hTd, hL]; ring
  have hLpos : 1 < L := by
    have := log_neg (x := exp (-1) - v₁ / 3) (by linarith) (by linarith)
    linarith
  have hLi : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hLpos
  have hT2 : T ^ 2 = 1 - L⁻¹ := sq_sqrt (by linarith)
  have hT1 : |T| < 1 := by
    have hLp : 0 < L⁻¹ := by positivity
    nlinarith [sq_abs T, abs_nonneg T]
  have hpT : profile T = exp (-1) - v₁ / 3 := by
    rw [profile_of_abs_lt_one hT1, hT2, sub_sub_cancel, inv_inv, hL, sub_sub_cancel,
      exp_log (by linarith)]
  obtain ⟨hlo, hhi⟩ : T ^ 2 ∈ Ioo (1 / 3 : ℝ) (3 / 5) :=
    sq_mem_Ioo_of_profile_near (by
      rw [hpT, sub_right_comm, sub_self, zero_sub, abs_neg, abs_le]
      exact ⟨by linarith, by linarith⟩)
  have hT0 : 0 ≤ T := sqrt_nonneg _
  have hTl : 1 / 2 ≤ T := by nlinarith
  have hsT : (s * T) ^ 2 = T ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hps : profile (s * T) = exp (-1) - v₁ / 3 := by
    rw [profile, hsT, ← profile, hpT]
  have hsq : ∀ x : ℝ, |x| ≤ 3 / 8 → (4 * x) ^ 2 ≤ 3 ∧ x ^ 2 ≤ 3 := fun x hx =>
    ⟨by nlinarith [sq_abs x, abs_nonneg x], by nlinarith [sq_abs x, abs_nonneg x]⟩
  obtain ⟨hy4, hy1⟩ := hsq (b + v₀) ((abs_add_le _ _).trans (by linarith))
  obtain ⟨hx4, hx1⟩ := hsq (a + w₀) ((abs_add_le _ _).trans (by linarith))
  have hs1 : sgnStep (s * T) = s ∧ sgnStep (s * (meetTime - w₁)) = s := by
    rcases hs with rfl | rfl
    · exact ⟨sgnStep_of_le (by linarith only [hTl]), sgnStep_of_le (by linarith only [hm, hw'])⟩
    · exact ⟨sgnStep_of_le_neg (by linarith only [hTl]),
        sgnStep_of_le_neg (by linarith only [hm, hw'])⟩
  have hband : band (s * T) = 1 :=
    band_of_mem ⟨by rw [hsT]; linarith only [hlo], by rw [hsT]; linarith only [hhi]⟩
  have hs2 : (s * (meetTime - w₁)) ^ 2 ≤ 3 := by
    have hd : |meetTime - w₁| ≤ 1 :=
      abs_le.2 ⟨by linarith only [hm, hw'], by linarith only [hm', hw]⟩
    have hd' : (meetTime - w₁) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hd
    rcases hs with rfl | rfl <;> linarith only [hd', mul_pow (-1 : ℝ) (meetTime - w₁) 2]
  have hμ : tilt (b + v₀, s * T) = -s := by
    rw [tilt, plateau_of_sq_le hy4, hband, hs1.1]; ring
  have hν : swing (a + w₀, s * (meetTime - w₁)) = s := by
    rw [swing, plateau_of_sq_le hx4, plateau_of_sq_le hs2, hs1.2]; ring
  have hshift : shift v₁ = T - meetTime := by linarith
  simp only [pushedFirst, pushedSecond, hTs, hμ, hν, Prod.mk.injEq, true_and]
  refine ⟨?_, by rw [hshift]; ring⟩
  simp only [descent, ascent, plateau_of_sq_le hy1, plateau_of_sq_le hx1, hps,
    plateau_of_sq_le (y := s * (meetTime - w₁) / 2) (by rw [div_pow]; linarith), level]
  rcases hs with rfl | rfl <;> ring

end TopologicalFour.PushOff
