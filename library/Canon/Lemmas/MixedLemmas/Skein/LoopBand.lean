/-
A band of the thickened half-plane that slides down to a flat band about an arc of parabola.
-/
import Canon.Lemmas.SurfaceDiagram.Parabolas
import Canon.Lemmas.MixedLemmas.Skein.BoundarySlide
import Canon.Skein.MarkedLink

/-!
# A loop at a marked point

For `k > 1` a band leaves the vertical line over the boundary point `(0, k)` of the half-plane at
the height `log (k - 1)`, runs round a loop and comes back to this line at the height `log (k + 1)`.
Its ends are segments of length `1 / 4` about `(0, k)`.  Sliding the half-plane down by `exp h` at
the height `h` carries it to a flat band about the arc of parabola `x₀ = 1 - x₁²`, whose ends are
`(0, 1)` and `(0, -1)`.

## Main results

* `MixedLemmas.Skein.Loop.isMarkedLinkParam_loop`: the loop is a link of the half-plane with one
  marked point, which may be any point of the segment `[k - 1 / 8, k + 1 / 8]`.
* `MixedLemmas.Skein.Loop.slideFlow_loop`: the loop slides down to a flat band about the parabola.
* `MixedLemmas.Skein.Loop.heights_slideFlow_loop`: the loop slides down to the graph of a smooth
  function.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram _root_.Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein.Loop

variable {k : ℝ}

/-! ### The band -/

/-- The first coordinate of the loop. -/
def loopX (p : ℝ × ℝ) : ℝ := (1 - (1 - 2 * p.1) ^ 2) * (1 + p.2 / 8) ^ 2

/-- The second coordinate of the loop about `(0, k)`. -/
def loopY (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  k + ((1 - 2 * p.1) * (p.2 / 8) + (1 - 2 * p.1) * (1 - (1 - 2 * p.1) ^ 2) / 2)

/-- The height of the loop grows from `log (k - 1)` to `log (k + 1)` along it. -/
def loopZ (k : ℝ) (p : ℝ × ℝ) : ℝ := Real.log (k - ((1 - 2 * p.1) + (1 - 2 * p.1) ^ 3) / 2)

/-- The loop about the boundary point `(0, k)`, as a band in the thickened half-plane. -/
def loop (k : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  HalfPlaneBand.band loopX (loopY k) (loopZ k)

/-- The derivative of the first coordinate of the loop. -/
theorem hasFDerivAt_loopX (p : ℝ × ℝ) :
    HasFDerivAt loopX ((4 * (1 - 2 * p.1) * (1 + p.2 / 8) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - (1 - 2 * p.1) ^ 2) * ((1 + p.2 / 8) / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine HalfPlaneBand.hasFDerivAt_mul_fst_snd (a := fun t => 1 - (1 - 2 * t) ^ 2)
    (b := fun s => (1 + s / 8) ^ 2) ?_ ?_
  · have h := ((((hasDerivAt_id p.1).const_mul 2).const_sub 1).pow 2).const_sub 1
    refine h.congr_deriv ?_
    simp
    ring
  · have h := (((hasDerivAt_id p.2).div_const 8).const_add 1).pow 2
    refine h.congr_deriv ?_
    simp
    ring

/-- The derivative of the second coordinate of the loop. -/
theorem hasFDerivAt_loopY (p : ℝ × ℝ) :
    HasFDerivAt (loopY k) ((3 * (1 - 2 * p.1) ^ 2 - 1 - p.2 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - 2 * p.1) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (1 - 2 * q.1) * (q.2 / 8)) _ p :=
    HalfPlaneBand.hasFDerivAt_mul_fst_snd (a := fun t => 1 - 2 * t) (b := fun s => s / 8)
      (((hasDerivAt_id p.1).const_mul 2).const_sub 1) ((hasDerivAt_id p.2).div_const 8)
  have h2 : HasDerivAt (fun t : ℝ => (1 - 2 * t) * (1 - (1 - 2 * t) ^ 2) / 2)
      (3 * (1 - 2 * p.1) ^ 2 - 1) p.1 := by
    have h0 := ((hasDerivAt_id p.1).const_mul 2).const_sub 1
    have h := (h0.mul ((h0.pow 2).const_sub 1)).div_const 2
    refine h.congr_deriv ?_
    simp
    ring
  refine ((h1.add (h2.comp_hasFDerivAt p hasFDerivAt_fst)).const_add k).congr_fderiv ?_
  ext <;> simp <;> ring

/-- The projection of the loop to the half-plane is an immersion. -/
theorem eq_zero_of_deriv {p : ℝ × ℝ} (hp : p ∈ bandRect) (v : ℝ × ℝ)
    (h1 : ((4 * (1 - 2 * p.1) * (1 + p.2 / 8) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - (1 - 2 * p.1) ^ 2) * ((1 + p.2 / 8) / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ) v = 0)
    (h2 : ((3 * (1 - 2 * p.1) ^ 2 - 1 - p.2 / 4) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 - 2 * p.1) / 8) • ContinuousLinearMap.snd ℝ ℝ ℝ) v = 0) : v = 0 := by
  obtain ⟨t, s⟩ := p
  obtain ⟨x, y⟩ := v
  have hs : -1 ≤ s := hp.2.1
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at h1 h2
  set u := 1 - 2 * t with hu
  have hr : 0 < 1 + s / 8 := by linarith
  -- the determinant
  have hd : 0 < 2 * (1 + s / 8) - (1 - u ^ 2) * (1 + 3 * u ^ 2) := by
    nlinarith [sq_nonneg (3 * u ^ 2 - 1)]
  have e1 : (1 + s / 8) * (2 * (1 + s / 8) - (1 - u ^ 2) * (1 + 3 * u ^ 2)) * x = 0 := by
    linear_combination (u / 2) * h1 - (1 - u ^ 2) * (1 + s / 8) * h2
  have e2 : (1 + s / 8) * (2 * (1 + s / 8) - (1 - u ^ 2) * (1 + 3 * u ^ 2)) * y = 0 := by
    linear_combination 4 * (4 * u * (1 + s / 8) ^ 2) * h2 - 4 * (3 * u ^ 2 - 1 - s / 4) * h1
  have h0 := (mul_pos hr hd).ne'
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_left h0) ((mul_eq_zero.1 e2).resolve_left h0)

/-- On the rectangle the parameter `1 - 2 t` lies between `-1` and `1`. -/
theorem sq_le_one {p : ℝ × ℝ} (hp : p ∈ bandRect) : (1 - 2 * p.1) ^ 2 ≤ 1 := by
  have h0 := hp.1.1
  have h1 := hp.1.2
  nlinarith

/-- The loop lies in the half-plane. -/
theorem loopX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ loopX p :=
  mul_nonneg (sub_nonneg.2 (sq_le_one hp)) (sq_nonneg _)

/-- The loop meets the boundary line exactly in its two ends. -/
theorem loopX_eq_zero_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    loopX p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  have hr : 0 < 1 + p.2 / 8 := by linarith [hp.2.1]
  rw [loopX, mul_eq_zero, or_iff_left (pow_pos hr 2).ne',
    show 1 - (1 - 2 * p.1) ^ 2 = 4 * (p.1 * (1 - p.1)) by ring, mul_eq_zero, mul_eq_zero,
    or_iff_right four_ne_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The argument of the logarithm in the height of the loop is positive. -/
theorem exp_loopZ_pos (hk : 1 < k) {u : ℝ} (hu : u ^ 2 ≤ 1) : 0 < k - (u + u ^ 3) / 2 := by
  nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1), abs_le_one_iff_mul_self_le_one.2
    (by nlinarith : u * u ≤ 1)]

/-- The height of the loop is smooth. -/
theorem contDiffOn_loopZ (hk : 1 < k) : ContDiffOn ℝ ∞ (loopZ k) bandRect := by
  refine ContDiffOn.log (by fun_prop) fun p hp => (exp_loopZ_pos hk (sq_le_one hp)).ne'

/-- The loop is an embedded band. -/
theorem injOn_loop (hk : 1 < k) : InjOn (loop k) bandRect := by
  intro p hp q hq h
  obtain ⟨h1, h2, h3⟩ := (HalfPlaneBand.band_eq_iff (loopX_nonneg hp) (loopX_nonneg hq)).1 h
  have hu : 1 - 2 * p.1 = 1 - 2 * q.1 := by
    have h4 := Real.log_injOn_pos (exp_loopZ_pos hk (sq_le_one hp))
      (exp_loopZ_pos hk (sq_le_one hq)) h3
    have h5 : ((1 - 2 * p.1) - (1 - 2 * q.1)) * (1 + ((1 - 2 * p.1) ^ 2 +
        (1 - 2 * p.1) * (1 - 2 * q.1) + (1 - 2 * q.1) ^ 2)) = 0 := by
      linear_combination -2 * h4
    refine sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (ne_of_gt ?_))
    nlinarith [sq_nonneg ((1 - 2 * p.1) + (1 - 2 * q.1)), sq_nonneg (1 - 2 * p.1),
      sq_nonneg (1 - 2 * q.1)]
  have hs : p.2 = q.2 := by
    rw [loopX, loopX, hu] at h1
    rw [loopY, loopY, hu] at h2
    by_cases h0 : 1 - 2 * q.1 = 0
    · rw [h0] at h1
      have hp2 := hp.2.1
      have hq2 := hq.2.1
      nlinarith
    · have h4 : (1 - 2 * q.1) * (p.2 - q.2) = 0 := by linear_combination 8 * h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h0)
  exact Prod.ext (by linarith) hs

/-- The loop is smooth. -/
theorem contMDiffOn_loop (hk : 1 < k) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (loop k) bandRect := by
  refine HalfPlaneBand.contMDiffOn_band ?_ ?_ (contDiffOn_loopZ hk) fun _ hq => loopX_nonneg hq
  · unfold loopX
    fun_prop
  · unfold loopY
    fun_prop

/-- The loop is an embedded rectangle that meets the boundary in its two ends. -/
theorem isBandSystem_loop (hk : 1 < k) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => loop k) := by
  refine HalfPlaneBand.isBandSystem_single (contMDiffOn_loop hk) (fun p hp => ?_) (injOn_loop hk)
    fun p hp => ?_
  · exact HalfPlaneBand.injective_mfderivWithin_band hp
      (HalfPlaneBand.uniqueMDiffOn_bandRect p hp) (hasFDerivAt_loopX p).hasFDerivWithinAt
      (hasFDerivAt_loopY p).hasFDerivWithinAt
      (((contDiffOn_loopZ hk).differentiableOn (by simp) p hp).hasFDerivWithinAt)
      (fun _ hq => loopX_nonneg hq) fun v h1 h2 _ => eq_zero_of_deriv hp v h1 h2
  · rw [loop, HalfPlaneBand.band_mem_boundary_iff, ← loopX_eq_zero_iff hp]
    exact ⟨fun h => le_antisymm h (loopX_nonneg hp), fun h => h.le⟩

/-- The loop is flat, so it is untwisted. -/
theorem isUntwistedBand_loop (hk : 1 < k) : IsUntwistedBand (𝓡∂ 2) (loop k) := by
  refine ⟨fun _ _ => loop k, HalfPlaneBand.isSmoothBandDeformation_const (fun i => i.elim0)
    fun _ => contMDiffOn_loop hk, fun _ _ => isBandSystem_loop hk, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, fun p hp => ?_⟩
  exact HalfPlaneBand.injective_mfderivWithin_pt hp (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
    (hasFDerivAt_loopX p).hasFDerivWithinAt (hasFDerivAt_loopY p).hasFDerivWithinAt
    (fun _ hq => loopX_nonneg hq) fun v h1 h2 => eq_zero_of_deriv hp v h1 h2

/-- The ends of the loop are segments about the boundary point `(0, k)`. -/
theorem loop_fst_eq_bpt_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) (h : p.1 = 0 ∨ p.1 = 1) {b : ℝ} :
    (loop k p).1 = bpt b ↔ p.2 = 8 * ((1 - 2 * p.1) * (b - k)) := by
  have h0 : (loop k p).1.1 0 = 0 := by
    show (HalfPlaneBand.pt (loopX p) (loopY k p)).1 0 = 0
    rw [HalfPlaneBand.pt_val_zero, (loopX_eq_zero_iff hp).2 h, max_self]
  have h1 : (loop k p).1.1 1 = k + (1 - 2 * p.1) * (p.2 / 8) := by
    show (HalfPlaneBand.pt (loopX p) (loopY k p)).1 1 = _
    rw [HalfPlaneBand.pt_val_one, loopY]
    rcases h with h | h <;> rw [h] <;> ring
  have hu : (1 - 2 * p.1) ^ 2 = 1 := by
    rcases h with h | h <;> rw [h] <;> norm_num
  constructor
  · intro hb
    rw [hb, bpt_val_one] at h1
    linear_combination -p.2 * hu - 8 * (1 - 2 * p.1) * h1
  · intro hs
    refine halfPlane_ext (by rw [h0, bpt_val_zero]) ?_
    rw [h1, bpt_val_one, hs]
    linear_combination (b - k) * hu

/-- The ends of the centre line are points of the rectangle. -/
theorem mk_zero_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 0) : ℝ × ℝ) ∈ bandRect :=
  ⟨ht, by norm_num⟩

/-- The centre line of the loop about `(0, k)` ends over this point. -/
theorem loop_fst_zero {t : ℝ} (ht : t = 0 ∨ t = 1) : (loop k (t, 0)).1 = bpt k :=
  (loop_fst_eq_bpt_iff (mk_zero_mem_bandRect (by rcases ht with rfl | rfl <;> norm_num)) ht).2
    (by simp)

/-- The loop is a link of the half-plane with one marked point, for each marked point which is at
most `1 / 8` away from `(0, k)`. -/
theorem isMarkedLinkParam_loop (hk : 1 < k) {b : ℝ} (hb : |b - k| ≤ 1 / 8) :
    IsMarkedLinkParam (𝓡∂ 2) {bpt b}
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => loop k) := by
  refine ⟨isBandSystem_loop hk, fun _ p _ q _ hpq _ => ?_, fun _ t ht => ?_,
    fun _ => isUntwistedBand_loop hk⟩
  · show loopZ k p = loopZ k q
    rw [loopZ, loopZ, hpq]
  · have ht' : t = 0 ∨ t = 1 := ht
    obtain ⟨hb0, hb1⟩ := abs_le.1 hb
    have hm : ((t, 8 * ((1 - 2 * t) * (b - k))) : ℝ × ℝ) ∈ bandRect := by
      rcases ht' with rfl | rfl
      · exact ⟨by norm_num, by constructor <;> dsimp only <;> linarith⟩
      · exact ⟨by norm_num, by constructor <;> dsimp only <;> linarith⟩
    refine ⟨_, ⟨hm, rfl, (loop_fst_eq_bpt_iff hm ht').2 rfl⟩, ?_⟩
    rintro ⟨t', s⟩ ⟨hp, rfl, hB⟩
    exact Prod.ext rfl ((loop_fst_eq_bpt_iff hp ht').1 hB)

/-! ### The loop slides down to the parabola -/

/-- A smooth function on the half-plane which along the parabolas `x₀ + x₁² = r²`, for `r` near
`1`, grows from `-1` to `1`. -/
def level (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 1 * Real.smoothTransition (4 * (y 0 + y 1 ^ 2) - 1) / √(y 0 + y 1 ^ 2)

/-- The level function is smooth on the half-plane. -/
theorem contDiffAt_level {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) :
    ContDiffAt ℝ ∞ level y := by
  have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y 0 + y 1 ^ 2 := by fun_prop
  rcases (add_nonneg hy (sq_nonneg (y 1))).eq_or_lt with h | h
  · have hc : ∀ᶠ z in 𝓝 y, 4 * (z 0 + z 1 ^ 2) < 1 :=
      (continuous_const.mul h0.continuous).continuousAt.eventually_lt_const
        (show (4 : ℝ) * (y 0 + y 1 ^ 2) < 1 by rw [← h]; norm_num)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc] with z hz
    rw [level, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_div]
  · refine ContDiffAt.div ?_ (h0.contDiffAt.sqrt h.ne') (Real.sqrt_pos.2 h).ne'
    refine ContDiffAt.mul (by fun_prop) ?_
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul h0).sub contDiff_const)).contDiffAt

/-- The level function takes values between `-1` and `1` on the half-plane. -/
theorem level_sq_le_one {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) : level y ^ 2 ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * (y 0 + y 1 ^ 2) - 1)
  have h2 := Real.smoothTransition.le_one (4 * (y 0 + y 1 ^ 2) - 1)
  have h3 : 0 ≤ y 0 + y 1 ^ 2 := add_nonneg hy (sq_nonneg _)
  rw [level, div_pow, Real.sq_sqrt h3, mul_pow]
  refine div_le_one_of_le₀ ?_ h3
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith :
    Real.smoothTransition (4 * (y 0 + y 1 ^ 2) - 1) ^ 2 ≤ 1) (sq_nonneg (y 1))]

/-- The heights of the loop, as a function on the half-plane to which it slides down. -/
def heights (k : ℝ) (x : EuclideanHalfSpace 2) : ℝ :=
  Real.log (k - (level x.1 + level x.1 ^ 3) / 2)

/-- The height function is smooth. -/
theorem contMDiff_heights (hk : 1 < k) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (heights k) := by
  intro x
  have h1 := contDiffAt_level x.2
  have h2 : ContDiffAt ℝ ∞ (fun y => Real.log (k - (level y + level y ^ 3) / 2)) x.1 :=
    (contDiffAt_const.sub ((h1.add (h1.pow 3)).div_const 2)).log
      (exp_loopZ_pos hk (level_sq_le_one x.2)).ne'
  exact h2.contMDiffAt.comp x (ModelWithCorners.contMDiff (I := 𝓡∂ 2) x)

/-- The loop slides down to a flat band about the parabola. -/
theorem slideFlow_loop (hk : 1 < k) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (slideFlow (-1) (Real.exp (loop k p).2) (loop k p).1).1 0 =
        (1 - (1 - 2 * p.1) ^ 2) * (1 + p.2 / 8) ^ 2 ∧
      (slideFlow (-1) (Real.exp (loop k p).2) (loop k p).1).1 1 =
        (1 - 2 * p.1) * (1 + p.2 / 8) := by
  have h0 : (loop k p).1.1 0 = loopX p := by
    show (HalfPlaneBand.pt (loopX p) (loopY k p)).1 0 = _
    rw [HalfPlaneBand.pt_val_zero, max_eq_left (loopX_nonneg hp)]
  have h1 : (loop k p).1.1 1 = loopY k p := HalfPlaneBand.pt_val_one _ _
  have h2 : Real.exp (loop k p).2 = k - ((1 - 2 * p.1) + (1 - 2 * p.1) ^ 3) / 2 :=
    Real.exp_log (exp_loopZ_pos hk (sq_le_one hp))
  refine ⟨?_, ?_⟩
  · rw [slideFlow_val_zero, h0, loopX]
  · rw [slideFlow_val_one, h1, h2, loopY]
    ring

/-- The height of a point of the loop is the value of the height function at the point to which it
slides down. -/
theorem heights_slideFlow_loop (hk : 1 < k) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    heights k (slideFlow (-1) (Real.exp (loop k p).2) (loop k p).1) = (loop k p).2 := by
  obtain ⟨h0, h1⟩ := slideFlow_loop hk hp
  have hr : 7 / 8 ≤ 1 + p.2 / 8 := by linarith [hp.2.1]
  have hl : level (slideFlow (-1) (Real.exp (loop k p).2) (loop k p).1).1 = 1 - 2 * p.1 := by
    rw [level, h0, h1, show (1 - (1 - 2 * p.1) ^ 2) * (1 + p.2 / 8) ^ 2 +
      ((1 - 2 * p.1) * (1 + p.2 / 8)) ^ 2 = (1 + p.2 / 8) ^ 2 by ring,
      Real.smoothTransition.one_of_one_le (by nlinarith),
      Real.sqrt_sq (by linarith), mul_one, mul_div_cancel_right₀ _ (by linarith)]
  rw [heights, hl]
  rfl

end MixedLemmas.Skein.Loop
