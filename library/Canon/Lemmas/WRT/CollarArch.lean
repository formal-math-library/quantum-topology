/-
A flat arch in the collar of a bordism, from one strand of a cable of two to the other.
-/
import Canon.Bordism.Basic
import Canon.Skein.CableCentre
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Tangle.CollaredCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A flat arch in a collar

Let `γ` be an embedded interval in the outgoing end of a 3-dimensional bordism.  The flat
rectangle over `γ` in the collar carries a band from the interval `γ '' [-3/4, -1/4]` to the
interval `γ '' [1/4, 3/4]`, the two strands of a cable of two of `γ`: the cone over a smooth
plane curve which is vertical near both of its ends.  It is a relative framed link with these two
framed points, respects their directions and is a product near the boundary.

## Main results

* `WRT.CollarArch.isRelLink_arch`: the arch is such a relative framed link.
* `WRT.CollarArch.outCollar_mem_arch_iff`: below the height `1/12` it is the product of the two
  strands with the normal coordinate.
* `WRT.CollarArch.arch_subset`: it lies over `γ '' [-3/4, 3/4]`, at heights at most `1`.
* `WRT.CollarArch.isConnected_arch`: it is connected.
-/

open scoped Manifold ContDiff
open Set TangleB.Curve

noncomputable section

namespace WRT.CollarArch

/-! ### The band in the half plane -/

/-- The height of the point `(s, t)` of the arch. -/
def height (q : ℝ × ℝ) : ℝ := (1 / 2 + q.2 / 4) * smoothHump q.1

/-- The position along the interval of the point `(s, t)` of the arch. -/
def position (q : ℝ × ℝ) : ℝ := (1 / 2 + q.2 / 4) * (2 * smoothStep q.1 - 1)

/-- The parameter rectangle. -/
abbrev domain : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height :=
  (contDiff_const.add (contDiff_snd.div_const 4)).mul (smoothHump_contDiff.comp contDiff_fst)

/-- The position is smooth. -/
theorem contDiff_position : ContDiff ℝ ∞ position :=
  (contDiff_const.add (contDiff_snd.div_const 4)).mul
    ((contDiff_const.mul (smoothStep_contDiff.comp contDiff_fst)).sub contDiff_const)

/-- The distance `1/2 + t/4` from the middle lies between `1/4` and `3/4`. -/
theorem radius_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    1 / 4 ≤ 1 / 2 + t / 4 ∧ 1 / 2 + t / 4 ≤ 3 / 4 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The hump lies between `0` and `1` on the unit interval, and is at least `1/3` in its middle
third. -/
theorem smoothHump_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 ≤ smoothHump s ∧ smoothHump s ≤ 1) ∧
      (1 / 3 ≤ s → s ≤ 2 / 3 → 1 / 3 ≤ smoothHump s) := by
  have a := smoothStep_nonneg s
  have b := smoothStep_le_one s
  rw [smoothHump_eq]
  refine ⟨⟨?_, ?_⟩, fun h h' => ?_⟩
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]

/-- The height is nonnegative and at most `3/4`. -/
theorem height_mem {q : ℝ × ℝ} (hq : q ∈ domain) : 0 ≤ height q ∧ height q ≤ 1 := by
  obtain ⟨h1, h2⟩ := radius_mem hq.2
  obtain ⟨⟨h3, h4⟩, -⟩ := smoothHump_bounds hq.1
  exact ⟨mul_nonneg (by linarith) h3, by rw [height]; nlinarith⟩

/-- The position lies in `[-3/4, 3/4]`. -/
theorem position_mem {q : ℝ × ℝ} (hq : q ∈ domain) :
    position q ∈ Icc (-(3 / 4) : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := radius_mem hq.2
  have a := smoothStep_nonneg q.1
  have b := smoothStep_le_one q.1
  constructor <;> rw [position] <;> nlinarith

/-- The position lies in `[-1, 1]`. -/
theorem position_mem' {q : ℝ × ℝ} (hq : q ∈ domain) : position q ∈ Icc (-1 : ℝ) 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (position_mem hq)

/-- The height vanishes exactly on the two ends. -/
theorem height_eq_zero_iff {q : ℝ × ℝ} (hq : q ∈ domain) :
    height q = 0 ↔ q.1 = 0 ∨ q.1 = 1 := by
  obtain ⟨h1, -⟩ := radius_mem hq.2
  rw [height, mul_eq_zero, or_iff_right (by linarith : (1 / 2 + q.2 / 4 : ℝ) ≠ 0)]
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    exact (smoothHump_pos (lt_of_le_of_ne hq.1.1 (Ne.symm hc.1))
      (lt_of_le_of_ne hq.1.2 hc.2)).ne' h
  · rintro (h | h) <;> rw [h]
    · exact smoothHump_of_le (by norm_num)
    · rw [smoothHump_of_ge (by norm_num)]; norm_num

/-- The rate at which the plane curve turns around the origin. -/
def turn (s : ℝ) : ℝ :=
  2 * deriv smoothStep s * smoothHump s
    - (2 * smoothStep s - 1) *
      (1 + ((-2) * smoothStep s + (1 - 2 * s) * deriv smoothStep s))

/-- The curve turns around the origin in the positive sense. -/
theorem turn_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < turn s := by
  have hd := deriv_smoothStep_nonneg s
  have hg := (smoothHump_bounds hs).1.1
  have h2 : 0 ≤ 2 * deriv smoothStep s * smoothHump s := by positivity
  rcases lt_trichotomy s (1 / 2) with h | h | h
  · have hT := smoothStep_lt_half h
    have h3 : 0 ≤ (1 - 2 * smoothStep s) * ((1 - 2 * s) * deriv smoothStep s) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hd)
    have h4 : 0 < (1 - 2 * smoothStep s) ^ 2 := by nlinarith
    simp only [turn]
    nlinarith
  · subst h
    have hT : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
    simp only [turn, smoothStep_hasDerivAt_half.deriv, smoothHump_half, hT]
    norm_num
  · have hT := half_lt_smoothStep h
    have h3 : 0 ≤ (2 * smoothStep s - 1) * ((2 * s - 1) * deriv smoothStep s) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hd)
    have h4 : 0 < (2 * smoothStep s - 1) ^ 2 := by nlinarith
    simp only [turn]
    nlinarith

/-- Different points of the rectangle have different height or position. -/
theorem height_position_injective {q q' : ℝ × ℝ} (hq : q ∈ domain) (hq' : q' ∈ domain)
    (h : height q = height q') (h' : position q = position q') : q = q' := by
  obtain ⟨r0, -⟩ := radius_mem hq.2
  obtain ⟨r0', -⟩ := radius_mem hq'.2
  suffices hs : q.1 = q'.1 by
    refine Prod.ext hs ?_
    by_cases hg : smoothHump q.1 = 0
    · have hf : (2 * smoothStep q.1 - 1) ≠ 0 := fun hf => by
        have hh := smoothStep_eq_half_iff.1 (by linarith : smoothStep q.1 = 1 / 2)
        rw [hh, smoothHump_half] at hg
        norm_num at hg
      rw [position, position, ← hs] at h'
      linarith [mul_right_cancel₀ hf h']
    · rw [height, height, ← hs] at h
      linarith [mul_right_cancel₀ hg h]
  have hpos : ∀ {q : ℝ × ℝ}, q ∈ domain → q.1 ∈ Ioo (0 : ℝ) 1 → 0 < height q := fun hq h =>
    mul_pos (by linarith [(radius_mem hq.2).1]) (smoothHump_pos h.1 h.2)
  by_cases hend : q.1 = 0 ∨ q.1 = 1
  · have hend' : q'.1 = 0 ∨ q'.1 = 1 :=
      (height_eq_zero_iff hq').1 (h ▸ (height_eq_zero_iff hq).2 hend)
    have h0 : smoothStep (0 : ℝ) = 0 := smoothStep_of_le (by norm_num)
    have h1 : smoothStep (1 : ℝ) = 1 := smoothStep_of_ge (by norm_num)
    rcases hend with e | e <;> rcases hend' with e' | e' <;> rw [e, e'] <;> exfalso <;>
      rw [position, position, e, e', h0, h1] at h' <;> linarith
  have hin : q.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [not_or] at hend
    exact ⟨lt_of_le_of_ne hq.1.1 (Ne.symm hend.1), lt_of_le_of_ne hq.1.2 hend.2⟩
  have hin' : q'.1 ∈ Ioo (0 : ℝ) 1 := by
    have hne : height q' ≠ 0 := h ▸ (hpos hq hin).ne'
    have := mt (height_eq_zero_iff hq').2 hne
    rw [not_or] at this
    exact ⟨lt_of_le_of_ne hq'.1.1 (Ne.symm this.1), lt_of_le_of_ne hq'.1.2 this.2⟩
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => (2 * smoothStep s - 1) / smoothHump s)
      (turn s / smoothHump s ^ 2) s := fun s hs => by
    have h1 : HasDerivAt (fun s => 2 * smoothStep s - 1) (2 * deriv smoothStep s) s :=
      ((smoothStep_differentiableAt s).hasDerivAt.const_mul 2).sub_const 1
    exact h1.div (smoothHump_hasDerivAt s) (smoothHump_pos hs.1 hs.2).ne'
  have hmono : StrictMonoOn (fun s => (2 * smoothStep s - 1) / smoothHump s) (Ioo 0 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => div_pos (turn_pos (Ioo_subset_Icc_self (interior_subset hs)))
        (pow_pos (smoothHump_pos (interior_subset hs).1 (interior_subset hs).2) 2)
  refine hmono.injOn hin hin' ?_
  have e1 : position q / height q = (2 * smoothStep q.1 - 1) / smoothHump q.1 :=
    mul_div_mul_left _ _ (by linarith)
  have e2 : position q' / height q' = (2 * smoothStep q'.1 - 1) / smoothHump q'.1 :=
    mul_div_mul_left _ _ (by linarith)
  change (2 * smoothStep q.1 - 1) / smoothHump q.1 = (2 * smoothStep q'.1 - 1) / smoothHump q'.1
  rw [← e1, ← e2, h, h']

/-- No nonzero vector is killed by the differentials of both height and position. -/
theorem eq_zero_of_fderiv_eq_zero {q : ℝ × ℝ} (hq : q ∈ domain) {v : ℝ × ℝ}
    (h : fderiv ℝ height q v = 0) (h' : fderiv ℝ position q v = 0) : v = 0 := by
  obtain ⟨r0, -⟩ := radius_mem hq.2
  have hr : HasFDerivAt (fun x : ℝ × ℝ => 1 / 2 + x.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_smul (4 : ℝ)⁻¹).const_add
      (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hg := (smoothHump_hasDerivAt q.1).comp_hasFDerivAt q
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  have hf := (((smoothStep_differentiableAt q.1).hasDerivAt.const_mul 2).sub_const
    1).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  have H1 : HasFDerivAt height _ q := hr.mul hg
  have H2 : HasFDerivAt position _ q := hr.mul hf
  rw [H1.fderiv] at h
  rw [H2.fderiv] at h'
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul] at h h'
  have ht := turn_pos hq.1
  have h1 : (1 / 2 + q.2 / 4) * turn q.1 * v.1 = 0 := by
    simp only [turn]
    linear_combination smoothHump q.1 * h' - (2 * smoothStep q.1 - 1) * h
  have hv1 : v.1 = 0 :=
    (mul_eq_zero.1 h1).resolve_left (mul_ne_zero (by linarith) ht.ne')
  rw [hv1] at h h'
  refine Prod.ext hv1 ?_
  by_contra hv2
  replace hv2 : v.2 ≠ 0 := hv2
  have hg0 : smoothHump q.1 = 0 := by
    simpa [hv2] using h
  have hf0 : 2 * smoothStep q.1 - 1 = 0 := by
    simpa [hv2] using h'
  rw [smoothStep_eq_half_iff.1 (by linarith : smoothStep q.1 = 1 / 2), smoothHump_half] at hg0
  norm_num at hg0

/-! ### The band in the collar -/

variable {M N : BordismB.ClosedOrientedManifold 2} (W : BordismB M N) (γ : ℝ → N.carrier)

/-- The point `(s, t)` of the arch. -/
def band (q : ℝ × ℝ) : W.carrier :=
  W.outCollar (Manifold.halfLineMk (height q), γ (position q))

/-- The arch. -/
def arch : Set W.carrier := band W γ '' domain

/-- The two framed points of the arch, the strands of a cable of two. -/
def ends (k : Fin 2) (t : ℝ) : W.carrier :=
  W.outCollar (Manifold.halfLineMk 0, γ (Skein.cableStrand 2 k t))

/-- The strands of a cable of two are `±1/2 + t/4`. -/
theorem cableStrand_two (t : ℝ) :
    Skein.cableStrand 2 0 t = -(1 / 2) + t / 4 ∧ Skein.cableStrand 2 1 t = 1 / 2 + t / 4 := by
  constructor <;> simp [Skein.cableStrand, Skein.cableCentre] <;> ring

/-- On the ends the band runs through the strands. -/
theorem band_ends (t : ℝ) :
    band W γ (0, t) = ends W γ 0 (-t) ∧ band W γ (1, t) = ends W γ 1 t := by
  have h0 : smoothStep (0 : ℝ) = 0 := smoothStep_of_le (by norm_num)
  have h1 : smoothStep (1 : ℝ) = 1 := smoothStep_of_ge (by norm_num)
  have g0 : smoothHump (0 : ℝ) = 0 := smoothHump_of_le (by norm_num)
  have g1 : smoothHump (1 : ℝ) = 0 := by rw [smoothHump_of_ge (by norm_num), sub_self]
  constructor
  · rw [band, ends, height, position, (cableStrand_two _).1, h0, g0, mul_zero]
    congr 3
    ring
  · rw [band, ends, height, position, (cableStrand_two _).2, h1, g1, mul_zero]
    congr 3
    ring

/-- The arch is connected. -/
theorem isConnected_arch (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1)) :
    IsConnected (arch W γ) := by
  refine ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _ ?_
  refine W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp_continuousOn ?_
  exact (Manifold.continuous_halfLineMk.comp_continuousOn
    contDiff_height.continuous.continuousOn).prodMk
    (hγ.continuousOn.comp contDiff_position.continuous.continuousOn fun q hq => position_mem' hq)

/-- The arch lies over `γ '' [-3/4, 3/4]`, at heights at most `1`. -/
theorem arch_subset : arch W γ ⊆
    (fun q : ℝ × ℝ => W.outCollar (Manifold.halfLineMk q.1, γ q.2)) ''
      (Icc 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(height q, position q), ⟨height_mem hq, position_mem hq⟩, rfl⟩

/-- Below the height `1/12` the arch is the product of the two strands with the normal
coordinate. -/
theorem outCollar_mem_arch_iff
    {q : EuclideanHalfSpace 1 × N.carrier} (hq : Manifold.halfLineCoord q.1 < 1 / 12) :
    W.outCollar q ∈ arch W γ ↔
      ∃ k : Fin 2, ∃ t ∈ Icc (-1 : ℝ) 1, γ (Skein.cableStrand 2 k t) = q.2 := by
  have hh0 := Manifold.halfLineCoord_nonneg q.1
  constructor
  · rintro ⟨w, hw, hwq⟩
    have heq := W.injective_outCollar hwq
    have hh : height w < 1 / 12 := by
      have := congrArg (fun p => Manifold.halfLineCoord p.1) heq
      simp only [Manifold.halfLineCoord_mk, max_eq_left (height_mem hw).1] at this
      linarith
    obtain ⟨r0, -⟩ := radius_mem hw.2
    have hg : smoothHump w.1 < 1 / 3 := by
      rw [height] at hh
      by_contra hc
      nlinarith
    have hy : γ (position w) = q.2 := congrArg Prod.snd heq
    by_cases hl : w.1 < 1 / 2
    · have hs : w.1 ≤ 1 / 3 := by
        by_contra hc
        linarith [(smoothHump_bounds hw.1).2 (by linarith) (by linarith)]
      refine ⟨0, -w.2, ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩, ?_⟩
      rw [← hy, (cableStrand_two _).1, position, smoothStep_of_le hs]
      congr 1
      ring
    · have hs : 2 / 3 ≤ w.1 := by
        by_contra hc
        linarith [(smoothHump_bounds hw.1).2 (by linarith) (by linarith)]
      refine ⟨1, w.2, hw.2, ?_⟩
      rw [← hy, (cableStrand_two _).2, position, smoothStep_of_ge hs]
      congr 1
      ring
  · rintro ⟨k, t, ht, hy⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · have hrn : (1 : ℝ) / 4 ≤ 1 / 2 + -t / 4 := by linarith [ht.2]
      have hs : Manifold.halfLineCoord q.1 / (1 / 2 + -t / 4) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hs0 : 0 ≤ Manifold.halfLineCoord q.1 / (1 / 2 + -t / 4) :=
        div_nonneg hh0 (by linarith)
      refine ⟨(Manifold.halfLineCoord q.1 / (1 / 2 + -t / 4), -t),
        ⟨⟨hs0, by linarith⟩, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [band, height, position, smoothHump_of_le hs, smoothStep_of_le hs,
        mul_div_cancel₀ _ (by linarith : (1 / 2 + -t / 4 : ℝ) ≠ 0), Manifold.halfLineMk_coord]
      refine congrArg W.outCollar (Prod.ext rfl (Eq.trans ?_ hy))
      rw [(cableStrand_two _).1]
      change γ _ = γ _
      congr 1
      ring
    · obtain ⟨r0, -⟩ := radius_mem ht
      have hs : Manifold.halfLineCoord q.1 / (1 / 2 + t / 4) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hs0 : 0 ≤ Manifold.halfLineCoord q.1 / (1 / 2 + t / 4) :=
        div_nonneg hh0 (by linarith)
      refine ⟨(1 - Manifold.halfLineCoord q.1 / (1 / 2 + t / 4), t),
        ⟨⟨by linarith, by linarith⟩, ht⟩, ?_⟩
      rw [band, height, position, smoothHump_of_ge (by linarith), smoothStep_of_ge (by linarith),
        sub_sub_cancel, mul_div_cancel₀ _ (by linarith : (1 / 2 + t / 4 : ℝ) ≠ 0),
        Manifold.halfLineMk_coord]
      refine congrArg W.outCollar (Prod.ext rfl (Eq.trans ?_ hy))
      rw [(cableStrand_two _).2]
      change γ _ = γ _
      congr 1
      ring

/-- The band is an immersion. -/
theorem mfderivWithin_band_injective (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    {q : ℝ × ℝ} (hq : q ∈ domain) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (band W γ) domain q) := by
  have hu : UniqueDiffWithinAt ℝ domain q :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq
  have hum : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) domain q := hu.uniqueMDiffWithinAt
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞ (fun q => Manifold.halfLineMk (height q)) domain :=
    Manifold.contMDiffOn_iff_halfLineCoord_comp.2 (contDiff_height.contMDiff.contMDiffOn.congr
      fun x hx => Manifold.halfLineCoord_mk_of_nonneg (height_mem hx).1)
  have hp : MapsTo position domain (Icc (-1 : ℝ) 1) := fun x hx => position_mem' hx
  have hpd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) position domain q :=
    ((contDiff_position.contMDiff.contMDiffOn) q hq).mdifferentiableWithinAt (by simp)
  have hγd' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) (position q) :=
    (hγ _ (position_mem' hq)).mdifferentiableWithinAt (by simp)
  have hhd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1)
      (fun q => Manifold.halfLineMk (height q)) domain q :=
    (hh q hq).mdifferentiableWithinAt (by simp)
  have hgp : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (γ ∘ position) domain q :=
    hγd'.comp q hpd hp
  have hc := W.isLocalDiffeomorph_outCollar
    (Manifold.halfLineMk (height q), γ (position q))
  have hcomp := mfderiv_comp_mfderivWithin q (hc.mdifferentiableAt (by simp))
    (hhd.prodMk hgp) hum
  rw [mfderivWithin_prodMk hhd hgp hum] at hcomp
  change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
    (W.outCollar ∘ fun q => (Manifold.halfLineMk (height q), (γ ∘ position) q)) domain q)
  rw [hcomp]
  refine (hc.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 := congrArg Prod.fst hv
  have hv2 := congrArg Prod.snd hv
  change mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) (fun q => Manifold.halfLineMk (height q)) domain q v =
    0 at hv1
  change mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (γ ∘ position) domain q v = 0 at hv2
  apply eq_zero_of_fderiv_eq_zero hq
  · have h1 := mfderiv_comp_mfderivWithin q
      ((Manifold.contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero) hhd hum
    have hEq : EqOn (Manifold.halfLineCoord ∘ fun q => Manifold.halfLineMk (height q)) height
        domain := fun x hx => Manifold.halfLineCoord_mk_of_nonneg (height_mem hx).1
    rw [mfderivWithin_congr hEq (hEq hq), mfderivWithin_eq_fderivWithin,
      fderivWithin_eq_fderiv hu (contDiff_height.differentiable (by simp)).differentiableAt] at h1
    have h2 := DFunLike.congr_fun h1 v
    refine h2.trans ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (congrArg _ hv1).trans (map_zero _)
  · have h1 := mfderivWithin_comp q hγd' hpd hp hum
    rw [h1, ContinuousLinearMap.comp_apply] at hv2
    have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) position domain q =
        fderiv ℝ position q := by
      rw [mfderivWithin_eq_fderivWithin,
        fderivWithin_eq_fderiv hu (contDiff_position.differentiable (by simp)).differentiableAt]
    rw [h2] at hv2
    by_contra hne
    refine hγd _ (position_mem' hq) (ContinuousLinearMap.ext_ring ?_)
    have h3 := congrArg (fun x => (fderiv ℝ position q v)⁻¹ • x) hv2
    simp only [← map_smul, smul_zero] at h3
    exact (congrArg _ (inv_mul_cancel₀ hne).symm).trans h3

/-- The band is smooth. -/
theorem contMDiffOn_band (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (band W γ) domain := by
  refine W.isLocalDiffeomorph_outCollar.contMDiff.comp_contMDiffOn ?_
  exact (Manifold.contMDiffOn_iff_halfLineCoord_comp.2
    (contDiff_height.contMDiff.contMDiffOn.congr
      fun x hx => Manifold.halfLineCoord_mk_of_nonneg (height_mem hx).1)).prodMk
    (hγ.comp contDiff_position.contMDiff.contMDiffOn fun x hx => position_mem' hx)

/-- The band runs from the one strand to the other and respects their directions. -/
theorem isRelLinkParam_band (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (hγi : InjOn γ (Icc (-1) 1)) :
    Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ (ends W γ) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => band W γ := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, fun _ => contMDiffOn_band W γ hγ,
      fun _ q hq => mfderivWithin_band_injective W γ hγ hγd hq, ?_, fun i => i.elim0,
      fun _ q hq => ⟨trivial, ?_⟩, fun _ => ⟨0, 1, fun t _ => band_ends W γ t⟩, ?_⟩
  · intro j j' p hp p' hp' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (W.injective_outCollar h)
    refine ⟨Subsingleton.elim j j', height_position_injective hp hp' ?_
      (hγi (position_mem' hp) (position_mem' hp') h2)⟩
    have h1' := congrArg Manifold.halfLineCoord h1
    simpa [max_eq_left (height_mem hp).1, max_eq_left (height_mem hp').1] using h1'
  · rw [← height_eq_zero_iff hq]
    simp only [Skein.regionBoundary, frontier_univ, univ_inter, empty_union]
    rw [W.boundary_eq]
    constructor
    · rintro (⟨p, -, hp⟩ | ⟨p, hp0, hp⟩)
      · exact absurd (Set.disjoint_left.1 W.disjoint_range ⟨p, hp⟩ ⟨_, rfl⟩) id
      · have h1 := congrArg (fun z => Manifold.halfLineCoord z.1) (W.injective_outCollar hp)
        simp only [Manifold.halfLineCoord_mk, max_eq_left (height_mem hq).1] at h1
        exact h1.symm.trans hp0
    · intro h
      exact Or.inr ⟨(Manifold.halfLineMk (height q), γ (position q)),
        by simp [Manifold.halfLineMk, h], rfl⟩
  · intro k
    refine ⟨0, ?_⟩
    obtain ⟨e0, e1⟩ := band_ends W γ 0
    rw [neg_zero] at e0
    fin_cases k
    · exact Or.inl e0
    · exact Or.inr e1

/-- The arch is what the band sweeps out. -/
theorem arch_eq : arch W γ =
    Skein.bandSet (fun i : Fin 0 => i.elim0) ∪ Skein.arcSet fun _ : Fin 1 => band W γ := by
  ext x
  simp only [Skein.bandSet, Skein.arcSet, mem_union, mem_ofPred_eq, arch, mem_image,
    mem_prod, mem_Icc, Prod.exists, abs_le]
  constructor
  · rintro ⟨s, t, ⟨⟨h1, h2⟩, h3⟩, h⟩
    exact Or.inr ⟨0, s, t, h1, h2, h3, h⟩
  · rintro (⟨i, -⟩ | ⟨-, s, t, h1, h2, h3, h⟩)
    · exact i.elim0
    · exact ⟨s, t, ⟨⟨h1, h2⟩, h3⟩, h⟩

/-- **The arch is a relative framed link** whose framed points are the two strands. -/
theorem isRelLink_arch (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (hγi : InjOn γ (Icc (-1) 1)) :
    Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ (ends W γ) (arch W γ) :=
  ⟨0, 1, _, _, isRelLinkParam_band W γ hγ hγd hγi, arch_eq W γ⟩

end WRT.CollarArch
