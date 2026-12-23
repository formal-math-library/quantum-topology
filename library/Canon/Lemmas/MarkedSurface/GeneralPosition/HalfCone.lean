/-
The cone lemma in the upper half disc, from the cone lemma in the disc.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cone lemma in the half disc

A homeomorphism of the plane which is the identity off the open unit disc and carries the radii
to given points of the upper half circle onto given arcs, and each of the two halves of the real
diameter onto itself, can be corrected so as to fix every point of the closed lower half plane.
The correction is a homeomorphism of the plane which moves every point along its ray from the
origin, by an amount interpolated between the two halves of the real axis.

## Main definitions and results

* `MarkedSurface.HalfCone.radial u`: the self-map of the plane which moves each point `z` along
  its ray from the origin, to the distance given by the interpolation `HalfCone.mix u` of
  `r ↦ u r` and `r ↦ -u (-r)` with the weights `(1 ± re z / ‖z‖) / 2`.
* `MarkedSurface.HalfCone.exists_homeomorph_radial`: for an increasing homeomorphism `u` of the
  line which fixes `0` and the points off `(-1, 1)`, the map `radial u` is a homeomorphism of the
  plane which restricts to `u` on the real axis, preserves the rays from the origin and fixes the
  points off the open unit disc.
* `MarkedSurface.exists_homeomorph_halfCone_of_homeomorph`: the correction of a homeomorphism
  which preserves the two halves of the real diameter.
* `MarkedSurface.exists_homeomorph_halfCone_of_cone`: the cone lemma in the half disc, given the
  cone lemma in the disc for the arcs together with the two halves of the real diameter.
* `MarkedSurface.exists_homeomorph_halfCone`: the cone lemma in the half disc.
-/

open Set Metric

noncomputable section

namespace MarkedSurface

namespace HalfCone

/-! ### Segments from the origin -/

theorem mem_segment_zero {c z : ℂ} :
    z ∈ segment ℝ 0 c ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s • c = z := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs.1, hs.2, by simp⟩
  · rintro ⟨s, hs0, hs1, rfl⟩
    exact ⟨s, ⟨hs0, hs1⟩, by simp⟩

/-- The segment from the origin to another point is an arc. -/
theorem isArc_segment_zero {c : ℂ} (hc : c ≠ 0) : Jordan.IsArc (segment ℝ 0 c) 0 c := by
  refine ⟨fun s => s • c, by fun_prop, fun s _ t _ hst => ?_, ?_, by simp, by simp⟩
  · exact smul_left_injective ℝ hc hst
  · ext z
    rw [mem_segment_zero]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs.1, hs.2, rfl⟩
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨s, ⟨hs0, hs1⟩, rfl⟩

/-- Every point of the plane is a nonnegative multiple of a point of the unit circle. -/
theorem exists_eq_smul (z : ℂ) : ∃ (r : ℝ) (e : ℂ), 0 ≤ r ∧ ‖e‖ = 1 ∧ z = r • e := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, 1, le_rfl, by simp, by simp⟩
  · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    refine ⟨‖z‖, ‖z‖⁻¹ • z, norm_nonneg z, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz']
    · rw [smul_smul, mul_inv_cancel₀ hz', one_smul]

/-! ### The interpolation -/

/-- The interpolation of `r ↦ u r` and `r ↦ -u (-r)` with the weights `(1 + s) / 2` and
`(1 - s) / 2`. -/
def mix (u : ℝ → ℝ) (s r : ℝ) : ℝ :=
  (1 + s) / 2 * u r - (1 - s) / 2 * u (-r)

theorem continuous_mix {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous fun p : ℝ × ℝ => mix u p.1 p.2 := by
  unfold mix
  fun_prop

theorem mix_zero {u : ℝ → ℝ} (h0 : u 0 = 0) (s : ℝ) : mix u s 0 = 0 := by
  simp [mix, h0]

theorem mix_of_one_le {u : ℝ → ℝ} (h1 : ∀ x, 1 ≤ |x| → u x = x) (s : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    mix u s r = r := by
  have h2 : u r = r := h1 r (hr.trans (le_abs_self r))
  have h3 : u (-r) = -r := h1 (-r) (by rw [abs_neg]; exact hr.trans (le_abs_self r))
  rw [mix, h2, h3]
  ring

theorem strictMono_mix {u : ℝ → ℝ} (hu : StrictMono u) {s : ℝ} (hs : |s| ≤ 1) :
    StrictMono (mix u s) := by
  intro r r' hrr'
  have h1 : u r < u r' := hu hrr'
  have h2 : u (-r') < u (-r) := hu (neg_lt_neg hrr')
  have h3 : 0 ≤ (1 + s) / 2 := by linarith [neg_le_of_abs_le hs]
  have h4 : 0 ≤ (1 - s) / 2 := by linarith [le_of_abs_le hs]
  unfold mix
  rcases le_or_gt s 0 with hs0 | hs0
  · have h5 : 0 < (1 - s) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1.le h3, mul_lt_mul_of_pos_left h2 h5]
  · have h5 : 0 < (1 + s) / 2 := by linarith
    nlinarith [mul_lt_mul_of_pos_left h1 h5, mul_le_mul_of_nonneg_left h2.le h4]

theorem mix_pos {u : ℝ → ℝ} (hu : StrictMono u) (h0 : u 0 = 0) {s : ℝ} (hs : |s| ≤ 1) {r : ℝ}
    (hr : 0 < r) : 0 < mix u s r := by
  have := strictMono_mix hu hs hr
  rwa [mix_zero h0] at this

theorem mix_nonneg {u : ℝ → ℝ} (hu : StrictMono u) (h0 : u 0 = 0) {s : ℝ} (hs : |s| ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ mix u s r := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [mix_zero h0]
  · exact (mix_pos hu h0 hs hr).le

/-! ### The radial map -/

/-- The self-map of the plane which moves the point `z` along its ray from the origin to the
distance `mix u (re z / ‖z‖) ‖z‖`. -/
def radial (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  (mix u (z.re / ‖z‖) ‖z‖ / ‖z‖) • z

theorem radial_zero (u : ℝ → ℝ) : radial u 0 = 0 := by
  simp [radial]

/-- The radial map in polar form. -/
theorem radial_smul {u : ℝ → ℝ} (h0 : u 0 = 0) {r : ℝ} (hr : 0 ≤ r) {e : ℂ} (he : ‖e‖ = 1) :
    radial u (r • e) = mix u e.re r • e := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, radial_zero, mix_zero h0, zero_smul]
  · have h1 : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
    have h2 : (r • e).re / r = e.re := by
      rw [Complex.smul_re, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne']
    rw [radial, h1, h2, smul_smul, div_mul_cancel₀ _ hr.ne']

theorem abs_re_le_one {e : ℂ} (he : ‖e‖ = 1) : |e.re| ≤ 1 :=
  he ▸ Complex.abs_re_le_norm e

theorem radial_of_one_le {u : ℝ → ℝ} (h1 : ∀ x, 1 ≤ |x| → u x = x) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    radial u z = z := by
  rw [radial, mix_of_one_le h1 _ hz, div_self (by linarith), one_smul]

theorem radial_ofReal {u : ℝ → ℝ} (h0 : u 0 = 0) (x : ℝ) : radial u (x : ℂ) = (u x : ℂ) := by
  rcases le_total 0 x with hx | hx
  · have h := radial_smul (u := u) h0 hx (e := 1) (by simp)
    have h' : x • (1 : ℂ) = (x : ℂ) := by simp
    rw [h'] at h
    rw [h, mix]
    simp
  · have h := radial_smul (u := u) h0 (neg_nonneg.2 hx) (e := -1) (by simp)
    have h' : (-x) • (-1 : ℂ) = (x : ℂ) := by simp
    rw [h'] at h
    rw [h, mix]
    simp

theorem radial_injective {u : ℝ → ℝ} (hu : StrictMono u) (h0 : u 0 = 0) :
    Function.Injective (radial u) := by
  intro z w hzw
  obtain ⟨r, e, hr, he, rfl⟩ := exists_eq_smul z
  obtain ⟨r', e', hr', he', rfl⟩ := exists_eq_smul w
  rw [radial_smul h0 hr he, radial_smul h0 hr' he'] at hzw
  have hm : mix u e.re r = mix u e'.re r' := by
    have := congrArg norm hzw
    rwa [norm_smul, norm_smul, he, he', mul_one, mul_one,
      Real.norm_of_nonneg (mix_nonneg hu h0 (abs_re_le_one he) hr),
      Real.norm_of_nonneg (mix_nonneg hu h0 (abs_re_le_one he') hr')] at this
  rcases hr.eq_or_lt with rfl | hr0
  · rw [mix_zero h0] at hm
    rcases hr'.eq_or_lt with rfl | hr0'
    · simp
    · exact absurd hm (mix_pos hu h0 (abs_re_le_one he') hr0').ne
  · have hpos : 0 < mix u e.re r := mix_pos hu h0 (abs_re_le_one he) hr0
    have hee : e = e' := by
      rw [← hm] at hzw
      exact smul_right_injective ℂ hpos.ne' hzw
    subst hee
    rw [(strictMono_mix hu (abs_re_le_one he)).injective hm]

theorem radial_surjective {u : ℝ → ℝ} (hu : Continuous u) (h0 : u 0 = 0)
    (h1 : ∀ x, 1 ≤ |x| → u x = x) : Function.Surjective (radial u) := by
  intro w
  obtain ⟨m, e, hm, he, rfl⟩ := exists_eq_smul w
  have hcont : ContinuousOn (mix u e.re) (Icc 0 (max 1 m)) :=
    ((continuous_mix hu).comp (Continuous.prodMk_right e.re)).continuousOn
  have hmem : m ∈ Icc (mix u e.re 0) (mix u e.re (max 1 m)) := by
    rw [mix_zero h0, mix_of_one_le h1 _ (le_max_left 1 m)]
    exact ⟨hm, le_max_right 1 m⟩
  obtain ⟨r, hr, hrm⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left 1 m)) hcont hmem
  exact ⟨r • e, by rw [radial_smul h0 hr.1 he, hrm]⟩

theorem continuous_radial {u : ℝ → ℝ} (hu : Continuous u) (hmono : StrictMono u)
    (h0 : u 0 = 0) : Continuous (radial u) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · -- at the origin the norm of the value is at most `u ‖z‖ - u (-‖z‖)`
    rw [ContinuousAt, radial_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hg : Filter.Tendsto (fun z : ℂ => u ‖z‖ - u (-‖z‖)) (nhds 0) (nhds 0) := by
      have hc : Continuous fun z : ℂ => u ‖z‖ - u (-‖z‖) := by fun_prop
      have := hc.tendsto 0
      simpa [h0] using this
    refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hg
    obtain ⟨r, e, hr, he, rfl⟩ := exists_eq_smul z
    have hn : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
    have hs := abs_re_le_one he
    rw [radial_smul h0 hr he, norm_smul, he, mul_one,
      Real.norm_of_nonneg (mix_nonneg hmono h0 hs hr), hn, mix]
    have h2 : 0 ≤ u r := by
      rw [← h0]
      exact hmono.monotone hr
    have h3 : u (-r) ≤ 0 := by
      rw [← h0]
      exact hmono.monotone (neg_nonpos.2 hr)
    nlinarith [neg_le_of_abs_le hs, le_of_abs_le hs]
  · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hs : ContinuousAt (fun z : ℂ => z.re / ‖z‖) z :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hz'
    have hm : ContinuousAt (fun z : ℂ => mix u (z.re / ‖z‖) ‖z‖) z :=
      ContinuousAt.comp (f := fun z : ℂ => (z.re / ‖z‖, ‖z‖))
        (g := fun p : ℝ × ℝ => mix u p.1 p.2) (continuous_mix hu).continuousAt
        (hs.prodMk continuous_norm.continuousAt)
    exact (hm.div continuous_norm.continuousAt hz').smul continuousAt_id

/-- **The radial homeomorphism.**  For an increasing homeomorphism `u` of the line which fixes
`0` and every point off `(-1, 1)`, the radial map of `u` is a homeomorphism of the plane which
restricts to `u` on the real axis, moves every point along its ray from the origin and fixes
every point off the open unit disc. -/
theorem exists_homeomorph_radial {u : ℝ → ℝ} (hu : Continuous u) (hmono : StrictMono u)
    (h0 : u 0 = 0) (h1 : ∀ x, 1 ≤ |x| → u x = x) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → G z = z) ∧ (∀ x : ℝ, G x = u x) ∧
      ∀ z : ℂ, ∃ c : ℝ, 0 ≤ c ∧ G z = c • z := by
  have hcont := continuous_radial hu hmono h0
  have hproper : IsProperMap (radial u) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
    refine (hK.union (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      (hK.isClosed.preimage hcont) fun z hz => ?_
    rcases le_or_gt 1 ‖z‖ with h | h
    · have hzK : radial u z ∈ K := hz
      rw [radial_of_one_le h1 h] at hzK
      exact Or.inl hzK
    · exact Or.inr (mem_closedBall_zero_iff.2 h.le)
  refine ⟨(Equiv.ofBijective _ ⟨radial_injective hmono h0,
    radial_surjective hu h0 h1⟩).toHomeomorphOfContinuousClosed hcont hproper.isClosedMap,
    fun z hz => radial_of_one_le h1 hz, fun x => radial_ofReal h0 x, fun z => ?_⟩
  obtain ⟨r, e, hr, he, rfl⟩ := exists_eq_smul z
  rcases hr.eq_or_lt with rfl | hr0
  · refine ⟨0, le_rfl, ?_⟩
    show radial u ((0 : ℝ) • e) = _
    rw [zero_smul, radial_zero, zero_smul]
  · refine ⟨mix u e.re r / r, div_nonneg (mix_nonneg hmono h0 (abs_re_le_one he) hr) hr, ?_⟩
    show radial u (r • e) = _
    rw [radial_smul h0 hr he, smul_smul, div_mul_cancel₀ _ hr0.ne']

/-- A homeomorphism of the plane which fixes the points off the open unit disc and moves every
point along its ray from the origin maps every radius of the unit disc onto itself. -/
theorem image_segment_zero {G : ℂ ≃ₜ ℂ} (hG1 : ∀ z : ℂ, 1 ≤ ‖z‖ → G z = z)
    (hray : ∀ z : ℂ, ∃ c : ℝ, 0 ≤ c ∧ G z = c • z) {q : ℂ} (hq : ‖q‖ = 1) :
    G '' segment ℝ 0 q = segment ℝ 0 q := by
  have hle : ∀ z : ℂ, 1 < ‖G z‖ → 1 < ‖z‖ := by
    intro z hz
    have h2 : G (G z) = G z := hG1 _ hz.le
    rwa [G.injective h2] at hz
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_zero.1 hz
    obtain ⟨c, hc, hGz⟩ := hray (s • q)
    have hn : ‖s • q‖ = s := by rw [norm_smul, hq, mul_one, Real.norm_of_nonneg hs0]
    refine mem_segment_zero.2 ⟨c * s, mul_nonneg hc hs0, ?_, by rw [hGz, smul_smul]⟩
    by_contra hcs
    have h3 := hle (s • q) (by
      rw [hGz, smul_smul, norm_smul, hq, mul_one, Real.norm_of_nonneg (mul_nonneg hc hs0)]
      exact not_le.1 hcs)
    rw [hn] at h3
    linarith
  · intro hw
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_zero.1 hw
    obtain ⟨z, hz⟩ : ∃ z, G z = s • q := ⟨G.symm (s • q), G.apply_symm_apply _⟩
    refine ⟨z, ?_, hz⟩
    obtain ⟨c, hc, hGz⟩ := hray z
    rw [hz] at hGz
    rcases hs0.eq_or_lt with rfl | hs0'
    · have hG0 : G 0 = 0 := by
        obtain ⟨c', -, h⟩ := hray 0
        rw [h, smul_zero]
      rw [zero_smul, ← hG0] at hz
      rw [G.injective hz]
      exact left_mem_segment ℝ 0 q
    · have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hq
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hGz
        exact (smul_ne_zero hs0'.ne' hq0) hGz
      have hz' : z = (c⁻¹ * s) • q := by
        rw [← smul_smul, hGz, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hcs : 0 ≤ c⁻¹ * s := mul_nonneg (inv_nonneg.2 hc) hs0
      rw [hz']
      refine mem_segment_zero.2 ⟨c⁻¹ * s, hcs, ?_, rfl⟩
      by_contra h
      have h1 : 1 < ‖z‖ := by
        rw [hz', norm_smul, hq, mul_one, Real.norm_of_nonneg hcs]
        exact not_le.1 h
      have h2 : G z = z := hG1 _ h1.le
      rw [hz] at h2
      rw [← h2, norm_smul, hq, mul_one, Real.norm_of_nonneg hs0] at h1
      linarith

/-! ### The real axis -/

/-- A homeomorphism of the plane which fixes the origin and the points off the open unit disc
and maps each half of the real diameter of the disc onto itself is, on the real axis, the
inverse of an increasing homeomorphism of the line. -/
theorem exists_strictMono_of_image_segment {H : ℂ ≃ₜ ℂ} (hH1 : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z)
    (hH0 : H 0 = 0) (hp : H '' segment ℝ 0 1 = segment ℝ 0 1)
    (hm : H '' segment ℝ 0 (-1) = segment ℝ 0 (-1)) :
    ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧ (∀ x, 1 ≤ |x| → u x = x) ∧
      ∀ x : ℝ, H (u x) = x := by
  have hfix : ∀ x : ℝ, 1 ≤ |x| → H.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hH1 _ (by simpa using hx)]
  have hreal : ∀ x : ℝ, H.symm x = ((H.symm x).re : ℂ) := by
    intro x
    rcases le_or_gt 1 |x| with hx | hx
    · rw [hfix x hx, Complex.ofReal_re]
    · have key : ∀ c : ℂ, c.im = 0 → H '' segment ℝ 0 c = segment ℝ 0 c →
          (x : ℂ) ∈ segment ℝ 0 c → H.symm x = ((H.symm x).re : ℂ) := by
        intro c hc hseg hxs
        rw [← hseg] at hxs
        obtain ⟨w, hw, hwx⟩ := hxs
        obtain ⟨s, -, -, rfl⟩ := mem_segment_zero.1 hw
        rw [← hwx, H.symm_apply_apply]
        exact Complex.ext (by simp) (by simp [hc])
      rcases le_total 0 x with h0 | h0
      · exact key 1 (by simp) hp
          (mem_segment_zero.2 ⟨x, h0, (le_abs_self x).trans hx.le, by simp⟩)
      · exact key (-1) (by simp) hm
          (mem_segment_zero.2 ⟨-x, neg_nonneg.2 h0, (neg_le_abs x).trans hx.le, by simp⟩)
  have hcont : Continuous fun x : ℝ => (H.symm x).re :=
    Complex.continuous_re.comp (H.symm.continuous.comp Complex.continuous_ofReal)
  have hinj : Function.Injective fun x : ℝ => (H.symm x).re := by
    intro x y hxy
    have h : H.symm x = H.symm y := by
      rw [hreal x, hreal y]
      exact congrArg _ hxy
    exact Complex.ofReal_injective (H.symm.injective h)
  have h1 : ∀ x : ℝ, 1 ≤ |x| → (H.symm x).re = x := fun x hx => by
    rw [hfix x hx, Complex.ofReal_re]
  refine ⟨fun x => (H.symm x).re, hcont, ?_, ?_, h1, fun x => ?_⟩
  · rcases hcont.strictMono_of_inj hinj with h | h
    · exact h
    · have h2 := h (show (-1 : ℝ) < 1 by norm_num)
      simp only at h2
      rw [h1 1 (by simp), h1 (-1) (by simp)] at h2
      norm_num at h2
  · show (H.symm ((0 : ℝ) : ℂ)).re = 0
    rw [Complex.ofReal_zero, H.symm_apply_eq.2 hH0.symm, Complex.zero_re]
  · show H (((H.symm x).re : ℝ) : ℂ) = x
    rw [← hreal x, H.apply_symm_apply]

/-! ### The upper half plane -/

/-- A homeomorphism of the plane which fixes the real axis and the points off the open unit
disc maps the closed upper half plane into itself. -/
theorem im_nonneg_of_fixes {K : ℂ ≃ₜ ℂ} (hK1 : ∀ z : ℂ, 1 ≤ ‖z‖ → K z = z)
    (hKR : ∀ x : ℝ, K x = x) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (K z).im := by
  rcases hz.eq_or_lt with h | h
  · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
    rw [hzr, hKR, Complex.ofReal_im]
  have hconn : IsPreconnected (K '' {z : ℂ | 0 < z.im}) :=
    (convex_halfSpace_im_gt 0).isPreconnected.image K K.continuous.continuousOn
  have hsub : K '' {z : ℂ | 0 < z.im} ⊆ {w : ℂ | 0 < w.im} ∪ {w : ℂ | w.im < 0} := by
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy 0 (K w).im with h' | h' | h'
    · exact Or.inl h'
    · exfalso
      have h2 : K w = ((K w).re : ℂ) := Complex.ext (by simp) (by simp [← h'])
      have h3 : K w = K ((K w).re : ℂ) := by
        rw [hKR]
        exact h2
      have h4 : w.im = 0 := by
        rw [K.injective h3, Complex.ofReal_im]
      have hw' : 0 < w.im := hw
      rw [h4] at hw'
      exact lt_irrefl _ hw'
    · exact Or.inr h'
  have hne : (K '' {z : ℂ | 0 < z.im} ∩ {w : ℂ | 0 < w.im}).Nonempty :=
    ⟨2 * Complex.I, ⟨2 * Complex.I, by simp, hK1 _ (by simp)⟩, by simp⟩
  have hdisj : Disjoint {w : ℂ | 0 < w.im} {w : ℂ | w.im < 0} :=
    Set.disjoint_left.2 fun w (h1 : 0 < w.im) (h2 : w.im < 0) => lt_asymm h1 h2
  have hmem := hconn.subset_left_of_subset_union (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const) hdisj hsub hne (mem_image_of_mem K h)
  exact le_of_lt hmem

/-- A homeomorphism of the plane which fixes the real axis and the points off the open unit
disc can be replaced by the identity on the lower half plane. -/
theorem exists_homeomorph_upper {K : ℂ ≃ₜ ℂ} (hK1 : ∀ z : ℂ, 1 ≤ ‖z‖ → K z = z)
    (hKR : ∀ x : ℝ, K x = x) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 0 ≤ z.im → H z = K z) ∧ ∀ z : ℂ, z.im ≤ 0 → H z = z := by
  have hK1' : ∀ z : ℂ, 1 ≤ ‖z‖ → K.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hK1 z hz]
  have hKR' : ∀ x : ℝ, K.symm x = x := fun x => by
    rw [Homeomorph.symm_apply_eq, hKR]
  have hreal : ∀ z : ℂ, 0 = z.im → K z = z := by
    intro z hz
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
    rw [hzr, hKR]
  have hreal' : ∀ z : ℂ, 0 = z.im → K.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hreal z hz]
  refine ⟨{ toFun := fun z => if 0 ≤ z.im then K z else z
            invFun := fun z => if 0 ≤ z.im then K.symm z else z
            left_inv := fun z => ?_
            right_inv := fun z => ?_
            continuous_toFun := K.continuous.if_le continuous_id continuous_const
              Complex.continuous_im hreal
            continuous_invFun := K.symm.continuous.if_le continuous_id continuous_const
              Complex.continuous_im hreal' }, fun z hz => if_pos hz, fun z hz => ?_⟩
  · by_cases hz : 0 ≤ z.im
    · simp only [if_pos hz, if_pos (im_nonneg_of_fixes hK1 hKR hz), K.symm_apply_apply]
    · simp only [if_neg hz]
  · by_cases hz : 0 ≤ z.im
    · simp only [if_pos hz, if_pos (im_nonneg_of_fixes hK1' hKR' hz), K.apply_symm_apply]
    · simp only [if_neg hz]
  · show (if 0 ≤ z.im then K z else z) = z
    split_ifs with h
    · exact hreal z (le_antisymm h hz)
    · rfl

end HalfCone

open HalfCone

/-- **Correction of a cone homeomorphism on the half disc.**  Let a homeomorphism of the plane
fix the origin and the points off the open unit disc, carry the radii to given points of the
closed upper half circle onto given sets, and map each half of the real diameter of the disc
onto itself.  Then a homeomorphism of the plane which fixes in addition every point of the
closed lower half plane carries the same radii onto the same sets. -/
theorem exists_homeomorph_halfCone_of_homeomorph {ι : Type*} (q : ι → ℂ) (hq : ∀ j, ‖q j‖ = 1)
    (hq' : ∀ j, 0 ≤ (q j).im) (a : ι → Set ℂ) {H : ℂ ≃ₜ ℂ} (hH1 : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z)
    (hH0 : H 0 = 0) (hHa : ∀ j, H '' segment ℝ 0 (q j) = a j)
    (hp : H '' segment ℝ 0 1 = segment ℝ 0 1) (hm : H '' segment ℝ 0 (-1) = segment ℝ 0 (-1)) :
    ∃ H' : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H' z = z) ∧
      ∀ j, H' '' segment ℝ 0 (q j) = a j := by
  obtain ⟨u, huc, hum, hu0, hu1, huH⟩ := exists_strictMono_of_image_segment hH1 hH0 hp hm
  obtain ⟨G, hG1, hGR, hGray⟩ := exists_homeomorph_radial huc hum hu0 hu1
  obtain ⟨H', hup, hlow⟩ := exists_homeomorph_upper (K := G.trans H)
    (fun z hz => by rw [Homeomorph.trans_apply, hG1 z hz, hH1 z hz])
    (fun x => by rw [Homeomorph.trans_apply, hGR, huH])
  refine ⟨H', ?_, fun j => ?_⟩
  · rintro z (hz | hz)
    · rcases le_total 0 z.im with h | h
      · rw [hup z h, Homeomorph.trans_apply, hG1 z hz, hH1 z hz]
      · exact hlow z h
    · exact hlow z hz
  · have hsub : ∀ z ∈ segment ℝ 0 (q j), 0 ≤ z.im := by
      intro z hz
      obtain ⟨s, hs0, -, rfl⟩ := mem_segment_zero.1 hz
      rw [Complex.smul_im]
      exact mul_nonneg hs0 (hq' j)
    have h1 : H' '' segment ℝ 0 (q j) = (G.trans H) '' segment ℝ 0 (q j) :=
      image_congr fun z hz => hup z (hsub z hz)
    have h2 : (G.trans H : ℂ → ℂ) = H ∘ G := rfl
    rw [h1, h2, image_comp, image_segment_zero hG1 hGray (hq j), hHa]

namespace HalfCone

theorem im_eq_zero_of_mem_segment {c z : ℂ} (hc : c.im = 0) (hz : z ∈ segment ℝ 0 c) :
    z.im = 0 := by
  obtain ⟨s, -, -, rfl⟩ := mem_segment_zero.1 hz
  rw [Complex.smul_im, hc, smul_zero]

theorem segment_subset_ball_union {c : ℂ} (hc : ‖c‖ = 1) : segment ℝ 0 c ⊆ ball 0 1 ∪ {c} := by
  intro z hz
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_zero.1 hz
  rcases hs1.eq_or_lt with rfl | hs
  · exact Or.inr (one_smul ℝ c)
  · refine Or.inl (mem_ball_zero_iff.2 ?_)
    rwa [norm_smul, hc, mul_one, Real.norm_of_nonneg hs0]

/-- An arc from the origin which otherwise lies in the open upper half plane meets a segment of
the real axis from the origin in the origin only. -/
theorem inter_segment_eq {A : Set ℂ} {p c : ℂ} (hA : Jordan.IsArc A 0 p) (hp : 0 < p.im)
    (hsub : A ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, p}) (hc : c.im = 0) :
    A ∩ segment ℝ 0 c = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA.left_mem, left_mem_segment ℝ 0 c⟩)
  rintro z ⟨hzA, hzc⟩
  have hz0 := im_eq_zero_of_mem_segment hc hzc
  rcases hsub hzA with ⟨-, h⟩ | rfl | rfl
  · exact absurd hz0 h.ne'
  · rfl
  · exact absurd hz0 hp.ne'

theorem segment_one_inter_segment_neg_one :
    segment ℝ (0 : ℂ) 1 ∩ segment ℝ 0 (-1) = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨left_mem_segment ℝ 0 1, left_mem_segment ℝ 0 (-1)⟩)
  rintro z ⟨hz1, hz2⟩
  obtain ⟨s, hs0, -, rfl⟩ := mem_segment_zero.1 hz1
  obtain ⟨t, ht0, -, hst⟩ := mem_segment_zero.1 hz2
  have h := congrArg Complex.re hst
  simp only [Complex.smul_re, Complex.neg_re, Complex.one_re, smul_eq_mul, mul_neg, mul_one]
    at h
  have hs : s = 0 := by linarith
  rw [hs, zero_smul]
  rfl

end HalfCone

/-- **The cone lemma in the half disc, from the cone lemma in the disc.**  Finitely many arcs of
the closed upper half disc from the centre to different points of the open upper half circle,
which meet one another in the centre only and the boundary of the half disc in their end points
only, are the images of the radii to these points under one homeomorphism of the plane which
fixes every point off the open disc and every point of the closed lower half plane.  The cone
lemma in the disc is taken as a hypothesis, for the family of the given arcs and the two halves
of the real diameter. -/
theorem exists_homeomorph_halfCone_of_cone {ι : Type*} (q : ι → ℂ) (hq : ∀ j, ‖q j‖ = 1)
    (hq' : ∀ j, 0 < (q j).im) (hinj : Function.Injective q) (a : ι → Set ℂ)
    (ha : ∀ j, Jordan.IsArc (a j) 0 (q j))
    (hball : ∀ j, a j ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, q j})
    (hd : ∀ i j, i ≠ j → a i ∩ a j = {0})
    (hcone : ∀ (q' : ι ⊕ Bool → ℂ), (∀ j, ‖q' j‖ = 1) → Function.Injective q' →
      ∀ a' : ι ⊕ Bool → Set ℂ, (∀ j, Jordan.IsArc (a' j) 0 (q' j)) →
        (∀ j, a' j ⊆ ball 0 1 ∪ {q' j}) → (∀ i j, i ≠ j → a' i ∩ a' j = {0}) →
        ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧ H 0 = 0 ∧
          ∀ j, H '' segment ℝ 0 (q' j) = a' j) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) ∧
      ∀ j, H '' segment ℝ 0 (q j) = a j := by
  -- the two ends of the real diameter
  obtain ⟨c, hc⟩ : ∃ c : Bool → ℂ, c = fun b => if b then 1 else -1 := ⟨_, rfl⟩
  have hcn : ∀ b, ‖c b‖ = 1 := fun b => by cases b <;> simp [hc]
  have hci : ∀ b, (c b).im = 0 := fun b => by cases b <;> simp [hc]
  have hc0 : ∀ b, c b ≠ 0 := fun b h => by simpa [h] using hcn b
  have hsub : ∀ j, a j ⊆ ball 0 1 ∪ {q j} := by
    intro j z hz
    rcases hball j hz with ⟨h, -⟩ | rfl | rfl
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inl (mem_ball_self one_pos)
    · exact Or.inr rfl
  obtain ⟨H, hH1, hH0, hHa⟩ := hcone (Sum.elim q c)
    (by
      rintro (j | b)
      · exact hq j
      · exact hcn b)
    (by
      rintro (i | b) (j | b') h
      · exact congrArg Sum.inl (hinj h)
      · have h1 := hq' i
        rw [show q i = c b' from h, hci] at h1
        exact absurd h1 (lt_irrefl 0)
      · have h1 := hq' j
        rw [show q j = c b from h.symm, hci] at h1
        exact absurd h1 (lt_irrefl 0)
      · have h' : c b = c b' := h
        cases b <;> cases b' <;> simp [hc] at h' ⊢ <;>
          norm_num [Complex.ext_iff] at h')
    (Sum.elim a fun b => segment ℝ 0 (c b))
    (by
      rintro (j | b)
      · exact ha j
      · exact isArc_segment_zero (hc0 b))
    (by
      rintro (j | b)
      · exact hsub j
      · exact segment_subset_ball_union (hcn b))
    (by
      rintro (i | b) (j | b') hne
      · exact hd i j fun h => hne (congrArg Sum.inl h)
      · exact inter_segment_eq (ha i) (hq' i) (hball i) (hci b')
      · rw [inter_comm]
        exact inter_segment_eq (ha j) (hq' j) (hball j) (hci b)
      · cases b <;> cases b'
        · exact absurd rfl hne
        · simp only [Sum.elim_inr, hc]
          rw [inter_comm]
          simpa using segment_one_inter_segment_neg_one
        · simp only [Sum.elim_inr, hc]
          simpa using segment_one_inter_segment_neg_one
        · exact absurd rfl hne)
  refine exists_homeomorph_halfCone_of_homeomorph q hq (fun j => (hq' j).le) a hH1 hH0
    (fun j => hHa (Sum.inl j)) ?_ ?_
  · simpa [hc] using hHa (Sum.inr true)
  · simpa [hc] using hHa (Sum.inr false)

/-- **The cone lemma in the half disc.**  Finitely many arcs of the closed upper half disc from
the centre to different points of the open upper half circle, which meet one another in the
centre only and the boundary of the half disc in their end points only, are the images of the
radii to these points under one homeomorphism of the plane which fixes every point off the open
disc and every point of the closed lower half plane. -/
theorem exists_homeomorph_halfCone {ι : Type*} [Finite ι] (q : ι → ℂ) (hq : ∀ j, ‖q j‖ = 1)
    (hq' : ∀ j, 0 < (q j).im) (hinj : Function.Injective q) (a : ι → Set ℂ)
    (ha : ∀ j, Jordan.IsArc (a j) 0 (q j))
    (hball : ∀ j, a j ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, q j})
    (hd : ∀ i j, i ≠ j → a i ∩ a j = {0}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) ∧
      ∀ j, H '' segment ℝ 0 (q j) = a j :=
  exists_homeomorph_halfCone_of_cone q hq hq' hinj a ha hball hd fun q' h1 h2 a' h3 h4 h5 =>
    exists_homeomorph_cone q' h1 h2 a' h3 h4 h5

end MarkedSurface
