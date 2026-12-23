/-
The track of the curve which follows two curves crossing once, one after the other.
-/
import Canon.Lemmas.Skein.Punctured.Push.Basic
import Canon.Lemmas.Skein.Punctured.Push.Profile

/-!
# The track of the sum

For a window function `f`, negative before the crossing and positive after it, this file
writes down the coordinates of a curve which passes below the crossing point from the second
curve to the first, runs along the first curve, crosses it, passes above the crossing point,
crosses the second curve and runs along it.

The first coordinate of the track is the parameter itself.  Its height is the sum of two
pieces.  Near the parameter `0` it is `Skein.Punctured.sumLeave`: the curve leaves the second
curve, which it follows at the distance `η` below, and joins the first curve at the distance `η`
below.  Near the parameter `1` it is `Skein.Punctured.sumEnter`: the curve rises across the
first curve at the parameter `1 - δ / 2`, stays at the height `η` above it while the second curve
comes up through the first, joins the second curve at the distance `η` above it, and comes down
across it at the parameter `1 + δ / 2`; the rise and the descent are those of the bump
`Skein.Punctured.sumBump`.

## Main definitions

* `Skein.Punctured.sumBump`: a bump of height `η` over `[-3 δ / 8, 3 δ / 8]`, equal to `-η`
  outside `(-5 δ / 8, 5 δ / 8)`, which vanishes at `-δ / 2` and `δ / 2` only.
* `Skein.Punctured.sumHeight`: the height of the track.

## Main results

* `Skein.Punctured.isTrack_sumHeight`: the parameter and `sumHeight` are a track of direction
  `1`.
* `Skein.Punctured.exists_isTrack_one`: a track of direction `1`.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- A multiple of a real number by a factor of `[0, 1]` is at most its absolute value. -/
theorem mul_le_abs_of_le_one {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (x : ℝ) : c * x ≤ |x| :=
  (mul_le_mul_of_nonneg_left (le_abs_self x) h0).trans (mul_le_of_le_one_left (abs_nonneg x) h1)

/-! ### The bump -/

/-- The bump of the track of the sum: it is `-η` up to `-5 δ / 8`, rises through `0` at
`-δ / 2` to `η` at `-3 δ / 8`, comes down through `0` at `δ / 2` and is `-η` from `5 δ / 8`
on. -/
def sumBump (δ η s : ℝ) : ℝ :=
  η * (signStep ((s + δ / 2) / (δ / 8)) + signStep ((δ / 2 - s) / (δ / 8)) - 1)

/-- The bump is smooth. -/
theorem contDiff_sumBump (δ η : ℝ) : ContDiff ℝ ∞ (sumBump δ η) :=
  contDiff_const.mul (((contDiff_signStep.comp ((contDiff_id.add contDiff_const).div_const _)).add
    (contDiff_signStep.comp ((contDiff_const.sub contDiff_id).div_const _))).sub contDiff_const)

/-- Up to `3 δ / 8` the bump is its rising step. -/
theorem sumBump_of_le {δ η s : ℝ} (hδ : 0 < δ) (hs : s ≤ 3 * δ / 8) :
    sumBump δ η s = η * signStep ((s + δ / 2) / (δ / 8)) := by
  have h : 1 ≤ (δ / 2 - s) / (δ / 8) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [sumBump, signStep_of_one_le h]
  ring

/-- From `-3 δ / 8` on the bump is its falling step. -/
theorem sumBump_of_ge {δ η s : ℝ} (hδ : 0 < δ) (hs : -(3 * δ / 8) ≤ s) :
    sumBump δ η s = η * signStep ((δ / 2 - s) / (δ / 8)) := by
  have h : 1 ≤ (s + δ / 2) / (δ / 8) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [sumBump, signStep_of_one_le h]
  ring

/-- The bump is `-η` up to `-5 δ / 8`. -/
theorem sumBump_of_le_neg {δ η s : ℝ} (hδ : 0 < δ) (hs : s ≤ -(5 * δ / 8)) :
    sumBump δ η s = -η := by
  have h : (s + δ / 2) / (δ / 8) ≤ -1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [sumBump_of_le hδ (by linarith), signStep_of_le_neg_one h]
  ring

/-- The bump is `-η` from `5 δ / 8` on. -/
theorem sumBump_of_ge_pos {δ η s : ℝ} (hδ : 0 < δ) (hs : 5 * δ / 8 ≤ s) :
    sumBump δ η s = -η := by
  have h : (δ / 2 - s) / (δ / 8) ≤ -1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [sumBump_of_ge hδ (by linarith), signStep_of_le_neg_one h]
  ring

/-- The bump is `η` on `[-3 δ / 8, 3 δ / 8]`. -/
theorem sumBump_of_abs_le {δ η s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ 3 * δ / 8) :
    sumBump δ η s = η := by
  have h : 1 ≤ (s + δ / 2) / (δ / 8) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [neg_abs_le s]
  rw [sumBump_of_le hδ (le_trans (le_abs_self s) hs), signStep_of_one_le h, mul_one]

/-- The bump takes its values in `[-η, η]`. -/
theorem abs_sumBump_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (s : ℝ) : |sumBump δ η s| ≤ η := by
  rcases le_total s 0 with h | h
  · rw [sumBump_of_le hδ (by linarith), abs_mul, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη (abs_signStep_le_one _)
  · rw [sumBump_of_ge hδ (by linarith), abs_mul, abs_of_nonneg hη]
    exact mul_le_of_le_one_right hη (abs_signStep_le_one _)

/-- Before `0` the bump vanishes at `-δ / 2` only. -/
theorem sumBump_eq_zero_of_nonpos {δ η s : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hs : s ≤ 0) :
    sumBump δ η s = 0 ↔ s = -(δ / 2) := by
  rw [sumBump_of_le hδ (by linarith), mul_eq_zero, signStep_eq_zero_iff, div_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd h hη.ne'
    · linarith
    · linarith
  · intro h
    exact Or.inr (Or.inl (by linarith))

/-- After `0` the bump vanishes at `δ / 2` only. -/
theorem sumBump_eq_zero_of_nonneg {δ η s : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hs : 0 ≤ s) :
    sumBump δ η s = 0 ↔ s = δ / 2 := by
  rw [sumBump_of_ge hδ (by linarith), mul_eq_zero, signStep_eq_zero_iff, div_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd h hη.ne'
    · linarith
    · linarith
  · intro h
    exact Or.inr (Or.inl (by linarith))

/-- The bump rises through `0` at `-δ / 2` with the slope `8 η / δ`. -/
theorem hasDerivAt_sumBump_left {δ : ℝ} (η : ℝ) (hδ : 0 < δ) :
    HasDerivAt (sumBump δ η) (η * (8 / δ)) (-(δ / 2)) := by
  have h1 : sumBump δ η =ᶠ[𝓝 (-(δ / 2))] fun s => η * ((s + δ / 2) / (δ / 8)) := by
    have hopen : Ioo (-(9 * δ / 16)) (-(7 * δ / 16)) ∈ 𝓝 (-(δ / 2)) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hopen] with s hs
    rw [sumBump_of_le hδ (by linarith [hs.2]), signStep_of_abs_le]
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [hs.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hs.2]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h2 : HasDerivAt (fun s : ℝ => (s + δ / 2) / (δ / 8)) (1 / (δ / 8)) (-(δ / 2)) :=
    ((hasDerivAt_id _).add_const _).div_const _
  have h3 : HasDerivAt (fun s : ℝ => η * ((s + δ / 2) / (δ / 8))) (η * (1 / (δ / 8)))
      (-(δ / 2)) := h2.const_mul η
  rwa [one_div_div] at h3

/-- The bump comes down through `0` at `δ / 2` with the slope `-8 η / δ`. -/
theorem hasDerivAt_sumBump_right {δ : ℝ} (η : ℝ) (hδ : 0 < δ) :
    HasDerivAt (sumBump δ η) (-(η * (8 / δ))) (δ / 2) := by
  have h1 : sumBump δ η =ᶠ[𝓝 (δ / 2)] fun s => η * ((δ / 2 - s) / (δ / 8)) := by
    have hopen : Ioo (7 * δ / 16) (9 * δ / 16) ∈ 𝓝 (δ / 2) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hopen] with s hs
    rw [sumBump_of_ge hδ (by linarith [hs.1]), signStep_of_abs_le]
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [hs.2]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hs.1]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h2 : HasDerivAt (fun s : ℝ => (δ / 2 - s) / (δ / 8)) (-1 / (δ / 8)) (δ / 2) :=
    ((hasDerivAt_id _).const_sub _).div_const _
  have h3 : HasDerivAt (fun s : ℝ => η * ((δ / 2 - s) / (δ / 8))) (η * (-1 / (δ / 8)))
      (δ / 2) := h2.const_mul η
  rwa [neg_div, one_div_div, mul_neg] at h3

/-! ### The two pieces of the height -/

/-- The height of the track of the sum near the parameter `0`: the height `f u - η` of the curve
at the distance `η` below the second curve up to `-θ`, the height `-η` from `θ` on, and a blend
of the two in between. -/
def sumLeave (f : ℝ → ℝ) (θ η u : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((u + θ) / (2 * θ))) * f u - η

/-- The height of the track of the sum near the parameter `1`, as a function of `s = u - 1`: the
bump up to `0`, the bump above the second curve from `θ` on, and a blend of the two in
between. -/
def sumEnter (f : ℝ → ℝ) (δ θ η s : ℝ) : ℝ :=
  Real.smoothTransition (s / θ) * f s + sumBump δ η s

/-- The height of the track of the sum. -/
def sumHeight (f : ℝ → ℝ) (δ θ η u : ℝ) : ℝ :=
  sumLeave f θ η u + sumEnter f δ θ η (u - 1) + η

/-- The height of the track is smooth. -/
theorem contDiff_sumHeight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (δ θ η : ℝ) :
    ContDiff ℝ ∞ (sumHeight f δ θ η) := by
  have h1 : ContDiff ℝ ∞ (sumLeave f θ η) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const _))).mul hf).sub contDiff_const
  have h2 : ContDiff ℝ ∞ (sumEnter f δ θ η) :=
    ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul hf).add
      (contDiff_sumBump δ η)
  exact (h1.add (h2.comp (contDiff_id.sub contDiff_const))).add contDiff_const

/-- Up to `-θ` the first piece is the height of the curve below the second curve. -/
theorem sumLeave_of_le {f : ℝ → ℝ} {θ η u : ℝ} (hθ : 0 < θ) (hu : u ≤ -θ) :
    sumLeave f θ η u = f u - η := by
  have h : (u + θ) / (2 * θ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [sumLeave, Real.smoothTransition.zero_of_nonpos h, sub_zero, one_mul]

/-- From `θ` on the first piece is `-η`. -/
theorem sumLeave_of_ge {f : ℝ → ℝ} {θ η u : ℝ} (hθ : 0 < θ) (hu : θ ≤ u) :
    sumLeave f θ η u = -η := by
  have h : 1 ≤ (u + θ) / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [sumLeave, Real.smoothTransition.one_of_one_le h, sub_self, zero_mul, zero_sub]

/-- Where the window function is smaller than `η`, the first piece lies in `(-2 η, 0)` and
below the window function. -/
theorem sumLeave_mem_of_abs_lt {f : ℝ → ℝ} {θ η u : ℝ} (hf : |f u| < η) :
    -(2 * η) < sumLeave f θ η u ∧ sumLeave f θ η u < 0 ∧ sumLeave f θ η u < f u := by
  have hl0 := Real.smoothTransition.nonneg ((u + θ) / (2 * θ))
  have hl1 := Real.smoothTransition.le_one ((u + θ) / (2 * θ))
  have h1 := mul_le_abs_of_le_one (sub_nonneg.2 hl1) (by linarith) (f u)
  have h2 := mul_le_abs_of_le_one (sub_nonneg.2 hl1) (by linarith) (-f u)
  have h3 := mul_le_abs_of_le_one hl0 hl1 (-f u)
  rw [abs_neg] at h2 h3
  rw [sumLeave]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Before `0` the second piece is the bump. -/
theorem sumEnter_of_nonpos {f : ℝ → ℝ} {δ θ η s : ℝ} (hθ : 0 < θ) (hs : s ≤ 0) :
    sumEnter f δ θ η s = sumBump δ η s := by
  rw [sumEnter, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hθ.le),
    zero_mul, zero_add]

/-- From `θ` on the second piece is the bump above the second curve. -/
theorem sumEnter_of_ge {f : ℝ → ℝ} {δ θ η s : ℝ} (hθ : 0 < θ) (hs : θ ≤ s) :
    sumEnter f δ θ η s = f s + sumBump δ η s := by
  have h : 1 ≤ s / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  rw [sumEnter, Real.smoothTransition.one_of_one_le h, one_mul]

/-- Up to `1 - 5 δ / 8` the height is its first piece. -/
theorem sumHeight_of_le {f : ℝ → ℝ} {δ θ η u : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hu : u ≤ 1 - 5 * δ / 8) : sumHeight f δ θ η u = sumLeave f θ η u := by
  rw [sumHeight, sumEnter_of_nonpos hθ (by linarith), sumBump_of_le_neg hδ (by linarith)]
  ring

/-- From `θ` on the height is its second piece. -/
theorem sumHeight_of_ge {f : ℝ → ℝ} {δ θ η u : ℝ} (hθ : 0 < θ) (hu : θ ≤ u) :
    sumHeight f δ θ η u = sumEnter f δ θ η (u - 1) := by
  rw [sumHeight, sumLeave_of_ge hθ hu]
  ring

/-! ### Signs -/

/-- The first piece is negative: the curve stays below the first curve. -/
theorem sumLeave_neg {f : ℝ → ℝ} {δ θ η u : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (hfθ : ∀ x, |x| ≤ θ → |f x| < η) (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0)
    (hu : -(2 * δ) < u) : sumLeave f θ η u < 0 := by
  rcases le_or_gt u (-θ) with h | h
  · rw [sumLeave_of_le hθ h]
    linarith [hneg u hu (by linarith)]
  rcases le_or_gt θ u with h' | h'
  · rw [sumLeave_of_ge hθ h']
    linarith
  · exact (sumLeave_mem_of_abs_lt (hfθ u (abs_le.2 ⟨h.le, h'.le⟩))).2.1

/-- The first piece is below the window function: the curve stays below the second curve. -/
theorem sumLeave_lt {f : ℝ → ℝ} {δ θ η u : ℝ} (hθ : 0 < θ) (hη : 0 < η)
    (hfθ : ∀ x, |x| ≤ θ → |f x| < η) (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s)
    (hu : u < 2 * δ) : sumLeave f θ η u < f u := by
  rcases le_or_gt u (-θ) with h | h
  · rw [sumLeave_of_le hθ h]
    linarith
  rcases le_or_gt θ u with h' | h'
  · rw [sumLeave_of_ge hθ h']
    linarith [hpos u (by linarith) hu]
  · exact (sumLeave_mem_of_abs_lt (hfθ u (abs_le.2 ⟨h.le, h'.le⟩))).2.2

/-- The first piece is below the second piece: the two passages of the curve through the
window do not meet. -/
theorem sumLeave_lt_sumEnter {f : ℝ → ℝ} {δ θ η s : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hθδ : θ ≤ δ / 8) (hη : 0 < η) (h0 : f 0 = 0) (hfθ : ∀ x, |x| ≤ θ → |f x| < η)
    (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0) (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s)
    (hs : -(2 * δ) < s) (hs' : s < 2 * δ) : sumLeave f θ η s < sumEnter f δ θ η s := by
  have hE := abs_le.1 (abs_sumBump_le hδ hη.le s)
  rcases le_or_gt s (-θ) with h | h
  · rw [sumLeave_of_le hθ h, sumEnter_of_nonpos hθ (by linarith)]
    linarith [hneg s hs (by linarith), hE.1]
  rcases le_or_gt s 0 with h1 | h1
  · rw [sumEnter_of_nonpos hθ h1, sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
    have hfs : f s ≤ 0 := by
      rcases eq_or_lt_of_le h1 with h2 | h2
      · rw [h2, h0]
      · exact (hneg s hs h2).le
    have h3 := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (Real.smoothTransition.le_one ((s + θ) / (2 * θ)))) hfs
    rw [sumLeave]
    linarith
  rcases le_or_gt θ s with h2 | h2
  · rw [sumLeave_of_ge hθ h2, sumEnter_of_ge hθ h2]
    linarith [hpos s h1 hs', hE.1]
  · have hk := (sumLeave_mem_of_abs_lt (θ := θ) (hfθ s (abs_le.2 ⟨by linarith, h2.le⟩))).2.1
    have h3 := mul_nonneg (Real.smoothTransition.nonneg (s / θ)) (hpos s h1 hs').le
    rw [sumEnter, sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith

/-- Up to `δ` the second piece vanishes at `-δ / 2` only: the curve meets the first curve
once. -/
theorem sumEnter_eq_zero_iff {f : ℝ → ℝ} {δ θ η m s : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hθδ : θ ≤ δ / 8) (hη : 0 < η) (hηm : 2 * η ≤ m)
    (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s) (hmpos : ∀ x ∈ Icc (3 * δ / 8) δ, m ≤ f x)
    (hs : s ≤ δ) : sumEnter f δ θ η s = 0 ↔ s = -(δ / 2) := by
  rcases le_or_gt s 0 with h | h
  · rw [sumEnter_of_nonpos hθ h, sumBump_eq_zero_of_nonpos hδ hη h]
  · have hgt : 0 < sumEnter f δ θ η s := by
      rcases le_or_gt s θ with h1 | h1
      · have h3 := mul_nonneg (Real.smoothTransition.nonneg (s / θ)) (hpos s h (by linarith)).le
        rw [sumEnter, sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
        linarith
      rw [sumEnter_of_ge hθ h1.le]
      rcases le_or_gt s (3 * δ / 8) with h2 | h2
      · rw [sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, h2⟩)]
        linarith [hpos s h (by linarith)]
      · have hE := abs_le.1 (abs_sumBump_le hδ hη.le s)
        linarith [hmpos s ⟨h2.le, hs⟩, hE.1]
    constructor
    · intro h'
      linarith
    · intro h'
      linarith

/-- From `-δ` on the second piece meets the window function at `δ / 2` only: the curve meets
the second curve once. -/
theorem sumEnter_eq_iff {f : ℝ → ℝ} {δ θ η m s : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (hθδ : θ ≤ δ / 8) (hη : 0 < η) (hηm : 2 * η ≤ m) (h0 : f 0 = 0)
    (hfθ : ∀ x, |x| ≤ θ → |f x| < η) (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0)
    (hmneg : ∀ x ∈ Icc (-δ) (-(3 * δ / 8)), f x ≤ -m) (hs : -δ ≤ s) :
    sumEnter f δ θ η s = f s ↔ s = δ / 2 := by
  rcases le_or_gt θ s with h | h
  · rw [sumEnter_of_ge hθ h, add_eq_left, sumBump_eq_zero_of_nonneg hδ hη (by linarith)]
  · have hlt : f s < sumEnter f δ θ η s := by
      rcases le_or_gt s (-(3 * δ / 8)) with h1 | h1
      · have hE := abs_le.1 (abs_sumBump_le hδ hη.le s)
        rw [sumEnter_of_nonpos hθ (by linarith)]
        linarith [hmneg s ⟨hs, h1⟩, hE.1]
      rcases le_or_gt s 0 with h2 | h2
      · have hfs : f s ≤ 0 := by
          rcases eq_or_lt_of_le h2 with h3 | h3
          · rw [h3, h0]
          · exact (hneg s (by linarith) h3).le
        rw [sumEnter_of_nonpos hθ h2,
          sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
        linarith
      · have h3 := hfθ s (abs_le.2 ⟨by linarith, h.le⟩)
        have h4 := mul_le_abs_of_le_one
          (sub_nonneg.2 (Real.smoothTransition.le_one (s / θ)))
          (by linarith [Real.smoothTransition.nonneg (s / θ)]) (f s)
        rw [sumEnter, sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
        linarith
    constructor
    · intro h'
      linarith
    · intro h'
      linarith

/-! ### The track -/

/-- **The track of the sum, with its constants.**  Let `f` be a window function, `m` a lower
bound of `|f|` on `3 δ / 8 ≤ |s| ≤ δ`, `η` a distance with `4 η ≤ ρ` and `2 η ≤ m`, and `θ` a
radius, at most `δ / 8`, on which `|f| < η`.  Then the parameter and `sumHeight f δ θ η` are the
coordinates of a track of direction `1`, between the parameters `-3 δ / 4` and
`1 + 3 δ / 4`. -/
theorem isTrack_sumHeight {f : ℝ → ℝ} {δ ρ θ η m : ℝ} (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ)
    (hδ' : 2 * δ < 1 / 2) (h0 : f 0 = 0) (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0)
    (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hη : 0 < η)
    (hηρ : 4 * η ≤ ρ) (hηm : 2 * η ≤ m) (hfθ : ∀ x, |x| ≤ θ → |f x| < η)
    (hmpos : ∀ x ∈ Icc (3 * δ / 8) δ, m ≤ f x) (hmneg : ∀ x ∈ Icc (-δ) (-(3 * δ / 8)), f x ≤ -m) :
    IsTrack f δ ρ η 1 (fun u => u) (sumHeight f δ θ η) (-(3 * δ / 4)) (1 + 3 * δ / 4)
      (3 * δ / 4) where
  contDiff_S := contDiff_id
  contDiff_Y := contDiff_sumHeight hf δ θ η
  η_pos := hη
  η_lt := by linarith
  d_pos := by linarith
  d_lt := by linarith
  a_lt := by linarith
  lt_b := by linarith
  along u hu := by
    refine ⟨rfl, ?_⟩
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith [hu.2]),
      sumLeave_of_ge hθ (by linarith [hu.1])]
  near₀ u hu := by
    exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  near₁ u hu := by
    exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  thin₀ u hu := by
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith [hu.2])]
    rcases le_or_gt u (-θ) with h | h
    · right
      rw [sumLeave_of_le hθ h, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
      linarith
    rcases le_or_gt θ u with h' | h'
    · left
      rw [sumLeave_of_ge hθ h', abs_neg, abs_of_pos hη]
      linarith
    · left
      have h3 := sumLeave_mem_of_abs_lt (θ := θ) (hfθ u (abs_le.2 ⟨h.le, h'.le⟩))
      exact abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2.1]⟩
  thin₁ u hu := by
    rw [sumHeight_of_ge (u := u) hθ (by linarith [hu.1])]
    rcases le_or_gt (u - 1) 0 with h | h
    · left
      rw [sumEnter_of_nonpos hθ h]
      exact lt_of_le_of_lt (abs_sumBump_le hδ hη.le _) (by linarith)
    rcases le_or_gt θ (u - 1) with h' | h'
    · right
      rw [sumEnter_of_ge hθ h', add_sub_cancel_left]
      exact lt_of_le_of_lt (abs_sumBump_le hδ hη.le _) (by linarith)
    · left
      have h3 := hfθ (u - 1) (abs_le.2 ⟨by linarith, h'.le⟩)
      have h4 := mul_le_abs_of_le_one (Real.smoothTransition.nonneg ((u - 1) / θ))
        (Real.smoothTransition.le_one _) (f (u - 1))
      have h5 := mul_le_abs_of_le_one (Real.smoothTransition.nonneg ((u - 1) / θ))
        (Real.smoothTransition.le_one _) (-f (u - 1))
      rw [abs_neg] at h5
      rw [sumEnter, sumBump_of_abs_le hδ (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  regular u _ := Or.inl (by simp)
  leave := by
    have hopen : Iio (-θ) ∈ 𝓝 (-(3 * δ / 4)) := Iio_mem_nhds (by linarith)
    filter_upwards [hopen] with u hu
    have hu' : u < -θ := hu
    refine ⟨by ring, ?_⟩
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith), sumLeave_of_le hθ hu'.le]
  enter := by
    have hopen : Ioi (1 + 5 * δ / 8) ∈ 𝓝 (1 + 3 * δ / 4) := Ioi_mem_nhds (by linarith)
    filter_upwards [hopen] with u hu
    have hu' : 1 + 5 * δ / 8 < u := hu
    refine ⟨by ring, ?_⟩
    rw [sumHeight_of_ge (u := u) hθ (by linarith), sumEnter_of_ge hθ (by linarith),
      sumBump_of_ge_pos hδ (by linarith)]
    ring
  inj₀ u _ u' _ h _ := h
  inj₁ u _ u' _ h _ := h
  inj₀₁ u hu u' hu' h := by
    have h' : u = u' - 1 := h
    have hu1 := hu.1
    have hu2 := hu.2
    have hu3 := hu'.1
    have hu4 := hu'.2
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith),
      sumHeight_of_ge (u := u') hθ (by linarith), ← h']
    exact (sumLeave_lt_sumEnter hδ hθ hθδ hη h0 hfθ hneg hpos (by linarith) (by linarith)).ne
  avoid₀ u hu h := by
    have hu1 : -(3 * δ / 4) ≤ u := hu.1
    have hu2 : u < δ := hu.2
    have h' : 0 ≤ 1 * (u - (1 + 3 * δ / 4 - 1)) ∨ 1 * (u - -(3 * δ / 4)) < 0 := h
    have h3 : 3 * δ / 4 ≤ u := by
      rcases h' with h' | h'
      · linarith
      · linarith
    have h4 := hpos u (by linarith) (by linarith)
    change sumHeight f δ θ η u ≠ f u - η
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith), sumLeave_of_ge hθ (by linarith)]
    intro hcon
    linarith
  avoid₁ u hu h := by
    have hu1 : 1 - δ < u := hu.1
    have hu2 : u < 1 + 3 * δ / 4 := hu.2
    have h' : 0 ≤ 1 * (u - (1 + 3 * δ / 4)) ∨ 1 * (u - 1 - -(3 * δ / 4)) < 0 := h
    have h3 : u - 1 < -(3 * δ / 4) := by
      rcases h' with h' | h'
      · linarith
      · linarith
    have h4 := hneg (u - 1) (by linarith) (by linarith)
    change sumHeight f δ θ η u ≠ f (u - 1) - η
    rw [sumHeight_of_ge (u := u) hθ (by linarith), sumEnter_of_nonpos hθ (by linarith),
      sumBump_of_le_neg hδ (by linarith)]
    intro hcon
    linarith
  avoid s hs h := by
    have h' : 0 ≤ 1 * (s - (1 + 3 * δ / 4 - 1)) ∨ 1 * (s - -(3 * δ / 4)) < 0 := h
    have hs' := abs_lt.1 hs
    rcases h' with h' | h'
    · have h4 := hmpos s ⟨by linarith, by linarith⟩
      intro hcon
      linarith
    · have h4 := hneg s (by linarith) (by linarith)
      intro hcon
      linarith
  cross₁ := by
    refine ⟨1 - δ / 2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [sumHeight_of_ge (u := 1 - δ / 2) hθ (by linarith),
        sumEnter_eq_zero_iff hδ hθ hθδ hη hηm hpos hmpos (by linarith)]
      ring
    · have h1 : sumHeight f δ θ η =ᶠ[𝓝 (1 - δ / 2)] fun u => sumBump δ η (u - 1) := by
        have hopen : Ioo θ 1 ∈ 𝓝 (1 - δ / 2) := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hopen] with u hu
        rw [sumHeight_of_ge hθ hu.1.le, sumEnter_of_nonpos hθ (by linarith [hu.2])]
      have h2 : HasDerivAt (fun u => sumBump δ η (u - 1)) (η * (8 / δ)) (1 - δ / 2) := by
        have h3 : HasDerivAt (sumBump δ η) (η * (8 / δ)) (1 - δ / 2 - 1) := by
          have h4 : (1 - δ / 2 : ℝ) - 1 = -(δ / 2) := by ring
          rw [h4]
          exact hasDerivAt_sumBump_left η hδ
        exact h3.comp_sub_const _ _
      rw [h1.deriv_eq, h2.deriv]
      positivity
    · intro u hu hY
      rcases le_or_gt u (1 - 5 * δ / 8) with h | h
      · rw [sumHeight_of_le (u := u) hδ hθ h] at hY
        have h3 := sumLeave_neg (u := u) hθ hη hfθ hneg (by linarith [hu.1])
        linarith
      · rw [sumHeight_of_ge (u := u) hθ (by linarith),
          sumEnter_eq_zero_iff hδ hθ hθδ hη hηm hpos hmpos (by linarith [hu.2])] at hY
        linarith
  notMem₂ u hu := by
    rw [sumHeight_of_le (u := u) hδ hθ (by linarith [hu.2])]
    exact (sumLeave_lt hθ hη hfθ hpos (by linarith [hu.2])).ne
  cross₂ := by
    refine ⟨1 + δ / 2, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [sumHeight_of_ge (u := 1 + δ / 2) hθ (by linarith),
        sumEnter_eq_iff hδ hθ hθδ hη hηm h0 hfθ hneg hmneg (by linarith)]
      ring
    · have h1 : (fun u => sumHeight f δ θ η u - f (u - 1)) =ᶠ[𝓝 (1 + δ / 2)]
          fun u => sumBump δ η (u - 1) := by
        have hopen : Ioi (1 + θ) ∈ 𝓝 (1 + δ / 2) := Ioi_mem_nhds (by linarith)
        filter_upwards [hopen] with u hu
        have hu' : 1 + θ < u := hu
        rw [sumHeight_of_ge (u := u) hθ (by linarith), sumEnter_of_ge hθ (by linarith)]
        ring
      have h2 : HasDerivAt (fun u => sumBump δ η (u - 1)) (-(η * (8 / δ))) (1 + δ / 2) := by
        have h3 : HasDerivAt (sumBump δ η) (-(η * (8 / δ))) (1 + δ / 2 - 1) := by
          have h4 : (1 + δ / 2 : ℝ) - 1 = δ / 2 := by ring
          rw [h4]
          exact hasDerivAt_sumBump_right η hδ
        exact h3.comp_sub_const _ _
      change deriv (fun u => sumHeight f δ θ η u - f (u - 1)) (1 + δ / 2) ≠ 0
      rw [h1.deriv_eq, h2.deriv]
      exact neg_ne_zero.2 (by positivity)
    · intro u hu hY
      have hY' : sumHeight f δ θ η u = f (u - 1) := hY
      rw [sumHeight_of_ge (u := u) hθ (by linarith [hu.1]),
        sumEnter_eq_iff hδ hθ hθδ hη hηm h0 hfθ hneg hmneg (by linarith [hu.1])] at hY'
      linarith

/-- **The track of the sum.**  For a smooth window function `f` vanishing at `0`, negative on
`(-2 δ, 0)` and positive on `(0, 2 δ)`, and any tube radius `ρ`, there is a track of direction
`1`: coordinates of a closed curve which runs forwards along both curves. -/
theorem exists_isTrack_one {f : ℝ → ℝ} {δ ρ : ℝ} (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ)
    (hδ' : 2 * δ < 1 / 2) (hρ : 0 < ρ) (h0 : f 0 = 0)
    (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0) (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s) :
    ∃ (η : ℝ) (S Y : ℝ → ℝ) (a b d : ℝ), IsTrack f δ ρ η 1 S Y a b d := by
  have hc : Continuous f := hf.continuous
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := 3 * δ / 8) (b := δ)).exists_isMinOn
    ⟨δ, by constructor <;> linarith⟩ hc.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_Icc (a := -δ) (b := -(3 * δ / 8))).exists_isMaxOn
    ⟨-δ, by constructor <;> linarith⟩ hc.continuousOn
  have h1 : 0 < f x₀ := hpos x₀ (by linarith [hx₀.1]) (by linarith [hx₀.2])
  have h2 : f x₁ < 0 := hneg x₁ (by linarith [hx₁.1]) (by linarith [hx₁.2])
  have hm : 0 < min (f x₀) (-f x₁) := lt_min h1 (by linarith)
  have hη : 0 < min (ρ / 4) (min (f x₀) (-f x₁) / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := Metric.continuousAt_iff.1 hc.continuousAt _ hη
  refine ⟨min (ρ / 4) (min (f x₀) (-f x₁) / 2), fun u => u,
    sumHeight f δ (min (θ₀ / 2) (δ / 8)) (min (ρ / 4) (min (f x₀) (-f x₁) / 2)),
    -(3 * δ / 4), 1 + 3 * δ / 4, 3 * δ / 4,
    isTrack_sumHeight (m := min (f x₀) (-f x₁)) hf hδ hδ' h0 hneg hpos
      (lt_min (by linarith) (by linarith)) (min_le_right _ _) hη
      (by linarith [min_le_left (ρ / 4) (min (f x₀) (-f x₁) / 2)])
      (by linarith [min_le_right (ρ / 4) (min (f x₀) (-f x₁) / 2)]) (fun x hx => ?_)
      (fun x hx => (min_le_left _ _).trans (isMinOn_iff.1 hmin x hx)) (fun x hx => ?_)⟩
  · have h3 : dist x 0 < θ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h4 := hθ₀' h3
    rwa [Real.dist_eq, h0, sub_zero] at h4
  · have h3 := isMaxOn_iff.1 hmax x hx
    have h4 := min_le_right (f x₀) (-f x₁)
    linarith

end Skein.Punctured
