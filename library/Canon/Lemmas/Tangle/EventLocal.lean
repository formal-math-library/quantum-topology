/-
Localisation at an event point of a family of tangles and clean crossing of squares by plane
curves: tools for the passage of an event in the proof of Reidemeister's theorem for tangle
diagrams.
-/
import Canon.Lemmas.Tangle.EventWindows

/-!
# Clean crossing of a square and localisation at an event point

The plane `ℝ × ℝ` carries the sup metric, so that its balls are squares with sides parallel to
the axes.

## Main results

* `Reidemeister.Smooth.IsCleanWindow v τ₀ w`: on the window `[τ₀ - w, τ₀ + w]`, away from `τ₀`,
  both coordinates of the velocity `v` are nonzero, or one of them dominates the other.
* `Reidemeister.Smooth.exists_isCleanWindow_of_cusp`: cusps of a plane curve have clean
  windows.
* `Reidemeister.Smooth.eventually_exists_clean_crossing`: a plane curve close to a curve with a
  clean window crosses every small square round the centre of the window cleanly: the times at
  which it lies in the closed square form one interval, with ends on the boundary of the square.
* `TangleB.rect_sub_add_eq_closedBall`, `TangleB.openRect_sub_add_eq_ball`: squares are coordinate
  rectangles.
* `TangleB.exists_radius_forall_familyCurve_near`: localisation at a point of the plane: the
  parameters at which the members of a family near the time `e` lie over a small square round
  `x₀` are close to the parameters at which the member at time `e` lies over `x₀`.
* `TangleB.abs_hybridTime_sub_lt`, `TangleB.hybridCurve_sub_int`: the times and the periods of
  hybrids.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace Reidemeister.Smooth

/-- The velocity field `v` of a plane curve has a *clean window* of half-width `w` round `τ₀`:
at all times `τ ≠ τ₀` of the window `[τ₀ - w, τ₀ + w]` both coordinates of the velocity are
nonzero, or at all such times the second coordinate is larger than the first in absolute value,
or at all such times the first is larger than the second.  In each case the sup distance of the
curve from its point at time `τ₀` is strictly monotone on either side of `τ₀`. -/
def IsCleanWindow (v : ℝ → ℝ × ℝ) (τ₀ w : ℝ) : Prop :=
  (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), τ ≠ τ₀ → (v τ).1 ≠ 0 ∧ (v τ).2 ≠ 0) ∨
  (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), τ ≠ τ₀ → |(v τ).1| < |(v τ).2|) ∨
  (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), τ ≠ τ₀ → |(v τ).2| < |(v τ).1|)

/-- The absolute value of a function is strictly increasing on an interval on which the product
of the function and its derivative is positive. -/
theorem strictMonoOn_abs_of_mul_pos {g g' : ℝ → ℝ} {α β : ℝ}
    (hd : ∀ τ ∈ Icc α β, HasDerivAt g (g' τ) τ) (hpos : ∀ τ ∈ Icc α β, 0 < g τ * g' τ) :
    StrictMonoOn (fun τ => |g τ|) (Icc α β) := by
  have hsq : StrictMonoOn (fun τ => g τ * g τ) (Icc α β) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc α β) ?_ ?_
    · exact fun τ hτ => ((hd τ hτ).fun_mul (hd τ hτ)).continuousAt.continuousWithinAt
    · intro τ hτ
      have hτ' := interior_subset hτ
      rw [((hd τ hτ').fun_mul (hd τ hτ')).deriv]
      have := hpos τ hτ'
      linarith
  intro τ₁ h₁ τ₂ h₂ h12
  have := hsq h₁ h₂ h12
  simp only [← sq] at this
  exact sq_lt_sq.1 this

/-- A function that vanishes at the left end of an interval and whose derivative is continuous
and does not vanish on the rest of the interval has there the sign of its derivative. -/
theorem mul_deriv_pos_of_ne_zero {f f' : ℝ → ℝ} {τ₀ w : ℝ}
    (hf : ContinuousOn f (Icc τ₀ (τ₀ + w))) (h0 : f τ₀ = 0)
    (hd : ∀ τ ∈ Ioc τ₀ (τ₀ + w), HasDerivAt f (f' τ) τ)
    (hf' : ContinuousOn f' (Ioc τ₀ (τ₀ + w))) (hne : ∀ τ ∈ Ioc τ₀ (τ₀ + w), f' τ ≠ 0) :
    ∀ τ ∈ Ioc τ₀ (τ₀ + w), 0 < f τ * f' τ := by
  have hint : interior (Icc τ₀ (τ₀ + w)) ⊆ Ioc τ₀ (τ₀ + w) := by
    rw [interior_Icc]; exact Ioo_subset_Ioc_self
  have hsign : (∀ τ ∈ Ioc τ₀ (τ₀ + w), 0 < f' τ) ∨ ∀ τ ∈ Ioc τ₀ (τ₀ + w), f' τ < 0 := by
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨τ₁, h₁, h₁'⟩, τ₂, h₂, h₂'⟩ := hcon
    have hpre : IsPreconnected (f' '' Ioc τ₀ (τ₀ + w)) := isPreconnected_Ioc.image f' hf'
    have hz : (0 : ℝ) ∈ f' '' Ioc τ₀ (τ₀ + w) :=
      hpre.ordConnected.out (mem_image_of_mem f' h₁) (mem_image_of_mem f' h₂) ⟨h₁', h₂'⟩
    obtain ⟨τ, hτ, hτ0⟩ := hz
    exact hne τ hτ hτ0
  intro τ hτ
  have hτ' : τ ∈ Icc τ₀ (τ₀ + w) := ⟨hτ.1.le, hτ.2⟩
  have hτ₀ : τ₀ ∈ Icc τ₀ (τ₀ + w) := ⟨le_rfl, hτ.1.le.trans hτ.2⟩
  rcases hsign with hs | hs
  · have hmono : StrictMonoOn f (Icc τ₀ (τ₀ + w)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hf fun x hx => by
        rw [(hd x (hint hx)).deriv]; exact hs x (hint hx)
    have := hmono hτ₀ hτ' hτ.1
    rw [h0] at this
    exact mul_pos this (hs τ hτ)
  · have hanti : StrictAntiOn f (Icc τ₀ (τ₀ + w)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hf fun x hx => by
        rw [(hd x (hint hx)).deriv]; exact hs x (hint hx)
    have := hanti hτ₀ hτ' hτ.1
    rw [h0] at this
    exact mul_pos_of_neg_of_neg this (hs τ hτ)

/-- If two functions vanish at the left end of an interval and the derivative of the second
dominates the derivative of the first in absolute value on the rest of the interval, then the
second function dominates the first in absolute value there, and has the sign of its
derivative. -/
theorem abs_lt_abs_of_abs_deriv_lt {f f' g g' : ℝ → ℝ} {τ₀ w : ℝ}
    (hf : ContinuousOn f (Icc τ₀ (τ₀ + w))) (hg : ContinuousOn g (Icc τ₀ (τ₀ + w)))
    (hf0 : f τ₀ = 0) (hg0 : g τ₀ = 0)
    (hdf : ∀ τ ∈ Ioc τ₀ (τ₀ + w), HasDerivAt f (f' τ) τ)
    (hdg : ∀ τ ∈ Ioc τ₀ (τ₀ + w), HasDerivAt g (g' τ) τ)
    (hf' : ContinuousOn f' (Ioc τ₀ (τ₀ + w))) (hg' : ContinuousOn g' (Ioc τ₀ (τ₀ + w)))
    (hlt : ∀ τ ∈ Ioc τ₀ (τ₀ + w), |f' τ| < |g' τ|) :
    ∀ τ ∈ Ioc τ₀ (τ₀ + w), |f τ| < |g τ| ∧ 0 < g τ * g' τ := by
  have hgne : ∀ τ ∈ Ioc τ₀ (τ₀ + w), g' τ ≠ 0 := fun τ hτ h0 => by
    have := hlt τ hτ
    rw [h0, abs_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg _))
  have hG := mul_deriv_pos_of_ne_zero hg hg0 hdg hg' hgne
  have hU := mul_deriv_pos_of_ne_zero (f := fun τ => g τ - f τ) (f' := fun τ => g' τ - f' τ)
    (hg.sub hf) (by simp [hf0, hg0]) (fun τ hτ => (hdg τ hτ).sub (hdf τ hτ)) (hg'.sub hf')
    (fun τ hτ h0 => by
      have := hlt τ hτ
      have h1 : g' τ = f' τ := by linarith
      rw [h1] at this
      exact lt_irrefl _ this)
  have hV := mul_deriv_pos_of_ne_zero (f := fun τ => g τ + f τ) (f' := fun τ => g' τ + f' τ)
    (hg.add hf) (by simp [hf0, hg0]) (fun τ hτ => (hdg τ hτ).add (hdf τ hτ)) (hg'.add hf')
    (fun τ hτ h0 => by
      have := hlt τ hτ
      have h1 : g' τ = -f' τ := by linarith
      rw [h1, abs_neg] at this
      exact lt_irrefl _ this)
  intro τ hτ
  refine ⟨?_, hG τ hτ⟩
  have h1 := hG τ hτ
  have h2 := hU τ hτ
  have h3 := hV τ hτ
  have h4 := hlt τ hτ
  rcases lt_or_gt_of_ne (hgne τ hτ) with hneg | hpos
  · rw [abs_of_neg hneg] at h4
    have hgτ : g τ < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hneg.le
      linarith
    have hu' : g' τ - f' τ < 0 := by linarith [neg_abs_le (f' τ)]
    have hv' : g' τ + f' τ < 0 := by linarith [le_abs_self (f' τ)]
    have hu : g τ - f τ < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hu'.le
      linarith
    have hv : g τ + f τ < 0 := by
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hv'.le
      linarith
    rw [abs_of_neg hgτ, abs_lt]
    constructor <;> linarith
  · rw [abs_of_pos hpos] at h4
    have hgτ : 0 < g τ := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpos.le
      linarith
    have hu' : 0 < g' τ - f' τ := by linarith [le_abs_self (f' τ)]
    have hv' : 0 < g' τ + f' τ := by linarith [neg_abs_le (f' τ)]
    have hu : 0 < g τ - f τ := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hu'.le
      linarith
    have hv : 0 < g τ + f τ := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hv'.le
      linarith
    rw [abs_of_pos hgτ, abs_lt]
    constructor <;> linarith

/-- The three kinds of clean half-window of a pair of functions that vanish at `τ₀`, in terms of
the functions themselves: both move away from `0`, or the second one dominates and moves away from
`0`, or the first one does. -/
theorem exists_side_of_deriv {f g f' g' : ℝ → ℝ} {τ₀ w : ℝ}
    (hf : ContinuousOn f (Icc τ₀ (τ₀ + w))) (hg : ContinuousOn g (Icc τ₀ (τ₀ + w)))
    (hf' : ContinuousOn f' (Ioc τ₀ (τ₀ + w))) (hg' : ContinuousOn g' (Ioc τ₀ (τ₀ + w)))
    (hder : ∀ τ, (f' τ ≠ 0 ∨ g' τ ≠ 0) → HasDerivAt f (f' τ) τ ∧ HasDerivAt g (g' τ) τ)
    (hf0 : f τ₀ = 0) (hg0 : g τ₀ = 0)
    (h : (∀ τ ∈ Ioc τ₀ (τ₀ + w), f' τ ≠ 0 ∧ g' τ ≠ 0) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |f' τ| < |g' τ|) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |g' τ| < |f' τ|)) :
    (∀ τ ∈ Ioc τ₀ (τ₀ + w), 0 < f τ * f' τ ∧ 0 < g τ * g' τ) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |f τ| < |g τ| ∧ 0 < g τ * g' τ) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |g τ| < |f τ| ∧ 0 < f τ * f' τ) := by
  rcases h with h | h | h
  · left
    have h1 := mul_deriv_pos_of_ne_zero hf hf0 (fun τ hτ => (hder τ (Or.inl (h τ hτ).1)).1) hf'
      fun τ hτ => (h τ hτ).1
    have h2 := mul_deriv_pos_of_ne_zero hg hg0 (fun τ hτ => (hder τ (Or.inl (h τ hτ).1)).2) hg'
      fun τ hτ => (h τ hτ).2
    exact fun τ hτ => ⟨h1 τ hτ, h2 τ hτ⟩
  · right; left
    have hne : ∀ τ ∈ Ioc τ₀ (τ₀ + w), g' τ ≠ 0 := fun τ hτ h0 => by
      have := h τ hτ
      rw [h0, abs_zero] at this
      exact absurd this (not_lt.2 (abs_nonneg _))
    exact abs_lt_abs_of_abs_deriv_lt hf hg hf0 hg0 (fun τ hτ => (hder τ (Or.inr (hne τ hτ))).1)
      (fun τ hτ => (hder τ (Or.inr (hne τ hτ))).2) hf' hg' h
  · right; right
    have hne : ∀ τ ∈ Ioc τ₀ (τ₀ + w), f' τ ≠ 0 := fun τ hτ h0 => by
      have := h τ hτ
      rw [h0, abs_zero] at this
      exact absurd this (not_lt.2 (abs_nonneg _))
    exact abs_lt_abs_of_abs_deriv_lt hg hf hg0 hf0 (fun τ hτ => (hder τ (Or.inl (hne τ hτ))).2)
      (fun τ hτ => (hder τ (Or.inl (hne τ hτ))).1) hg' hf' h

/-- A jointly continuous family of functions `D p` that is small at `(p₀, τ₀)`, large at
`(p₀, τ₀ + w)` and strictly increasing wherever an open condition `S` holds, which holds at `p₀`
on `(τ₀, τ₀ + w]`, crosses the level `r` exactly once on `[τ₀, τ₀ + w]`, for all `p` near `p₀`. -/
theorem eventually_exists_exit {P : Type*} [TopologicalSpace P] {D : P → ℝ → ℝ}
    (hD : Continuous fun q : P × ℝ => D q.1 q.2) {S : P → ℝ → Prop} {p₀ : P} {τ₀ w r : ℝ}
    (hw : 0 < w) (hD0 : D p₀ τ₀ < r) (hDw : r < D p₀ (τ₀ + w))
    (hS : ∀ τ ∈ Ioc τ₀ (τ₀ + w), ∀ᶠ q : P × ℝ in 𝓝 (p₀, τ), S q.1 q.2)
    (hmono : ∀ p α β, (∀ τ ∈ Icc α β, S p τ) → StrictMonoOn (D p) (Icc α β)) :
    ∀ᶠ p in 𝓝 p₀, ∃ τp, τ₀ < τp ∧ τp < τ₀ + w ∧
      (∀ τ ∈ Icc τ₀ (τ₀ + w), D p τ ≤ r ↔ τ ≤ τp) ∧ (∀ τ ∈ Ico τ₀ τp, D p τ < r) ∧
      D p τp = r := by
  have hmid : ∀ᶠ q : P × ℝ in 𝓝 (p₀, τ₀), D q.1 q.2 < r :=
    hD.continuousAt.eventually (gt_mem_nhds hD0)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hmid
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨w₁, hw₁pos, hw₁ε, hw₁w⟩ : ∃ w₁, 0 < w₁ ∧ w₁ < ε ∧ w₁ < w :=
    ⟨min (ε / 2) (w / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hJ : Icc (τ₀ + w₁) (τ₀ + w) ⊆ Ioc τ₀ (τ₀ + w) := fun τ hτ =>
    ⟨by linarith [hτ.1], hτ.2⟩
  have hside : ∀ᶠ p in 𝓝 p₀, ∀ τ ∈ Icc (τ₀ + w₁) (τ₀ + w), S p τ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => hS τ (hJ hτ)
  have hend : ∀ᶠ p in 𝓝 p₀, r < D p (τ₀ + w) := by
    have hc : Continuous fun p => D p (τ₀ + w) :=
      hD.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.eventually (lt_mem_nhds hDw)
  filter_upwards [hU, hside, hend] with p hpU hpS hpend
  have hmidp : ∀ τ ∈ Icc τ₀ (τ₀ + w₁), D p τ < r := fun τ hτ => by
    have hτV : τ ∈ V := hεV (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2])
    exact hUV (show (p, τ) ∈ U ×ˢ V from ⟨hpU, hτV⟩)
  have hmonop := hmono p _ _ hpS
  have hcont : ContinuousOn (D p) (Icc (τ₀ + w₁) (τ₀ + w)) :=
    (hD.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hle : τ₀ + w₁ ≤ τ₀ + w := by linarith
  have hleft : D p (τ₀ + w₁) < r := hmidp _ ⟨by linarith, le_rfl⟩
  obtain ⟨τp, hτpJ, hτp⟩ := intermediate_value_Icc hle hcont ⟨hleft.le, hpend.le⟩
  have h1 : τ₀ + w₁ < τp := by
    rcases eq_or_lt_of_le hτpJ.1 with h | h
    · rw [← h] at hτp
      exact absurd hτp hleft.ne
    · exact h
  have h2 : τp < τ₀ + w := by
    rcases eq_or_lt_of_le hτpJ.2 with h | h
    · rw [h] at hτp
      exact absurd hτp hpend.ne'
    · exact h
  refine ⟨τp, by linarith, h2, ?_, ?_, hτp⟩
  · intro τ hτ
    rcases le_or_gt τ (τ₀ + w₁) with hle' | hgt
    · exact ⟨fun _ => by linarith, fun _ => (hmidp τ ⟨hτ.1, hle'⟩).le⟩
    · have hτJ : τ ∈ Icc (τ₀ + w₁) (τ₀ + w) := ⟨hgt.le, hτ.2⟩
      rw [← hτp]
      exact hmonop.le_iff_le hτJ hτpJ
  · intro τ hτ
    rcases le_or_gt τ (τ₀ + w₁) with hle' | hgt
    · exact hmidp τ ⟨hτ.1, hle'⟩
    · have hτJ : τ ∈ Icc (τ₀ + w₁) (τ₀ + w) := ⟨hgt.le, by linarith [hτ.2]⟩
      rw [← hτp]
      exact hmonop hτJ hτpJ hτ.2

/-- For a jointly continuous family of pairs of functions with a clean half-window at `p₀`, the
larger of the two absolute values crosses every small level exactly once on the half-window, for
all parameters near `p₀`. -/
theorem eventually_exists_exit_max_abs {P : Type*} [TopologicalSpace P] {f g f' g' : P → ℝ → ℝ}
    (hf : Continuous fun q : P × ℝ => f q.1 q.2) (hg : Continuous fun q : P × ℝ => g q.1 q.2)
    (hf' : Continuous fun q : P × ℝ => f' q.1 q.2) (hg' : Continuous fun q : P × ℝ => g' q.1 q.2)
    (hder : ∀ p τ, (f' p τ ≠ 0 ∨ g' p τ ≠ 0) →
      HasDerivAt (f p) (f' p τ) τ ∧ HasDerivAt (g p) (g' p τ) τ)
    {p₀ : P} {τ₀ w : ℝ} (hw : 0 < w) (hf0 : f p₀ τ₀ = 0) (hg0 : g p₀ τ₀ = 0)
    (h : (∀ τ ∈ Ioc τ₀ (τ₀ + w), f' p₀ τ ≠ 0 ∧ g' p₀ τ ≠ 0) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |f' p₀ τ| < |g' p₀ τ|) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |g' p₀ τ| < |f' p₀ τ|))
    {r : ℝ} (hr : 0 < r) (hrp : r < max |f p₀ (τ₀ + w)| |g p₀ (τ₀ + w)|) :
    ∀ᶠ p in 𝓝 p₀, ∃ τp, τ₀ < τp ∧ τp < τ₀ + w ∧
      (∀ τ ∈ Icc τ₀ (τ₀ + w), max |f p τ| |g p τ| ≤ r ↔ τ ≤ τp) ∧
      (∀ τ ∈ Ico τ₀ τp, max |f p τ| |g p τ| < r) ∧ max |f p τp| |g p τp| = r := by
  have hfa : Continuous fun q : P × ℝ => |f q.1 q.2| := hf.abs
  have hga : Continuous fun q : P × ℝ => |g q.1 q.2| := hg.abs
  have hD : Continuous fun q : P × ℝ => max |f q.1 q.2| |g q.1 q.2| := hfa.max hga
  have hD0 : max |f p₀ τ₀| |g p₀ τ₀| < r := by simp [hf0, hg0, hr]
  have hsec : ∀ {φ : P → ℝ → ℝ}, Continuous (fun q : P × ℝ => φ q.1 q.2) → Continuous (φ p₀) :=
    fun hφ => hφ.comp (continuous_const.prodMk continuous_id)
  have hside := exists_side_of_deriv (hsec hf).continuousOn (hsec hg).continuousOn
    (hsec hf').continuousOn (hsec hg').continuousOn (hder p₀) hf0 hg0 h
  rcases hside with hs | hs | hs
  · refine eventually_exists_exit (S := fun p τ => 0 < f p τ * f' p τ ∧ 0 < g p τ * g' p τ)
      hD hw hD0 hrp ?_ ?_
    · intro τ hτ
      exact ((hf.mul hf').continuousAt.eventually (lt_mem_nhds (hs τ hτ).1)).and
        ((hg.mul hg').continuousAt.eventually (lt_mem_nhds (hs τ hτ).2))
    · intro p α β hS
      have hF := strictMonoOn_abs_of_mul_pos (g := f p) (g' := f' p)
        (fun τ hτ => (hder p τ (Or.inl (right_ne_zero_of_mul (hS τ hτ).1.ne'))).1)
        (fun τ hτ => (hS τ hτ).1)
      have hG := strictMonoOn_abs_of_mul_pos (g := g p) (g' := g' p)
        (fun τ hτ => (hder p τ (Or.inl (right_ne_zero_of_mul (hS τ hτ).1.ne'))).2)
        (fun τ hτ => (hS τ hτ).2)
      intro τ₁ h₁ τ₂ h₂ h12
      exact max_lt_max (hF h₁ h₂ h12) (hG h₁ h₂ h12)
  · refine eventually_exists_exit (S := fun p τ => |f p τ| < |g p τ| ∧ 0 < g p τ * g' p τ)
      hD hw hD0 hrp ?_ ?_
    · intro τ hτ
      exact (hfa.continuousAt.eventually_lt hga.continuousAt (hs τ hτ).1).and
        ((hg.mul hg').continuousAt.eventually (lt_mem_nhds (hs τ hτ).2))
    · intro p α β hS
      have hG := strictMonoOn_abs_of_mul_pos (g := g p) (g' := g' p)
        (fun τ hτ => (hder p τ (Or.inr (right_ne_zero_of_mul (hS τ hτ).2.ne'))).2)
        (fun τ hτ => (hS τ hτ).2)
      exact hG.congr fun τ hτ => (max_eq_right (hS τ hτ).1.le).symm
  · refine eventually_exists_exit (S := fun p τ => |g p τ| < |f p τ| ∧ 0 < f p τ * f' p τ)
      hD hw hD0 hrp ?_ ?_
    · intro τ hτ
      exact (hga.continuousAt.eventually_lt hfa.continuousAt (hs τ hτ).1).and
        ((hf.mul hf').continuousAt.eventually (lt_mem_nhds (hs τ hτ).2))
    · intro p α β hS
      have hF := strictMonoOn_abs_of_mul_pos (g := f p) (g' := f' p)
        (fun τ hτ => (hder p τ (Or.inl (right_ne_zero_of_mul (hS τ hτ).2.ne'))).1)
        (fun τ hτ => (hS τ hτ).2)
      exact hF.congr fun τ hτ => (max_eq_left (hS τ hτ).1.le).symm

/-- The coordinates of a plane curve are differentiable where its velocity does not vanish, with
the coordinates of the velocity as derivatives. -/
theorem hasDerivAt_fst_snd_of_deriv_ne_zero {γ₀ : ℝ → ℝ × ℝ} {τ : ℝ} (x₀ : ℝ × ℝ)
    (hne : (deriv γ₀ τ).1 ≠ 0 ∨ (deriv γ₀ τ).2 ≠ 0) :
    HasDerivAt (fun τ => (γ₀ τ).1 - x₀.1) (deriv γ₀ τ).1 τ ∧
      HasDerivAt (fun τ => (γ₀ τ).2 - x₀.2) (deriv γ₀ τ).2 τ := by
  have hne' : deriv γ₀ τ ≠ 0 := by
    intro h0
    rw [h0] at hne
    simp at hne
  have hd : HasDerivAt γ₀ (deriv γ₀ τ) τ := (differentiableAt_of_deriv_ne_zero hne').hasDerivAt
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd).sub_const x₀.1,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd).sub_const x₀.2⟩

/-- Clean exit to the right: for a jointly continuous family of plane curves with jointly
continuous velocity whose member `γ p₀` has a clean half-window `(τ₀, τ₀ + w]`, and a radius `r`
below the distance of `γ p₀ (τ₀ + w)` from the centre `γ p₀ τ₀`, every curve `γ p` with `p` near
`p₀` leaves the closed square of radius `r` round the centre exactly once on `[τ₀, τ₀ + w]`. -/
theorem eventually_exists_exit_right {P : Type*} [TopologicalSpace P] {γ : P → ℝ → ℝ × ℝ}
    (hγ : Continuous fun q : P × ℝ => γ q.1 q.2)
    (hγ' : Continuous fun q : P × ℝ => deriv (γ q.1) q.2) {p₀ : P} {τ₀ w : ℝ} (hw : 0 < w)
    (h : (∀ τ ∈ Ioc τ₀ (τ₀ + w), (deriv (γ p₀) τ).1 ≠ 0 ∧ (deriv (γ p₀) τ).2 ≠ 0) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |(deriv (γ p₀) τ).1| < |(deriv (γ p₀) τ).2|) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |(deriv (γ p₀) τ).2| < |(deriv (γ p₀) τ).1|))
    {r : ℝ} (hr : 0 < r) (hrp : r < dist (γ p₀ (τ₀ + w)) (γ p₀ τ₀)) :
    ∀ᶠ p in 𝓝 p₀, ∃ τp, τ₀ < τp ∧ τp < τ₀ + w ∧
      (∀ τ ∈ Icc τ₀ (τ₀ + w), dist (γ p τ) (γ p₀ τ₀) ≤ r ↔ τ ≤ τp) ∧
      (∀ τ ∈ Ico τ₀ τp, dist (γ p τ) (γ p₀ τ₀) < r) ∧ dist (γ p τp) (γ p₀ τ₀) = r := by
  generalize hx₀ : γ p₀ τ₀ = x₀ at hrp ⊢
  have hdist : ∀ p τ, dist (γ p τ) x₀ = max |(γ p τ).1 - x₀.1| |(γ p τ).2 - x₀.2| :=
    fun p τ => by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [hdist] at hrp ⊢
  exact eventually_exists_exit_max_abs (f := fun p τ => (γ p τ).1 - x₀.1)
    (g := fun p τ => (γ p τ).2 - x₀.2) (f' := fun p τ => (deriv (γ p) τ).1)
    (g' := fun p τ => (deriv (γ p) τ).2) ((continuous_fst.comp hγ).sub continuous_const)
    ((continuous_snd.comp hγ).sub continuous_const) (continuous_fst.comp hγ')
    (continuous_snd.comp hγ') (fun p τ hne => hasDerivAt_fst_snd_of_deriv_ne_zero x₀ hne) hw
    (by simp [hx₀]) (by simp [hx₀]) h hr hrp

/-- Clean exit to the left: the mirror image of `eventually_exists_exit_right`. -/
theorem eventually_exists_exit_left {P : Type*} [TopologicalSpace P] {γ : P → ℝ → ℝ × ℝ}
    (hγ : Continuous fun q : P × ℝ => γ q.1 q.2)
    (hγ' : Continuous fun q : P × ℝ => deriv (γ q.1) q.2) {p₀ : P} {τ₀ w : ℝ} (hw : 0 < w)
    (h : (∀ τ ∈ Ico (τ₀ - w) τ₀, (deriv (γ p₀) τ).1 ≠ 0 ∧ (deriv (γ p₀) τ).2 ≠ 0) ∨
      (∀ τ ∈ Ico (τ₀ - w) τ₀, |(deriv (γ p₀) τ).1| < |(deriv (γ p₀) τ).2|) ∨
      (∀ τ ∈ Ico (τ₀ - w) τ₀, |(deriv (γ p₀) τ).2| < |(deriv (γ p₀) τ).1|))
    {r : ℝ} (hr : 0 < r) (hrm : r < dist (γ p₀ (τ₀ - w)) (γ p₀ τ₀)) :
    ∀ᶠ p in 𝓝 p₀, ∃ τm, τ₀ - w < τm ∧ τm < τ₀ ∧
      (∀ τ ∈ Icc (τ₀ - w) τ₀, dist (γ p τ) (γ p₀ τ₀) ≤ r ↔ τm ≤ τ) ∧
      (∀ τ ∈ Ioc τm τ₀, dist (γ p τ) (γ p₀ τ₀) < r) ∧ dist (γ p τm) (γ p₀ τ₀) = r := by
  have hderiv : ∀ p τ, deriv (fun σ => γ p (2 * τ₀ - σ)) τ = -deriv (γ p) (2 * τ₀ - τ) :=
    fun p τ => deriv_comp_const_sub (γ p) (2 * τ₀) τ
  have hmem : ∀ τ ∈ Ioc τ₀ (τ₀ + w), 2 * τ₀ - τ ∈ Ico (τ₀ - w) τ₀ := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hrefl : Continuous fun q : P × ℝ => (q.1, 2 * τ₀ - q.2) := by fun_prop
  have e1 : 2 * τ₀ - τ₀ = τ₀ := by ring
  have e2 : 2 * τ₀ - (τ₀ + w) = τ₀ - w := by ring
  have key := eventually_exists_exit_right (γ := fun p τ => γ p (2 * τ₀ - τ)) (p₀ := p₀)
    (τ₀ := τ₀) (w := w) (r := r)
    (hγ.comp hrefl)
    (by
      simp only [hderiv]
      exact (hγ'.comp hrefl).neg) hw
    (by
      simp only [hderiv, Prod.fst_neg, Prod.snd_neg, neg_ne_zero, abs_neg]
      rcases h with h | h | h
      · exact Or.inl fun τ hτ => h _ (hmem τ hτ)
      · exact Or.inr (Or.inl fun τ hτ => h _ (hmem τ hτ))
      · exact Or.inr (Or.inr fun τ hτ => h _ (hmem τ hτ))) hr
    (by simpa only [e1, e2] using hrm)
  simp only [e1] at key
  filter_upwards [key] with p ⟨τq, hq1, hq2, hq3, hq4, hq5⟩
  refine ⟨2 * τ₀ - τq, by linarith, by linarith, ?_, ?_, hq5⟩
  · intro τ hτ
    have := hq3 (2 * τ₀ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [sub_sub_cancel] at this
    rw [this]
    constructor <;> intro h' <;> linarith
  · intro τ hτ
    have := hq4 (2 * τ₀ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rwa [sub_sub_cancel] at this

/-- The right end of a clean half-window lies away from its centre. -/
theorem dist_pos_of_clean_right {γ₀ : ℝ → ℝ × ℝ} (hγ₀ : Continuous γ₀)
    (hγ₀' : Continuous (deriv γ₀)) {τ₀ w : ℝ} (hw : 0 < w)
    (h : (∀ τ ∈ Ioc τ₀ (τ₀ + w), (deriv γ₀ τ).1 ≠ 0 ∧ (deriv γ₀ τ).2 ≠ 0) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |(deriv γ₀ τ).1| < |(deriv γ₀ τ).2|) ∨
      (∀ τ ∈ Ioc τ₀ (τ₀ + w), |(deriv γ₀ τ).2| < |(deriv γ₀ τ).1|)) :
    0 < dist (γ₀ (τ₀ + w)) (γ₀ τ₀) := by
  have hside := exists_side_of_deriv (f := fun τ => (γ₀ τ).1 - (γ₀ τ₀).1)
    (g := fun τ => (γ₀ τ).2 - (γ₀ τ₀).2) (f' := fun τ => (deriv γ₀ τ).1)
    (g' := fun τ => (deriv γ₀ τ).2) (τ₀ := τ₀) (w := w)
    ((continuous_fst.comp hγ₀).sub continuous_const).continuousOn
    ((continuous_snd.comp hγ₀).sub continuous_const).continuousOn
    (continuous_fst.comp hγ₀').continuousOn (continuous_snd.comp hγ₀').continuousOn
    (fun τ hne => hasDerivAt_fst_snd_of_deriv_ne_zero (γ₀ τ₀) hne) (by simp) (by simp) h
  have hmem : τ₀ + w ∈ Ioc τ₀ (τ₀ + w) := ⟨by linarith, le_rfl⟩
  rw [dist_pos]
  intro heq
  rcases hside with hs | hs | hs
  · have := (hs _ hmem).1
    simp [heq] at this
  · have := (hs _ hmem).2
    simp [heq] at this
  · have := (hs _ hmem).2
    simp [heq] at this

/-- The two ends of a clean window lie away from its centre; every positive radius below their
distances from the centre is admissible in `eventually_exists_clean_crossing`. -/
theorem IsCleanWindow.dist_pos {γ₀ : ℝ → ℝ × ℝ} (hγ₀ : Continuous γ₀)
    (hγ₀' : Continuous (deriv γ₀)) {τ₀ w : ℝ} (hw : 0 < w)
    (h : IsCleanWindow (deriv γ₀) τ₀ w) :
    0 < dist (γ₀ (τ₀ - w)) (γ₀ τ₀) ∧ 0 < dist (γ₀ (τ₀ + w)) (γ₀ τ₀) := by
  have hsubR : ∀ τ ∈ Ioc τ₀ (τ₀ + w), τ ∈ Icc (τ₀ - w) (τ₀ + w) ∧ τ ≠ τ₀ := fun τ hτ =>
    ⟨⟨by linarith [hτ.1], hτ.2⟩, hτ.1.ne'⟩
  have hmem : ∀ τ ∈ Ioc τ₀ (τ₀ + w), 2 * τ₀ - τ ∈ Icc (τ₀ - w) (τ₀ + w) ∧ 2 * τ₀ - τ ≠ τ₀ :=
    fun τ hτ => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by linarith [hτ.1]⟩
  have hderiv : ∀ τ, deriv (fun σ => γ₀ (2 * τ₀ - σ)) τ = -deriv γ₀ (2 * τ₀ - τ) :=
    fun τ => deriv_comp_const_sub γ₀ (2 * τ₀) τ
  have hrefl : Continuous fun σ : ℝ => 2 * τ₀ - σ := by fun_prop
  have e1 : 2 * τ₀ - τ₀ = τ₀ := by ring
  have e2 : 2 * τ₀ - (τ₀ + w) = τ₀ - w := by ring
  constructor
  · have key := dist_pos_of_clean_right (γ₀ := fun σ => γ₀ (2 * τ₀ - σ)) (τ₀ := τ₀) (w := w)
      (hγ₀.comp hrefl)
      (by
        have : deriv (fun σ => γ₀ (2 * τ₀ - σ)) = fun τ => -deriv γ₀ (2 * τ₀ - τ) :=
          funext hderiv
        rw [this]
        exact (hγ₀'.comp hrefl).neg) hw
      (by
        simp only [hderiv, Prod.fst_neg, Prod.snd_neg, neg_ne_zero, abs_neg]
        rcases h with h | h | h
        · exact Or.inl fun τ hτ => h _ (hmem τ hτ).1 (hmem τ hτ).2
        · exact Or.inr (Or.inl fun τ hτ => h _ (hmem τ hτ).1 (hmem τ hτ).2)
        · exact Or.inr (Or.inr fun τ hτ => h _ (hmem τ hτ).1 (hmem τ hτ).2))
    simpa only [e1, e2] using key
  · refine dist_pos_of_clean_right hγ₀ hγ₀' hw ?_
    rcases h with h | h | h
    · exact Or.inl fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2
    · exact Or.inr (Or.inl fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2)
    · exact Or.inr (Or.inr fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2)

/-- A property that holds near `τ₀`, except perhaps at `τ₀`, holds on all small windows round
`τ₀` with `τ₀` removed. -/
theorem exists_window_of_eventually_nhdsNE {Q : ℝ → Prop} {τ₀ : ℝ}
    (h : ∀ᶠ τ in 𝓝[≠] τ₀, Q τ) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), τ ≠ τ₀ → Q τ := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hball⟩ := h
  refine ⟨ε / 2, by linarith, fun w _ hwle τ hτ hne => hball ?_ hne⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hτ.1, hτ.2]

/-- If `f` and `g` vanish at `τ₀` and the derivative of `g` there dominates the derivative of
`f` in absolute value, then `g` dominates `f` in absolute value near `τ₀`, except at `τ₀`. -/
theorem eventually_abs_lt_abs_of_hasDerivAt {f g : ℝ → ℝ} {a b τ₀ : ℝ} (hf : HasDerivAt f a τ₀)
    (hg : HasDerivAt g b τ₀) (hf0 : f τ₀ = 0) (hg0 : g τ₀ = 0) (hab : |a| < |b|) :
    ∀ᶠ τ in 𝓝[≠] τ₀, |f τ| < |g τ| := by
  have h1 : Tendsto (fun τ => |slope f τ₀ τ|) (𝓝[≠] τ₀) (𝓝 |a|) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).abs
  have h2 : Tendsto (fun τ => |slope g τ₀ τ|) (𝓝[≠] τ₀) (𝓝 |b|) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).abs
  filter_upwards [h1.eventually_lt h2 hab, self_mem_nhdsWithin] with τ hτ hne
  have hpos : 0 < |τ - τ₀| := abs_pos.2 (sub_ne_zero.2 hne)
  simp only [slope, vsub_eq_sub, hf0, hg0, sub_zero, smul_eq_mul, abs_mul, abs_inv] at hτ
  exact lt_of_mul_lt_mul_left hτ (inv_nonneg.2 hpos.le)

/-- A cusp of a plane curve, a point where the velocity vanishes and the second derivative does
not, has clean windows. -/
theorem exists_isCleanWindow_of_cusp {γ₀ : ℝ → ℝ × ℝ} {τ₀ : ℝ} (h0 : deriv γ₀ τ₀ = 0)
    (h2 : iteratedDeriv 2 γ₀ τ₀ ≠ 0) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → IsCleanWindow (deriv γ₀) τ₀ w := by
  have h2' : deriv (deriv γ₀) τ₀ ≠ 0 := by
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd : HasDerivAt (deriv γ₀) (deriv (deriv γ₀) τ₀) τ₀ :=
    (differentiableAt_of_deriv_ne_zero h2').hasDerivAt
  have hd1 : HasDerivAt (fun τ => (deriv γ₀ τ).1) (deriv (deriv γ₀) τ₀).1 τ₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hd
  have hd2 : HasDerivAt (fun τ => (deriv γ₀ τ).2) (deriv (deriv γ₀) τ₀).2 τ₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hd
  have hz1 : (deriv γ₀ τ₀).1 = 0 := by rw [h0]; rfl
  have hz2 : (deriv γ₀ τ₀).2 = 0 := by rw [h0]; rfl
  rcases lt_trichotomy |(deriv (deriv γ₀) τ₀).1| |(deriv (deriv γ₀) τ₀).2| with hlt | heq | hgt
  · obtain ⟨w₀, hw₀, hwin⟩ := exists_window_of_eventually_nhdsNE
      (eventually_abs_lt_abs_of_hasDerivAt hd1 hd2 hz1 hz2 hlt)
    exact ⟨w₀, hw₀, fun w hw hwle => Or.inr (Or.inl (hwin w hw hwle))⟩
  · have hv1 : (deriv (deriv γ₀) τ₀).1 ≠ 0 := by
      intro h0'
      rw [h0', abs_zero] at heq
      exact h2' (Prod.ext h0' (abs_eq_zero.1 heq.symm))
    have hv2 : (deriv (deriv γ₀) τ₀).2 ≠ 0 := by
      intro h0'
      rw [h0', abs_zero] at heq
      exact h2' (Prod.ext (abs_eq_zero.1 heq) h0')
    have hev : ∀ᶠ τ in 𝓝[≠] τ₀, (deriv γ₀ τ).1 ≠ 0 ∧ (deriv γ₀ τ).2 ≠ 0 :=
      (hd1.eventually_ne hv1).and (hd2.eventually_ne hv2)
    obtain ⟨w₀, hw₀, hwin⟩ := exists_window_of_eventually_nhdsNE hev
    exact ⟨w₀, hw₀, fun w hw hwle => Or.inl (hwin w hw hwle)⟩
  · obtain ⟨w₀, hw₀, hwin⟩ := exists_window_of_eventually_nhdsNE
      (eventually_abs_lt_abs_of_hasDerivAt hd2 hd1 hz2 hz1 hgt)
    exact ⟨w₀, hw₀, fun w hw hwle => Or.inr (Or.inr (hwin w hw hwle))⟩

/-- **Clean crossing of a square.**  Let `γ p` be a family of plane curves, jointly continuous
in the parameter `p` and the time `τ` together with its velocity, and let the velocity of
`γ p₀` have a clean window of half-width `w` round `τ₀`.  For every radius `r` below the
distances of the two ends `γ p₀ (τ₀ ± w)` of the window from the centre `γ p₀ τ₀`, and every `p`
near `p₀`, the times of the window at which `γ p` lies in the closed square of radius `r` round
the centre form an interval `[τm, τp]` round `τ₀`; the curve lies in the open square between
`τm` and `τp` and on the boundary of the square at `τm` and at `τp`.  (The plane `ℝ × ℝ` carries
the sup metric, so that balls are squares.) -/
theorem eventually_exists_clean_crossing {P : Type*} [TopologicalSpace P] {γ : P → ℝ → ℝ × ℝ}
    (hγ : Continuous fun q : P × ℝ => γ q.1 q.2)
    (hγ' : Continuous fun q : P × ℝ => deriv (γ q.1) q.2) {p₀ : P} {τ₀ w : ℝ} (hw : 0 < w)
    (h : IsCleanWindow (deriv (γ p₀)) τ₀ w) {r : ℝ} (hr : 0 < r)
    (hrm : r < dist (γ p₀ (τ₀ - w)) (γ p₀ τ₀)) (hrp : r < dist (γ p₀ (τ₀ + w)) (γ p₀ τ₀)) :
    ∀ᶠ p in 𝓝 p₀, ∃ τm τp, τ₀ - w < τm ∧ τm < τ₀ ∧ τ₀ < τp ∧ τp < τ₀ + w ∧
      (∀ τ ∈ Icc (τ₀ - w) (τ₀ + w), γ p τ ∈ closedBall (γ p₀ τ₀) r ↔ τ ∈ Icc τm τp) ∧
      (∀ τ ∈ Ioo τm τp, γ p τ ∈ ball (γ p₀ τ₀) r) ∧
      γ p τm ∈ sphere (γ p₀ τ₀) r ∧ γ p τp ∈ sphere (γ p₀ τ₀) r := by
  have hsubR : ∀ τ ∈ Ioc τ₀ (τ₀ + w), τ ∈ Icc (τ₀ - w) (τ₀ + w) ∧ τ ≠ τ₀ := fun τ hτ =>
    ⟨⟨by linarith [hτ.1], hτ.2⟩, hτ.1.ne'⟩
  have hsubL : ∀ τ ∈ Ico (τ₀ - w) τ₀, τ ∈ Icc (τ₀ - w) (τ₀ + w) ∧ τ ≠ τ₀ := fun τ hτ =>
    ⟨⟨hτ.1, by linarith [hτ.2]⟩, hτ.2.ne⟩
  have hR := eventually_exists_exit_right hγ hγ' hw (by
    rcases h with h | h | h
    · exact Or.inl fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2
    · exact Or.inr (Or.inl fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2)
    · exact Or.inr (Or.inr fun τ hτ => h τ (hsubR τ hτ).1 (hsubR τ hτ).2)) hr hrp
  have hL := eventually_exists_exit_left hγ hγ' hw (by
    rcases h with h | h | h
    · exact Or.inl fun τ hτ => h τ (hsubL τ hτ).1 (hsubL τ hτ).2
    · exact Or.inr (Or.inl fun τ hτ => h τ (hsubL τ hτ).1 (hsubL τ hτ).2)
    · exact Or.inr (Or.inr fun τ hτ => h τ (hsubL τ hτ).1 (hsubL τ hτ).2)) hr hrm
  filter_upwards [hR, hL] with p ⟨τp, hp1, hp2, hp3, hp4, hp5⟩ ⟨τm, hm1, hm2, hm3, hm4, hm5⟩
  refine ⟨τm, τp, hm1, hm2, hp1, hp2, ?_, ?_, mem_sphere.2 hm5, mem_sphere.2 hp5⟩
  · intro τ hτ
    rw [mem_closedBall, mem_Icc]
    rcases le_total τ τ₀ with hle | hle
    · rw [hm3 τ ⟨hτ.1, hle⟩]
      exact ⟨fun h' => ⟨h', by linarith⟩, fun h' => h'.1⟩
    · rw [hp3 τ ⟨hle, hτ.2⟩]
      exact ⟨fun h' => ⟨by linarith, h'⟩, fun h' => h'.2⟩
  · intro τ hτ
    rw [mem_ball]
    rcases le_or_gt τ₀ τ with hle | hlt
    · exact hp4 τ ⟨hle, hτ.2⟩
    · exact hm4 τ ⟨hτ.1, hlt.le⟩

end Reidemeister.Smooth

namespace TangleB

open Reidemeister.Smooth

variable {a c : ℕ}

/-- In the plane `ℝ × ℝ` with the sup metric, the closed square of radius `r` round `x₀` is a
closed coordinate rectangle. -/
theorem rect_sub_add_eq_closedBall (x₀ : ℝ × ℝ) (r : ℝ) :
    rect (x₀ - (r, r)) (x₀ + (r, r)) = closedBall x₀ r := by
  obtain ⟨x, z⟩ := x₀
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  rfl

/-- In the plane `ℝ × ℝ` with the sup metric, the open square of radius `r` round `x₀` is an
open coordinate rectangle. -/
theorem openRect_sub_add_eq_ball (x₀ : ℝ × ℝ) (r : ℝ) :
    openRect (x₀ - (r, r)) (x₀ + (r, r)) = ball x₀ r := by
  obtain ⟨x, z⟩ := x₀
  rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  rfl

/-- The members of a smooth family of tangles at times near `e` are uniformly close to the member
at time `e`, parameter by parameter. -/
theorem eventually_forall_dist_familyCurve_lt {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (e : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 e, ∀ k τ, τ ∈ familyDomain k →
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
  have hunit : ∀ k, ∀ᶠ u in 𝓝 e, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve F k u τ) (familyCurve F k e τ) < ε := by
    intro k
    have hc : Continuous fun q : ℝ × ℝ => dist (familyCurve F k q.1 q.2) (familyCurve F k e q.2) :=
      (hF.contDiff_familyCurve k).continuous.dist
        ((hF.contDiff_familyCurve k).continuous.comp (continuous_const.prodMk continuous_snd))
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [eventually_all.2 hunit] with u hu k τ hτ
  cases k with
  | inl i => exact hu (Sum.inl i) τ hτ
  | inr j =>
    have h1 := hu (Sum.inr j) (Int.fract τ) ⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩
    have h2 : ∀ v, familyCurve F (Sum.inr j) v τ = familyCurve F (Sum.inr j) v (Int.fract τ) := by
      intro v
      conv_lhs => rw [← Int.fract_add_floor τ]
      exact familyCurve_inr_add_int F j v _ _
    rwa [h2 u, h2 e]

/-- **Localisation at a point of the plane, for the members of a family.**  If the points of the
member `F e` over the point `x₀` of the plane are exactly the points of parameters `τ b` on the
components `k b`, then for all times `u` near `e` the parameters at which `F u` lies over a small
square round `x₀` lie in the windows of half-width `w` round the `τ b`, up to an integer shift
on closed curves. -/
theorem exists_radius_forall_familyCurve_near {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    {e : ℝ} {x₀ : ℝ × ℝ} {ι : Type*} (k : ι → Fin a ⊕ Fin c) (τ : ι → ℝ)
    (hτ : ∀ b, τ b ∈ familyDomain (k b))
    (hexact : ∀ k' τ', τ' ∈ familyDomain k' → projCurve F k' e τ' = x₀ →
      ∃ b, familyCurve F k' e τ' = familyCurve F (k b) e (τ b))
    {w : ℝ} (hw : 0 < w) :
    ∃ r > 0, ∃ δ > 0, ∀ u, |u - e| < δ → ∀ k' τ', τ' ∈ familyDomain k' →
      projCurve F k' u τ' ∈ closedBall x₀ r →
      ∃ b, k' = k b ∧ ∃ m : ℤ, |τ' - m - τ b| < w ∧ ∀ i, k' = Sum.inl i → m = 0 := by
  obtain ⟨r₁, hr₁, H⟩ := exists_pos_forall_mem_closedBall_imp hF e k τ
    (fun k' τ' hτ' hx => by
      obtain ⟨b, hb⟩ := hexact k' τ' hτ' hx
      obtain ⟨hk, m, hm, hτm⟩ := familyCurve_eq_imp F e hτ' (hτ b) hb
      exact ⟨b, hk, m, hm, hτm⟩) hw
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_forall_dist_familyCurve_lt hF e (half_pos hr₁))
  refine ⟨r₁ / 2, half_pos hr₁, δ, hδ, fun u hu k' τ' hτ' hmem => ?_⟩
  have h1 := hball (y := u) (by rwa [Real.dist_eq]) k' τ' hτ'
  have hproj : dist (projCurve F k' e τ') (projCurve F k' u τ') ≤
      dist (familyCurve F k' e τ') (familyCurve F k' u τ') := by
    simp only [projCurve, proj, Prod.dist_eq]
    exact max_le_max le_rfl (le_max_right _ _)
  have h2 : dist (projCurve F k' e τ') x₀ ≤ r₁ := by
    have h3 := dist_triangle (projCurve F k' e τ') (projCurve F k' u τ') x₀
    have h4 := mem_closedBall.1 hmem
    rw [dist_comm] at h1
    linarith
  obtain ⟨b, hk, m, hm, hlt⟩ := H k' τ' hτ' (mem_closedBall.2 h2)
  exact ⟨b, hk, m, hlt, fun i hi => hm (by rw [hi]; rfl)⟩

/-- The time of a hybrid at a parameter lies within `δ` of `e` when both times of the pair do
and the cut-off function takes its values in `[0, 1]`. -/
theorem abs_hybridTime_sub_lt (F : ℝ → TangleB a c) (e : ℝ) {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (k : Fin a ⊕ Fin c) {p : ℝ × ℝ} {δ : ℝ}
    (hp1 : |p.1 - e| < δ) (hp2 : |p.2 - e| < δ) (τ : ℝ) :
    |hybridTime F e χ k p τ - e| < δ := by
  obtain ⟨h0, h1⟩ := hχ (projCurve F k e τ)
  rw [abs_lt] at hp1 hp2 ⊢
  have key : ∀ A B : ℝ, A < δ → B < δ →
      (1 - χ (projCurve F k e τ)) * A + χ (projCurve F k e τ) * B < δ := by
    intro A B hA hB
    have hA' : (1 - χ (projCurve F k e τ)) * A ≤ (1 - χ (projCurve F k e τ)) * δ :=
      mul_le_mul_of_nonneg_left hA.le (by linarith)
    rcases h0.eq_or_lt with hz | hpos
    · rw [← hz] at hA' ⊢
      linarith
    · have hB' : χ (projCurve F k e τ) * B < χ (projCurve F k e τ) * δ :=
        mul_lt_mul_of_pos_left hB hpos
      linarith
  have e1 : hybridTime F e χ k p τ - e =
      (1 - χ (projCurve F k e τ)) * (p.1 - e) + χ (projCurve F k e τ) * (p.2 - e) := by
    rw [hybridTime]
    ring
  constructor
  · have := key (-(p.1 - e)) (-(p.2 - e)) (by linarith [hp1.1]) (by linarith [hp2.1])
    rw [e1]
    linarith
  · rw [e1]
    exact key _ _ hp1.2 hp2.2

/-- A hybrid curve takes the same value at parameters that differ by an integer, the integer
being zero on arcs. -/
theorem hybridCurve_sub_int (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (κ : Fin a ⊕ Fin c)
    (p : ℝ × ℝ) (t : ℝ) (m : ℤ) (hm : ∀ i, κ = Sum.inl i → m = 0) :
    hybridCurve F e χ κ p (t - m) = hybridCurve F e χ κ p t := by
  rcases κ with i | j
  · rw [hm i rfl]
    simp
  · have h := hybridCurve_inr_add_int F e χ j p (t - m) m
    rw [sub_add_cancel] at h
    exact h.symm

end TangleB
