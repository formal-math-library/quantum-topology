/-
Shadows of cores with kinks in the windows of a family of bands.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Window
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Knot.StandardCurves

/-!
# Shadows of kinked cores

Let `win` be a system of windows of a family of bands `b` in a three-manifold fibred over a
surface, and let the curves `c'` be the cores of `b` with a kink in every window: in the chart of
the window `w` the core is `t ↦ (kinkX t, h w * bump t, t)`, with a sign `h w = ±1`, and away
from the windows `c'` is the core of `b`.  This file describes the shadows of the curves `c'`:
a parameter lies in a window or is far from all windows; in a window the shadow is the plane
kink, read in the chart of the window; near a parameter far from the windows the curve is the
core of `b`; shadows of points of different windows, or of a point of a window and a point far
from the windows, are different; and two points of one window have the same shadow only at the
two parameters of the double point of the kink.

## Main definitions

* `Skein.FramedKink.InWindow win w j u t`: the parameter `u` of the `j`-th curve lies in the
  window `w`, at the coordinate `t` of the window.
* `Skein.FramedKink.Far win j u`: the parameter `u` of the `j`-th curve is far from all windows.
* `Skein.FramedKink.IsKinked b win h c'`: the curves `c'` are the cores of `b` with kinks of
  signs `h w` in the windows.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedKink

open Fibred

/-- The first coordinate of the kink is at most the parameter in absolute value. -/
theorem abs_kinkX_le (t : ℝ) : |kinkX t| ≤ |t| := by
  have h1 : kinkX t = t * (1 - 2 * bump t) := by
    unfold kinkX
    ring
  rw [h1, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg t) ?_
  rw [abs_le]
  constructor <;> linarith [bump_nonneg t, bump_le_one t]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {b : Fin n → ℝ × ℝ → M} {W : Type*}
  {win : W → Window n M F} {h : W → ℤ} {c' : Fin n → ℝ → M} {w w' : W} {i j : Fin n}
  {u v t t' : ℝ}

/-- The parameter `u` of the `j`-th curve lies in the window `w`, at the coordinate `t` of the
window: the window lies in the `j`-th curve, `|t| < 2`, and `u` is the parameter
`mid + scale * t` of the window up to a multiple of the period `2π`. -/
def InWindow (win : W → Window n M F) (w : W) (j : Fin n) (u t : ℝ) : Prop :=
  (win w).comp = j ∧ |t| < 2 ∧ ∃ m : ℤ, u = (win w).mid + (win w).scale * t + m * (2 * Real.pi)

/-- The parameter `u` of the `j`-th curve is far from all windows: read in the coordinate of any
window of the `j`-th curve, and up to multiples of the period, it is at least `2` in absolute
value. -/
def Far (win : W → Window n M F) (j : Fin n) (u : ℝ) : Prop :=
  ∀ w, (win w).comp = j → ∀ m : ℤ, 2 ≤ |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale|

/-- The curves `c'` are the cores of the family of bands `b` with kinks of signs `h w` in the
windows `win w`: they have period `2π`; the signs are `±1`; in the chart of a window the curve
is the kinked line `t ↦ (kinkX t, h w * bump t, t)`; and at the parameters which, read in the
coordinate of any window of their curve, are at least `1` in absolute value, they are the cores
of `b`. -/
structure IsKinked (b : Fin n → ℝ × ℝ → M) (win : W → Window n M F) (h : W → ℤ)
    (c' : Fin n → ℝ → M) : Prop where
  /-- The curves have period `2π`. -/
  periodic : ∀ i, Function.Periodic (c' i) (2 * Real.pi)
  /-- The signs of the kinks are `1` or `-1`. -/
  sign : ∀ w, h w = 1 ∨ h w = -1
  /-- In the chart of a window the curve is the kinked line. -/
  inside : ∀ w t, |t| < 2 → c' (win w).comp ((win w).mid + (win w).scale * t) =
    (win w).chart !₂[kinkX t, h w * bump t, t]
  /-- Away from the kinks the curves are the cores of the bands. -/
  outside : ∀ j u, (∀ w, (win w).comp = j → ∀ m : ℤ,
    1 ≤ |(u - (win w).mid - m * (2 * Real.pi)) / (win w).scale|) → c' j u = b j (u, 0)

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Two parameters at the same coordinate of one window are the same parameter of the same
curve, up to a multiple of the period. -/
theorem InWindow.sameParam (hI : InWindow win w i u t) (hI' : InWindow win w j v t) :
    Diagram.SameParam i j u v := by
  obtain ⟨hi, -, m, rfl⟩ := hI
  obtain ⟨hj, -, m', rfl⟩ := hI'
  exact ⟨hi.symm.trans hj, m - m', by push_cast; ring⟩

/-- Every parameter of a curve lies in a window or is far from all windows. -/
theorem inWindow_or_far (hw : IsWindowSystem o p b win) (j : Fin n) (u : ℝ) :
    (∃ w t, InWindow win w j u t) ∨ Far win j u := by
  by_cases hF : Far win j u
  · exact Or.inr hF
  · left
    unfold Far at hF
    push Not at hF
    obtain ⟨w, hwj, m, hm⟩ := hF
    have ha := (hw.scale_pos w).ne'
    refine ⟨w, (u - (win w).mid - m * (2 * Real.pi)) / (win w).scale, hwj, hm, m, ?_⟩
    field_simp
    ring

namespace IsKinked

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The real number `h w` has absolute value `1`. -/
theorem abs_sign (hk : IsKinked b win h c') (w : W) : |(h w : ℝ)| = 1 := by
  rcases hk.sign w with h1 | h1 <;> simp [h1]

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The real number `h w` is not zero. -/
theorem sign_ne_zero (hk : IsKinked b win h c') (w : W) : (h w : ℝ) ≠ 0 := by
  rcases hk.sign w with h1 | h1 <;> simp [h1]

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- At a parameter of a window the curve is the point of the kinked line in the chart of the
window. -/
theorem apply_eq (hk : IsKinked b win h c') (hI : InWindow win w j u t) :
    c' j u = (win w).chart !₂[kinkX t, h w * bump t, t] := by
  obtain ⟨rfl, ht, m, rfl⟩ := hI
  rw [(hk.periodic _).int_mul m]
  exact hk.inside w t ht

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- At a parameter far from all windows the curve is the core of the band. -/
theorem apply_eq_of_far (hk : IsKinked b win h c') (hF : Far win j u) : c' j u = b j (u, 0) :=
  hk.outside j u fun w hwj m => le_trans (by norm_num) (hF w hwj m)

/-- The first coordinate of the point of the kinked line is less than `2` in absolute value. -/
theorem abs_kink_zero_lt (ht : |t| < 2) (x z : ℝ) :
    |(!₂[kinkX t, x, z] : EuclideanSpace ℝ (Fin 3)) 0| < 2 := by
  simpa using lt_of_le_of_lt (abs_kinkX_le t) ht

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The second coordinate of the point of the kinked line is less than `2` in absolute value. -/
theorem abs_kink_one_lt (hk : IsKinked b win h c') (w : W) (t x z : ℝ) :
    |(!₂[x, h w * bump t, z] : EuclideanSpace ℝ (Fin 3)) 1| < 2 := by
  have h1 : |(h w : ℝ) * bump t| ≤ 1 := by
    rw [abs_mul, hk.abs_sign w, one_mul, abs_of_nonneg (bump_nonneg t)]
    exact bump_le_one t
  simpa using lt_of_le_of_lt h1 (by norm_num : (1 : ℝ) < 2)

/-- The shadow of the curve at a parameter of a window, read in the chart of the window, is the
point of the plane kink. -/
theorem base_proj_eq (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w j u t) :
    (win w).base (p (c' j u)) = !₂[kinkX t, h w * bump t] := by
  rw [hk.apply_eq hI, (hw.isFibreChart w).chart_proj]
  ext k
  fin_cases k <;> simp

/-- The shadow of the curve at a parameter of a window lies in the domain of the chart of the
window. -/
theorem proj_mem_source (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w j u t) : p (c' j u) ∈ (win w).base.source := by
  rw [hk.apply_eq hI]
  exact (hw.isFibreChart w).proj_mem_source _

/-- Near a parameter far from all windows the curve is the core of the band. -/
theorem eventually_eq_of_far [Finite W] (hk : IsKinked b win h c')
    (hw : IsWindowSystem o p b win) (hF : Far win j u) :
    ∀ᶠ v in 𝓝 u, c' j v = b j (v, 0) := by
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w, δ ≤ (win w).scale := by
    rcases isEmpty_or_nonempty W with hW | hW
    · exact ⟨1, one_pos, fun w => (IsEmpty.false w).elim⟩
    · obtain ⟨w₀, hw₀⟩ := Finite.exists_min fun w => (win w).scale
      exact ⟨(win w₀).scale, hw.scale_pos w₀, hw₀⟩
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  refine hk.outside j v fun w hwj m => ?_
  have ha := hw.scale_pos w
  have h1 := hF w hwj m
  have h2 : |(v - u) / (win w).scale| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    rw [Metric.mem_ball, Real.dist_eq] at hv
    exact hv.le.trans (hδle w)
  have h3 : (u - (win w).mid - m * (2 * Real.pi)) / (win w).scale =
      (v - (win w).mid - m * (2 * Real.pi)) / (win w).scale - (v - u) / (win w).scale := by
    field_simp
    ring
  rw [h3] at h1
  have h4 := abs_sub ((v - (win w).mid - m * (2 * Real.pi)) / (win w).scale)
    ((v - u) / (win w).scale)
  linarith

/-- The shadows of the curves at a parameter of a window and at a parameter far from all windows
are different. -/
theorem proj_ne_of_far (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w i u t) (hF : Far win j v) : p (c' i u) ≠ p (c' j v) := by
  intro heq
  rw [hk.apply_eq hI, hk.apply_eq_of_far hF] at heq
  obtain ⟨hj, m, hm⟩ := hw.column w j v _ (abs_kink_zero_lt hI.2.1 _ _)
    (hk.abs_kink_one_lt w t _ _) heq.symm
  have ha := hw.scale_pos w
  have h1 := hF w hj.symm m
  rw [abs_div, abs_of_pos ha, le_div_iff₀ ha] at h1
  linarith

/-- Two parameters of windows at which the curves have the same shadow lie in the same window,
and their coordinates in the window are equal, or opposite with the value `1 / 2` of the bump:
the two parameters of the double point of the kink. -/
theorem eq_of_proj_eq (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w i u t) (hI' : InWindow win w' j v t') (heq : p (c' i u) = p (c' j v)) :
    w = w' ∧ (t = t' ∨ (t' = -t ∧ bump t = 1 / 2)) := by
  by_cases hww : w = w'
  · subst hww
    refine ⟨rfl, ?_⟩
    have h1 := hk.base_proj_eq hw hI
    rw [heq, hk.base_proj_eq hw hI'] at h1
    have hx : kinkX t = kinkX t' := by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h1
      simpa using this.symm
    have hy : (h w : ℝ) * bump t = h w * bump t' := by
      have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h1
      simpa using this.symm
    exact eq_or_eq_neg_of_kinkX_eq hx (mul_left_cancel₀ (hk.sign_ne_zero w) hy)
  · exfalso
    rw [hk.apply_eq hI, hk.apply_eq hI'] at heq
    exact hw.disjoint w w' hww _ _ (abs_kink_zero_lt hI.2.1 _ _) (hk.abs_kink_one_lt w t _ _)
      (abs_kink_zero_lt hI'.2.1 _ _) (hk.abs_kink_one_lt w' t' _ _) heq

/-- The velocity of the shadow of the curve at a parameter of a window, read in the chart of the
window: the velocity of the plane kink, divided by the scale of the window. -/
theorem hasDerivAt_base_proj (hk : IsKinked b win h c') (hw : IsWindowSystem o p b win)
    (hI : InWindow win w j u t) :
    HasDerivAt (fun v => (win w).base (p (c' j v)))
      ((win w).scale⁻¹ •
        (!₂[deriv kinkX t, h w * deriv bump t] : EuclideanSpace ℝ (Fin 2))) u := by
  obtain ⟨hj, ht, m, hu⟩ := hI
  have ha := (hw.scale_pos w).ne'
  set τ : ℝ → ℝ := fun v => (v - (win w).mid - m * (2 * Real.pi)) / (win w).scale with hτ
  have hτu : τ u = t := by
    rw [hτ, hu]
    field_simp
    ring
  have hτd : HasDerivAt τ ((win w).scale⁻¹) u := by
    have h1 : HasDerivAt (fun v : ℝ => v - (win w).mid - m * (2 * Real.pi)) 1 u :=
      ((hasDerivAt_id u).sub_const _).sub_const _
    have h2 := h1.div_const (win w).scale
    rwa [one_div] at h2
  have hev : (fun v => (win w).base (p (c' j v))) =ᶠ[𝓝 u]
      fun v => (!₂[kinkX (τ v), h w * bump (τ v)] : EuclideanSpace ℝ (Fin 2)) := by
    have hopen : ∀ᶠ v in 𝓝 u, |τ v| < 2 := by
      have hc : ContinuousAt (fun v => |τ v|) u := hτd.continuousAt.abs
      exact hc.eventually_lt continuousAt_const (by rw [hτu]; exact ht)
    filter_upwards [hopen] with v hv
    refine hk.base_proj_eq hw ⟨hj, hv, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hX : HasDerivAt (fun v => kinkX (τ v)) (deriv kinkX t * (win w).scale⁻¹) u := by
    have h1 : HasDerivAt kinkX (deriv kinkX t) (τ u) := by
      rw [hτu]
      exact (contDiff_kinkX.differentiable (by simp) t).hasDerivAt
    exact h1.comp u hτd
  have hY : HasDerivAt (fun v => (h w : ℝ) * bump (τ v))
      ((h w : ℝ) * (deriv bump t * (win w).scale⁻¹)) u := by
    have h1 : HasDerivAt bump (deriv bump t) (τ u) := by
      rw [hτu]
      exact (differentiable_bump t).hasDerivAt
    exact (h1.comp u hτd).const_mul _
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · simpa [mul_comm] using hX
  · simpa [mul_comm, mul_assoc, mul_left_comm] using hY

end IsKinked

end Skein.FramedKink
