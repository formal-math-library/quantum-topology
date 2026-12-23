/-
The U-turn move, the new arc: the centre of the fan coordinates.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The new arc of a U-turn: the centre of the fan coordinates

A point `(u, h)` of the plane below the height `R` lies on exactly one segment from a point
`(Θ, 0)` of the axis to the centre `(u₀, R)`; the position `Θ = (R u - h u₀) / (R - h)` of its
foot is the first *fan coordinate* of the point.  A curve which ends on the axis transversally,
on the left of `u₀` coming down or on the right of `u₀` going up, has increasing fan coordinate
near its end as soon as the centre is close enough to the axis.  This file proves this.

## Main statements

* `Surface.UTurnArc.sub_mul_derivWithin_nonneg`: the sign of the derivative of a nonnegative
  function at a zero.
* `Surface.UTurnArc.exists_fan_strand`: near the end of the curve the fan coordinate is smooth
  with positive derivative, the height stays below the centre and is monotone.
-/

open Set
open scoped ContDiff Topology

namespace Surface.UTurnArc

/-- At a point `e` of an interval on which a function is nonnegative and where it vanishes, the
derivative within the interval, times the displacement to any other point of the interval, is
nonnegative. -/
theorem sub_mul_derivWithin_nonneg {h : ℝ → ℝ} {a b e x : ℝ} (he : e ∈ Icc a b)
    (hx : x ∈ Icc a b) (h0 : h e = 0) (hp : ∀ t ∈ Icc a b, 0 ≤ h t) :
    0 ≤ (x - e) * derivWithin h (Icc a b) e := by
  have hmin : IsLocalMinOn h (Icc a b) e :=
    eventually_nhdsWithin_of_forall fun t ht => by simpa [h0] using hp t ht
  have hy : x - e ∈ posTangentConeAt (Icc a b) e :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset he hx)
  have := hmin.fderivWithin_nonneg hy
  have h1 : (fderivWithin ℝ h (Icc a b) e) (x - e) = (x - e) * derivWithin h (Icc a b) e := by
    rw [← fderivWithin_derivWithin, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rwa [h1] at this

/-- The coordinate `Θ = (R u - h u₀) / (R - h)` of a curve `(u, h)` seen from the centre
`(u₀, R)`: near a point `e` of the interval where `h` vanishes and the derivative of `h` times
`u e - u₀` is positive, it has positive derivative, as soon as the height `R` of the centre is
small; the derivative of `h` keeps its sign there. -/
theorem exists_radius {a b e : ℝ} (hab : a < b) (he : e ∈ Icc a b) {u h : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) (hh : ContDiffOn ℝ ∞ h (Icc a b)) (h0 : h e = 0) {u₀ : ℝ}
    (hpos : 0 < derivWithin h (Icc a b) e * (u e - u₀)) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → ∃ r > 0, ∀ t ∈ Icc a b, |t - e| < r →
      h t < R ∧ (t ∈ Ioo a b →
        0 < deriv (fun s => (R * u s - h s * u₀) / (R - h s)) t ∧
        0 < deriv h t * (u e - u₀)) := by
  set D := Icc a b with hD
  set c := derivWithin h D e * (u e - u₀) with hc
  refine ⟨c / (2 * (|derivWithin u D e| + 1)), by positivity, fun R hR hRle => ?_⟩
  -- the sign function
  set G : ℝ → ℝ := fun t => (R - h t) * derivWithin u D t + derivWithin h D t * (u t - u₀) with hG
  have hh' : ContinuousOn (derivWithin h D) D :=
    hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hGc : ContinuousOn G D :=
    ((continuousOn_const.sub hh.continuousOn).mul
      (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp))).add
      (hh'.mul (hu.continuousOn.sub continuousOn_const))
  have hGe : 0 < G e := by
    have h1 : R * |derivWithin u D e| ≤ c / 2 := by
      have h2 : R * (2 * (|derivWithin u D e| + 1)) ≤ c := by
        rwa [le_div_iff₀ (by positivity)] at hRle
      nlinarith [abs_nonneg (derivWithin u D e)]
    have h3 : -(R * |derivWithin u D e|) ≤ R * derivWithin u D e := by
      have := neg_abs_le (derivWithin u D e)
      nlinarith
    simp only [hG, h0, sub_zero]
    linarith
  -- near `e` the sign function is positive and the height is below `R`
  have hev : ∀ᶠ t in 𝓝[D] e, (0 < G t ∧ h t < R) ∧ 0 < derivWithin h D t * (u e - u₀) :=
    (((hGc e he).eventually (lt_mem_nhds hGe)).and
      ((hh.continuousOn e he).eventually (gt_mem_nhds (by rw [h0]; exact hR)))).and
      (((hh' e he).mul continuousWithinAt_const).eventually (lt_mem_nhds hpos))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have hmem := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩
  refine ⟨hmem.1.2, fun hI => ?_⟩
  have hnh : D ∈ 𝓝 t := Icc_mem_nhds hI.1 hI.2
  have hud : HasDerivAt u (derivWithin u D t) t :=
    ((hu.differentiableOn (by simp) t ht).hasDerivWithinAt).hasDerivAt hnh
  have hhd : HasDerivAt h (derivWithin h D t) t :=
    ((hh.differentiableOn (by simp) t ht).hasDerivWithinAt).hasDerivAt hnh
  have hne : R - h t ≠ 0 := (sub_pos.2 hmem.1.2).ne'
  have hd : HasDerivAt (fun s => (R * u s - h s * u₀) / (R - h s))
      (((R * derivWithin u D t - derivWithin h D t * u₀) * (R - h t) -
        (R * u t - h t * u₀) * (-derivWithin h D t)) / (R - h t) ^ 2) t :=
    ((hud.const_mul R).sub (hhd.mul_const u₀)).div (hhd.const_sub R) hne
  rw [hd.deriv, hhd.deriv]
  have hnum : (R * derivWithin u D t - derivWithin h D t * u₀) * (R - h t) -
      (R * u t - h t * u₀) * (-derivWithin h D t) = R * G t := by
    simp only [hG]; ring
  rw [hnum]
  exact ⟨div_pos (mul_pos hR hmem.1.1) (by positivity), hmem.2⟩

/-- The coordinate `Θ = (R u - h u₀) / (R - h)` on a subinterval close to `e`: it is smooth,
the height stays below `R`, the derivative of `Θ` is positive and the derivative of `h` keeps
its sign. -/
theorem exists_fan_strand {a b e : ℝ} (hab : a < b) (he : e ∈ Icc a b) {u h : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) (hh : ContDiffOn ℝ ∞ h (Icc a b)) (h0 : h e = 0) {u₀ : ℝ}
    (hpos : 0 < derivWithin h (Icc a b) e * (u e - u₀)) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → ∃ r > 0, ∀ a' b', a ≤ a' → b' ≤ b → e - r < a' →
      b' < e + r →
      ContDiffOn ℝ ∞ (fun s => (R * u s - h s * u₀) / (R - h s)) (Icc a' b') ∧
      (∀ t ∈ Icc a' b', h t < R) ∧
      (∀ t ∈ Ioo a' b', 0 < deriv (fun s => (R * u s - h s * u₀) / (R - h s)) t) ∧
      ∀ t ∈ Ioo a' b', 0 < deriv h t * (u e - u₀) := by
  obtain ⟨R₀, hR₀, H⟩ := exists_radius hab he hu hh h0 hpos
  refine ⟨R₀, hR₀, fun R hR hRle => ?_⟩
  obtain ⟨r, hr, H⟩ := H R hR hRle
  refine ⟨r, hr, fun a' b' ha' hb' har hbr => ?_⟩
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
  have hnear : ∀ t ∈ Icc a' b', |t - e| < r := fun t ht => by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hlt : ∀ t ∈ Icc a' b', h t < R := fun t ht => (H t (hsub ht) (hnear t ht)).1
  refine ⟨?_, hlt, fun t ht => ?_, fun t ht => ?_⟩
  · exact (((contDiffOn_const.mul (hu.mono hsub)).sub ((hh.mono hsub).mul contDiffOn_const)).div
      (contDiffOn_const.sub (hh.mono hsub)) fun t ht => (sub_pos.2 (hlt t ht)).ne')
  · have ht' := Ioo_subset_Icc_self ht
    exact ((H t (hsub ht') (hnear t ht')).2 ⟨lt_of_le_of_lt ha' ht.1, lt_of_lt_of_le ht.2 hb'⟩).1
  · have ht' := Ioo_subset_Icc_self ht
    exact ((H t (hsub ht') (hnear t ht')).2 ⟨lt_of_le_of_lt ha' ht.1, lt_of_lt_of_le ht.2 hb'⟩).2

/-- A continuous positive function on a compact interval is bounded below by a positive
constant. -/
theorem exists_pos_forall_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 < f s) :
    ∃ m > 0, ∀ s ∈ Icc a b, m ≤ f s := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact ⟨f s₀, hpos s₀ hs₀, fun s hs => hmin hs⟩

end Surface.UTurnArc
