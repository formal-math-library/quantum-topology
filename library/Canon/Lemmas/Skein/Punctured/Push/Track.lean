/-
The closed curve with given coordinates along two curves which cross once.
-/
import Canon.Lemmas.Skein.Punctured.Push.Basic
import Canon.Lemmas.Skein.Punctured.Push.Assemble
import Canon.Lemmas.Skein.Punctured.WallParams

/-!
# The closed curve with given coordinates along two curves which cross once

In the window and the tubes of two lifted curves `c₁`, `c₂` which cross once, coordinates
`(S, Y)` satisfying `Skein.Punctured.IsTrack` describe a lifted simple closed curve which
advances by `w₁ + w₂` or `w₁ - w₂` and meets each of `c₁`, `c₂` in one point, with independent
velocities.

## Main results

* `Skein.Punctured.IsPushSetup.eq_of_window_sub_tube₁`,
  `Skein.Punctured.IsPushSetup.eq_of_window_sub_tube₂`,
  `Skein.Punctured.IsPushSetup.eq_of_window_sub_window`: a point of the window which stays near
  one of the two curves has only one pair of coordinates in the window and in each tube.
* `Skein.Punctured.IsPushSetup.exists_isPLoop_of_isTrack`: the closed curve of a track.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

variable {c₁ c₂ ν₁ ν₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} {e : ℝ × ℝ} {f : ℝ → ℝ} {δ ρ : ℝ}

namespace IsPushSetup

/-- The first field is invariant under the integer translations of the parameter. -/
theorem field₁_add_intCast (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) (s : ℝ) (k : ℤ) :
    ν₁ (s + k) = ν₁ s := by
  have h := (show Function.Periodic ν₁ 1 from hS.periodic₁).int_mul k s
  rwa [mul_one] at h

/-- Two integers with two reals of absolute value less than `δ < 1/4` at the same distance are
equal. -/
theorem eq_of_abs_lt (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s s' : ℝ} {k : ℤ}
    (hs : |s| < δ) (hs' : |s'| < δ) (h : s' = s + k) : k = 0 := by
  have h1 : |(k : ℝ)| < 1 := by
    have e1 : (k : ℝ) = s' - s := by linarith
    rw [e1]
    have := abs_sub s' s
    have := hS.δ_lt
    linarith [abs_sub_le s' 0 s, sub_zero s', zero_sub s, abs_neg s]
  have h2 : |k| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

/-- A point of the window near one of the two curves, translated by a lattice vector, lies in
the tube of the first curve only at its own parameter, up to an integer, and at its own
height. -/
theorem eq_of_window_sub_tube₁ (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s y s₁ y₁ : ℝ}
    (hs : |s| < δ) (hy : |y| < ρ ∨ |y - f s| < ρ) (hy₁ : |y₁| < ρ) {m : ℝ × ℝ}
    (hm : m ∈ lattice) (h : c₁ s + y • e + m - (c₁ s₁ + y₁ • ν₁ s₁) ∈ lattice) :
    y₁ = y ∧ ∃ k : ℤ, s₁ = s + k := by
  have hδ := hS.δ_pos
  have hs2 : |s| < 2 * δ := by linarith
  have h' : c₁ s + y • e - (c₁ s₁ + y₁ • ν₁ s₁) ∈ lattice := by
    have e1 : c₁ s + y • e - (c₁ s₁ + y₁ • ν₁ s₁) =
        c₁ s + y • e + m - (c₁ s₁ + y₁ • ν₁ s₁) - m := by abel
    rw [e1]
    exact sub_mem h hm
  rcases hy with hy | hy
  · have h2 := hS.inj₁ s s₁ y y₁ hy hy₁ (by rwa [hS.field₁ s hs2])
    exact ⟨h2.1.symm, h2.2⟩
  · have e1 : c₁ s + y • e = c₂ s + (y - f s) • ν₂ s := by
      rw [hS.window s hs2, hS.field₂ s hs2, sub_smul]
      abel
    rw [e1] at h'
    have h3 : c₁ s₁ + y₁ • ν₁ s₁ - (c₂ s + (y - f s) • ν₂ s) ∈ lattice := by
      rw [← neg_sub]
      exact neg_mem h'
    obtain ⟨k, l, hk, hl, hyy⟩ := hS.inj₁₂ s₁ s y₁ (y - f s) hy₁ hy h3
    have hl0 : l = 0 := by
      refine hS.eq_of_abs_lt (s := s₁ - k) (s' := s) hk hs ?_
      linarith
    rw [hl0, Int.cast_zero, sub_zero] at hl
    refine ⟨?_, k, by linarith⟩
    rw [hyy, ← hl]
    ring

/-- A point of the window near one of the two curves, translated by a lattice vector, lies in
the tube of the second curve only at its own parameter, up to an integer, and at its own height
above the second curve. -/
theorem eq_of_window_sub_tube₂ (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s y t y₂ : ℝ}
    (hs : |s| < δ) (hy : |y| < ρ ∨ |y - f s| < ρ) (hy₂ : |y₂| < ρ) {m : ℝ × ℝ}
    (hm : m ∈ lattice) (h : c₁ s + y • e + m - (c₂ t + y₂ • ν₂ t) ∈ lattice) :
    y = f s + y₂ ∧ ∃ l : ℤ, t = s + l := by
  have hδ := hS.δ_pos
  have hs2 : |s| < 2 * δ := by linarith
  have h' : c₁ s + y • e - (c₂ t + y₂ • ν₂ t) ∈ lattice := by
    have e1 : c₁ s + y • e - (c₂ t + y₂ • ν₂ t) =
        c₁ s + y • e + m - (c₂ t + y₂ • ν₂ t) - m := by abel
    rw [e1]
    exact sub_mem h hm
  rcases hy with hy | hy
  · obtain ⟨k, l, hk, hl, hyy⟩ := hS.inj₁₂ s t y y₂ hy hy₂ (by rwa [hS.field₁ s hs2])
    have hk0 : k = 0 := by
      refine hS.eq_of_abs_lt (s := s - k) (s' := s) hk hs ?_
      linarith
    rw [hk0, Int.cast_zero, sub_zero] at hl hyy
    exact ⟨hyy, l, by linarith⟩
  · have e1 : c₁ s + y • e = c₂ s + (y - f s) • ν₂ s := by
      rw [hS.window s hs2, hS.field₂ s hs2, sub_smul]
      abel
    rw [e1] at h'
    obtain ⟨h1, k, hk⟩ := hS.inj₂ s t (y - f s) y₂ hy hy₂ h'
    exact ⟨by linarith, k, hk⟩

/-- Two points of the window near one of the two curves which differ by a lattice vector have
the same coordinates. -/
theorem eq_of_window_sub_window (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s y s' y' : ℝ}
    (hs : |s| < δ) (hy : |y| < ρ ∨ |y - f s| < ρ) (hs' : |s'| < δ)
    (hy' : |y'| < ρ ∨ |y' - f s'| < ρ) {m : ℝ × ℝ} (hm : m ∈ lattice)
    (h : c₁ s + y • e + m - (c₁ s' + y' • e) ∈ lattice) : s' = s ∧ y' = y := by
  have hδ := hS.δ_pos
  have hs2' : |s'| < 2 * δ := by linarith
  rcases hy' with hy' | hy'
  · obtain ⟨h1, k, hk⟩ := hS.eq_of_window_sub_tube₁ hs hy hy' hm
      (by rwa [hS.field₁ s' hs2'])
    have hk0 := hS.eq_of_abs_lt hs hs' hk
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact ⟨hk, h1⟩
  · have e1 : c₁ s' + y' • e = c₂ s' + (y' - f s') • ν₂ s' := by
      rw [hS.window s' hs2', hS.field₂ s' hs2', sub_smul]
      abel
    rw [e1] at h
    obtain ⟨h1, l, hl⟩ := hS.eq_of_window_sub_tube₂ hs hy hy' hm h
    have hl0 := hS.eq_of_abs_lt hs hs' hl
    rw [hl0, Int.cast_zero, add_zero] at hl
    refine ⟨hl, ?_⟩
    rw [hl] at h1
    linarith

end IsPushSetup

/-- The part of the closed curve of a track which is written in the tube of the first curve. -/
def trackA (c₁ ν₁ : ℝ → ℝ × ℝ) (S Y : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
  c₁ (S u) + Y u • ν₁ (S u)

/-- The part of the closed curve of a track which runs along the second curve. -/
def trackB (c₂ ν₂ : ℝ → ℝ × ℝ) (w₁ : ℤ × ℤ) (η ε p : ℝ) (u : ℝ) : ℝ × ℝ :=
  c₂ (ε * u + p) - η • ν₂ (ε * u + p) + ((w₁.1 : ℝ), (w₁.2 : ℝ))

variable {η ε : ℝ} {S Y : ℝ → ℝ} {a b d : ℝ}

namespace IsTrack

/-- In the first passage through the window a track stays in the window, near one of the two
curves. -/
theorem window₀ (hT : IsTrack f δ ρ η ε S Y a b d) (hδ : 2 * δ < 1 / 2) {u : ℝ}
    (hu : u ∈ Ico a δ) : |S u| < δ ∧ (|Y u| < ρ ∨ |Y u - f (S u)| < ρ) := by
  by_cases h : u ≤ d
  · exact ⟨hT.near₀ u ⟨hu.1, h⟩, hT.thin₀ u ⟨hu.1, h⟩⟩
  · have h := not_le.1 h
    have hd := hT.d_pos
    have hdδ := hT.d_lt
    obtain ⟨h1, h2⟩ := hT.along u ⟨h.le, by linarith [hu.2]⟩
    rw [h1, h2]
    refine ⟨?_, Or.inl ?_⟩
    · rw [abs_of_pos (by linarith)]
      exact hu.2
    · rw [abs_neg, abs_of_pos hT.η_pos]
      exact hT.η_lt

/-- In the second passage through the window a track stays in the window, near one of the two
curves. -/
theorem window₁ (hT : IsTrack f δ ρ η ε S Y a b d) (hδ : 2 * δ < 1 / 2) {u : ℝ}
    (hu : u ∈ Ioc (1 - δ) b) : |S u - 1| < δ ∧ (|Y u| < ρ ∨ |Y u - f (S u - 1)| < ρ) := by
  by_cases h : 1 - d ≤ u
  · exact ⟨hT.near₁ u ⟨h, hu.2⟩, hT.thin₁ u ⟨h, hu.2⟩⟩
  · have h := not_le.1 h
    have hd := hT.d_pos
    have hdδ := hT.d_lt
    obtain ⟨h1, h2⟩ := hT.along u ⟨by linarith [hu.1], h.le⟩
    rw [h1, h2]
    refine ⟨?_, Or.inl ?_⟩
    · rw [abs_of_neg (by linarith)]
      linarith [hu.1]
    · rw [abs_neg, abs_of_pos hT.η_pos]
      exact hT.η_lt

/-- The length of the part of a track along the second curve lies strictly between `1/2` and
`1`. -/
theorem length_bounds (hT : IsTrack f δ ρ η ε S Y a b d) (hδ : 2 * δ < 1 / 2)
    (hε : ε = 1 ∨ ε = -1) : -(1 / 2) < ε * (S a - S b + 1) ∧ ε * (S a - S b + 1) < 0 := by
  have had := hT.a_lt
  have hdδ := hT.d_lt
  have h1 := abs_lt.1 (hT.near₀ a ⟨le_rfl, had.le⟩)
  have h2 := abs_lt.1 (hT.near₁ b ⟨hT.lt_b.le, le_rfl⟩)
  have h3 : Y a = f (S a) - η := hT.leave.self_of_nhds.2
  have h4 : ε * (S a - (S b - 1)) < 0 := not_le.1 fun h =>
    hT.avoid₀ a ⟨le_rfl, by linarith⟩ (Or.inl h) h3
  constructor
  · rcases hε with rfl | rfl <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have e1 : ε * (S a - S b + 1) = ε * (S a - (S b - 1)) := by ring
    rw [e1]
    exact h4

end IsTrack

namespace IsPushSetup

/-- In the first passage through the window the curve of a track is written in the coordinates
of the window. -/
theorem trackA_eq₀ (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {u : ℝ} (hu : |S u| < 2 * δ) :
    trackA c₁ ν₁ S Y u = c₁ (S u) + Y u • e := by
  rw [trackA, hS.field₁ (S u) hu]

/-- In the second passage through the window the curve of a track is written in the coordinates
of the window, translated by the advance of the first curve. -/
theorem trackA_eq₁ (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {u : ℝ}
    (hu : |S u - 1| < 2 * δ) :
    trackA c₁ ν₁ S Y u = c₁ (S u - 1) + Y u • e + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
  have h1 : c₁ (S u) = c₁ (S u - 1) + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
    rw [← hS.loop₁.2.1 (S u - 1), sub_add_cancel]
  have h2 : ν₁ (S u) = e := by
    rw [← hS.field₁ (S u - 1) hu, ← hS.periodic₁ (S u - 1), sub_add_cancel]
  rw [trackA, h1, h2]
  abel

/-- In the window a point at the height `y` over the first curve is the point at the height
`y - f s` over the second curve. -/
theorem window_eq (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s : ℝ} (hs : |s| < 2 * δ)
    (y : ℝ) : c₁ s + y • e = c₂ s + (y - f s) • ν₂ s := by
  rw [hS.window s hs, hS.field₂ s hs, sub_smul]
  abel

/-- Near the end of its part in the tube of the first curve, the curve of a track is its part
along the second curve. -/
theorem trackA_eventuallyEq_trackB (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) :
    trackA c₁ ν₁ S Y =ᶠ[𝓝 b] trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b) := by
  have hcont : ∀ᶠ u in 𝓝 b, |S u - 1| < 2 * δ := by
    have h1 : |S b - 1| < 2 * δ := by
      linarith [hT.near₁ b ⟨hT.lt_b.le, le_rfl⟩, hS.δ_pos]
    have hc : Continuous fun u => |S u - 1| :=
      (hT.contDiff_S.continuous.sub continuous_const).abs
    exact (hc.tendsto b).eventually (gt_mem_nhds h1)
  filter_upwards [hcont, hT.enter] with u hu h12
  obtain ⟨h1, h2⟩ := h12
  have e1 : ε * u + (S b - 1 - ε * b) = S u - 1 := by
    rw [h1]
    ring
  rw [hS.trackA_eq₁ hu, trackB, e1, hS.field₂ _ hu, hS.window _ hu, h2, sub_smul]
  abel

/-- Near the beginning of its part in the tube of the first curve, the curve of a track is the
end of its part along the second curve, translated back by the advance. -/
theorem trackB_add_eventuallyEq (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) :
    (fun u => trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b)
        (u + (ε * (S a - S b + 1) + b + 1 - a))) =ᶠ[𝓝 a]
      fun u => trackA c₁ ν₁ S Y u +
        (((w₁.1 : ℝ), (w₁.2 : ℝ)) + ε • ((w₂.1 : ℝ), (w₂.2 : ℝ))) := by
  have hcont : ∀ᶠ u in 𝓝 a, |S u| < 2 * δ := by
    have h1 : |S a| < 2 * δ := by
      linarith [hT.near₀ a ⟨le_rfl, hT.a_lt.le⟩, hS.δ_pos]
    have hc : Continuous fun u => |S u| := hT.contDiff_S.continuous.abs
    exact (hc.tendsto a).eventually (gt_mem_nhds h1)
  filter_upwards [hcont, hT.leave] with u hu h12
  obtain ⟨h1, h2⟩ := h12
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have e1 : ε * (u + (ε * (S a - S b + 1) + b + 1 - a)) + (S b - 1 - ε * b) = S u + ε := by
    rw [h1]
    linear_combination (S a - S b + 1) * hεε
  have e2 : c₂ (S u + ε) = c₂ (S u) + ε • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
    rcases hε with rfl | rfl
    · rw [hS.loop₂.2.1, one_smul]
    · have h3 := hS.loop₂.2.1 (S u + -1)
      rw [neg_add_cancel_right] at h3
      rw [h3, neg_one_smul]
      abel
  have e3 : ν₂ (S u + ε) = e := by
    rw [← hS.field₂ (S u) hu]
    rcases hε with rfl | rfl
    · exact hS.periodic₂ _
    · have h3 := hS.periodic₂ (S u + -1)
      rw [neg_add_cancel_right] at h3
      exact h3.symm
  rw [hS.trackA_eq₀ hu, trackB, e1, e2, e3, hS.window _ hu, h2, sub_smul]
  abel

/-- The velocity of the curve of a track in the window. -/
theorem hasDerivAt_trackA_window (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u : ℝ} (j : ℤ) (hu : |S u - j| < 2 * δ) :
    HasDerivAt (trackA c₁ ν₁ S Y) (deriv S u • deriv c₁ (S u) + deriv Y u • e) u := by
  have hcont : ∀ᶠ u' in 𝓝 u, |S u' - j| < 2 * δ := by
    have hc : Continuous fun u => |S u - j| :=
      (hT.contDiff_S.continuous.sub continuous_const).abs
    exact (hc.tendsto u).eventually (gt_mem_nhds hu)
  have heq : trackA c₁ ν₁ S Y =ᶠ[𝓝 u] fun u' => c₁ (S u') + Y u' • e := by
    filter_upwards [hcont] with u' hu'
    have h1 : ν₁ (S u') = e := by
      rw [← hS.field₁ (S u' - j) hu', ← hS.field₁_add_intCast (S u' - j) j, sub_add_cancel]
    rw [trackA, h1]
  have hS' : HasDerivAt S (deriv S u) u :=
    (hT.contDiff_S.differentiable (by simp)).differentiableAt.hasDerivAt
  have hY' : HasDerivAt Y (deriv Y u) u :=
    (hT.contDiff_Y.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc' : HasDerivAt c₁ (deriv c₁ (S u)) (S u) :=
    (hS.loop₁.1.differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((hc'.scomp u hS').add (hY'.smul_const e)).congr_of_eventuallyEq heq

/-- The velocity of the curve of a track along the first curve. -/
theorem hasDerivAt_trackA_along (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u : ℝ} (hu : u ∈ Ioo d (1 - d)) :
    HasDerivAt (trackA c₁ ν₁ S Y) (deriv c₁ u + (-η) • deriv ν₁ u) u := by
  have heq : trackA c₁ ν₁ S Y =ᶠ[𝓝 u] fun u' => c₁ u' + (-η) • ν₁ u' := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with u' hu'
    obtain ⟨h1, h2⟩ := hT.along u' ⟨hu'.1.le, hu'.2.le⟩
    rw [trackA, h1, h2]
  have hc' : HasDerivAt c₁ (deriv c₁ u) u :=
    (hS.loop₁.1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hν' : HasDerivAt ν₁ (deriv ν₁ u) u :=
    (hS.contDiff₁.differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hc'.add (hν'.const_smul (-η))).congr_of_eventuallyEq heq

/-- The first field at a parameter of the window, up to an integer, is the direction of the
window. -/
theorem field₁_of_abs_sub_lt (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s : ℝ} (j : ℤ)
    (hs : |s - j| < 2 * δ) : ν₁ s = e := by
  rw [← hS.field₁ (s - j) hs, ← hS.field₁_add_intCast (s - j) j, sub_add_cancel]

/-- A combination of the velocity of the first curve at a parameter of the window and of the
direction of the window vanishes only if both coefficients vanish. -/
theorem eq_zero_of_smul_add_smul_eq_zero (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {s : ℝ}
    (j : ℤ) (hs : |s - j| < 2 * δ) {x y : ℝ} (h : x • deriv c₁ s + y • e = 0) :
    x = 0 ∧ y = 0 := by
  have hdet := hS.det₁ s
  rw [hS.field₁_of_abs_sub_lt j hs] at hdet
  have h1 : x * (deriv c₁ s).1 + y * e.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : x * (deriv c₁ s).2 + y * e.2 = 0 := by simpa using congrArg Prod.snd h
  constructor
  · have h3 : x * ((deriv c₁ s).1 * e.2 - (deriv c₁ s).2 * e.1) = 0 := by
      linear_combination e.2 * h1 - e.1 * h2
    exact (mul_eq_zero.1 h3).resolve_right hdet
  · have h3 : y * ((deriv c₁ s).1 * e.2 - (deriv c₁ s).2 * e.1) = 0 := by
      linear_combination (deriv c₁ s).1 * h2 - (deriv c₁ s).2 * h1
    exact (mul_eq_zero.1 h3).resolve_right hdet

/-- The curve of a track has non-vanishing velocity on its part in the tube of the first
curve. -/
theorem deriv_trackA_ne_zero (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u : ℝ} (hu : u ∈ Icc a b) :
    deriv (trackA c₁ ν₁ S Y) u ≠ 0 := by
  have hδ := hS.δ_pos
  have key : ∀ j : ℤ, |S u - j| < 2 * δ → deriv (trackA c₁ ν₁ S Y) u ≠ 0 := by
    intro j hj h0
    rw [(hS.hasDerivAt_trackA_window hT j hj).deriv] at h0
    obtain ⟨h1, h2⟩ := hS.eq_zero_of_smul_add_smul_eq_zero j hj h0
    rcases hT.regular u hu with h | h
    · exact h h1
    · exact h h2
  by_cases h1 : u ≤ d
  · refine key 0 ?_
    rw [Int.cast_zero, sub_zero]
    linarith [hT.near₀ u ⟨hu.1, h1⟩]
  · by_cases h2 : 1 - d ≤ u
    · refine key 1 ?_
      rw [Int.cast_one]
      linarith [hT.near₁ u ⟨h2, hu.2⟩]
    · rw [(hS.hasDerivAt_trackA_along hT ⟨not_le.1 h1, not_le.1 h2⟩).deriv]
      refine hS.speed₁ u (-η) ?_
      rw [abs_neg, abs_of_pos hT.η_pos]
      exact hT.η_lt

/-- The curve of a track has non-vanishing velocity on its part along the second curve. -/
theorem deriv_trackB_ne_zero (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) (p u : ℝ) :
    deriv (trackB c₂ ν₂ w₁ η ε p) u ≠ 0 := by
  have hc' : HasDerivAt c₂ (deriv c₂ (ε * u + p)) (ε * u + p) :=
    (hS.loop₂.1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hν' : HasDerivAt ν₂ (deriv ν₂ (ε * u + p)) (ε * u + p) :=
    (hS.contDiff₂.differentiable (by simp)).differentiableAt.hasDerivAt
  have hl : HasDerivAt (fun u : ℝ => ε * u + p) ε u := by
    simpa using ((hasDerivAt_id u).const_mul ε).add_const p
  have h1 : HasDerivAt (trackB c₂ ν₂ w₁ η ε p)
      (ε • deriv c₂ (ε * u + p) - η • ε • deriv ν₂ (ε * u + p)) u :=
    ((hc'.scomp u hl).sub ((hν'.scomp u hl).const_smul η)).add_const _
  rw [h1.deriv]
  have h2 : ε • deriv c₂ (ε * u + p) - η • ε • deriv ν₂ (ε * u + p) =
      ε • (deriv c₂ (ε * u + p) + (-η) • deriv ν₂ (ε * u + p)) := by
    rw [smul_add, smul_comm η ε, neg_smul, smul_neg, sub_eq_add_neg]
  rw [h2]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  refine smul_ne_zero hε0 (hS.speed₂ _ (-η) ?_)
  rw [abs_neg, abs_of_pos hT.η_pos]
  exact hT.η_lt

/-- No integer translate of a parameter of the window lies outside the windows. -/
theorem add_intCast_notMem_Icc {δ s : ℝ} (hs : |s| < δ) (k : ℤ) : s + k ∉ Icc δ (1 - δ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  rintro ⟨h3, h4⟩
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- The curve of a track avoids the lattice on its part in the tube of the first curve. -/
theorem trackA_notMem (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u : ℝ} (hu : u ∈ Icc a b) :
    trackA c₁ ν₁ S Y u ∉ lattice := by
  have hδ := hS.δ_pos
  by_cases hY : |Y u| < ρ
  · exact hS.notMem₁ (S u) (Y u) hY
  · by_cases h1 : u ≤ d
    · have hs := hT.near₀ u ⟨hu.1, h1⟩
      have hy := (hT.thin₀ u ⟨hu.1, h1⟩).resolve_left hY
      rw [hS.trackA_eq₀ (by linarith), hS.window_eq (by linarith)]
      exact hS.notMem₂ _ _ hy
    · by_cases h2 : 1 - d ≤ u
      · have hs := hT.near₁ u ⟨h2, hu.2⟩
        have hy := (hT.thin₁ u ⟨h2, hu.2⟩).resolve_left hY
        rw [hS.trackA_eq₁ (by linarith), hS.window_eq (by linarith)]
        intro h
        have h3 := sub_mem h (⟨w₁, rfl⟩ : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice)
        rw [add_sub_cancel_right] at h3
        exact hS.notMem₂ _ _ hy h3
      · exfalso
        refine hY ?_
        rw [(hT.along u ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩).2, abs_neg, abs_of_pos hT.η_pos]
        exact hT.η_lt

/-- The part of the curve of a track along the second curve, in the tube of that curve. -/
theorem trackB_eq (η ε p u : ℝ) : trackB c₂ ν₂ w₁ η ε p u =
    c₂ (ε * u + p) + (-η) • ν₂ (ε * u + p) + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
  rw [trackB, neg_smul, sub_eq_add_neg]

/-- The curve of a track avoids the lattice on its part along the second curve. -/
theorem trackB_notMem (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (p u : ℝ) : trackB c₂ ν₂ w₁ η ε p u ∉ lattice := by
  rw [trackB_eq]
  intro h
  have h3 := sub_mem h (⟨w₁, rfl⟩ : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice)
  rw [add_sub_cancel_right] at h3
  refine hS.notMem₂ _ (-η) ?_ h3
  rw [abs_neg, abs_of_pos hT.η_pos]
  exact hT.η_lt

/-- The parameters of the window which are reached by the part of a track along the second
curve lie on the side of its beginning or on the side of its end. -/
theorem side_of_eq {ε x s Sa Sb : ℝ} {l : ℤ} (hε : ε = 1 ∨ ε = -1) (hx0 : 0 ≤ x)
    (hx : x < ε * (Sa - Sb + 1) + 1) (hs : Sb - 1 + ε * x = s + l) :
    0 ≤ ε * (s - (Sb - 1)) ∨ ε * (s - Sa) < 0 := by
  rcases hε with rfl | rfl
  · rcases le_or_gt l 0 with hl | hl
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast hl
      exact Or.inl (by linarith)
    · have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      exact Or.inr (by linarith)
  · rcases lt_or_ge l 0 with hl | hl
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
      exact Or.inr (by linarith)
    · have : (0 : ℝ) ≤ l := by exact_mod_cast hl
      exact Or.inl (by linarith)

/-- The part of the curve of a track in the tube of the first curve has no double point modulo
the lattice. -/
theorem trackA_injOn (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u u' : ℝ} (hu : u ∈ Ico a b) (hu' : u' ∈ Ico a b)
    (h : trackA c₁ ν₁ S Y u - trackA c₁ ν₁ S Y u' ∈ lattice) : u = u' := by
  wlog hle : u ≤ u' generalizing u u'
  · refine (this hu' hu ?_ (le_of_not_ge hle)).symm
    rw [← neg_sub]
    exact neg_mem h
  have hδ := hS.δ_pos
  have hδ' := hS.δ_lt
  have hd := hT.d_pos
  have hdδ := hT.d_lt
  have hη : |(-η)| < ρ := by
    rw [abs_neg, abs_of_pos hT.η_pos]
    exact hT.η_lt
  have hW : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice := ⟨w₁, rfl⟩
  -- the three kinds of points
  have hout : ∀ v ∈ Icc δ (1 - δ), trackA c₁ ν₁ S Y v = c₁ v + (-η) • ν₁ v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hT.along v ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [trackA, h1, h2]
  rcases lt_or_ge u δ with h1 | h1
  · -- the first point is in the first passage through the window
    obtain ⟨hs, hy⟩ := hT.window₀ hδ' (⟨hu.1, h1⟩ : u ∈ Ico a δ)
    rw [hS.trackA_eq₀ (by linarith)] at h
    rcases lt_or_ge u' δ with h2 | h2
    · obtain ⟨hs', hy'⟩ := hT.window₀ hδ' (⟨hu'.1, h2⟩ : u' ∈ Ico a δ)
      rw [hS.trackA_eq₀ (by linarith)] at h
      obtain ⟨e1, e2⟩ := hS.eq_of_window_sub_window hs hy hs' hy' (zero_mem _)
        (by rwa [add_zero])
      exact hT.inj₀ u ⟨hu.1, h1⟩ u' ⟨hu'.1, h2⟩ e1.symm e2.symm
    · rcases le_or_gt u' (1 - δ) with h3 | h3
      · rw [hout u' ⟨h2, h3⟩] at h
        obtain ⟨-, k, hk⟩ := hS.eq_of_window_sub_tube₁ hs hy hη (zero_mem _)
          (by rwa [add_zero])
        exact absurd (hk ▸ (⟨h2, h3⟩ : u' ∈ Icc δ (1 - δ))) (add_intCast_notMem_Icc hs k)
      · obtain ⟨hs', hy'⟩ := hT.window₁ hδ' (⟨h3, hu'.2.le⟩ : u' ∈ Ioc (1 - δ) b)
        rw [hS.trackA_eq₁ (by linarith)] at h
        have h4 : c₁ (S u) + Y u • e + -((w₁.1 : ℝ), (w₁.2 : ℝ)) -
            (c₁ (S u' - 1) + Y u' • e) ∈ lattice := by
          have e0 : c₁ (S u) + Y u • e + -((w₁.1 : ℝ), (w₁.2 : ℝ)) -
              (c₁ (S u' - 1) + Y u' • e) = c₁ (S u) + Y u • e -
                (c₁ (S u' - 1) + Y u' • e + ((w₁.1 : ℝ), (w₁.2 : ℝ))) := by abel
          rwa [e0]
        obtain ⟨e1, e2⟩ := hS.eq_of_window_sub_window hs hy hs' hy' (neg_mem hW) h4
        exact absurd e2.symm (hT.inj₀₁ u ⟨hu.1, h1⟩ u' ⟨h3, hu'.2⟩ e1.symm)
  · rcases le_or_gt u (1 - δ) with h2 | h2
    · -- the first point is outside the windows
      rw [hout u ⟨h1, h2⟩] at h
      rcases le_or_gt u' (1 - δ) with h3 | h3
      · rw [hout u' ⟨h1.trans hle, h3⟩] at h
        obtain ⟨-, k, hk⟩ := hS.inj₁ u u' (-η) (-η) hη hη h
        have hk1 : |(k : ℝ)| < 1 := by
          have e0 : (k : ℝ) = u' - u := by linarith
          rw [e0, abs_lt]
          constructor <;> linarith
        have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
        rw [hk0, Int.cast_zero, add_zero] at hk
        exact hk.symm
      · obtain ⟨hs', hy'⟩ := hT.window₁ hδ' (⟨h3, hu'.2.le⟩ : u' ∈ Ioc (1 - δ) b)
        rw [hS.trackA_eq₁ (by linarith)] at h
        have h4 : c₁ (S u' - 1) + Y u' • e + ((w₁.1 : ℝ), (w₁.2 : ℝ)) -
            (c₁ u + (-η) • ν₁ u) ∈ lattice := by
          rw [← neg_sub]
          exact neg_mem h
        obtain ⟨-, k, hk⟩ := hS.eq_of_window_sub_tube₁ hs' hy' hη hW h4
        exact absurd (hk ▸ (⟨h1, h2⟩ : u ∈ Icc δ (1 - δ))) (add_intCast_notMem_Icc hs' k)
    · -- both points are in the second passage through the window
      have h3 : 1 - δ < u' := lt_of_lt_of_le h2 hle
      obtain ⟨hs, hy⟩ := hT.window₁ hδ' (⟨h2, hu.2.le⟩ : u ∈ Ioc (1 - δ) b)
      obtain ⟨hs', hy'⟩ := hT.window₁ hδ' (⟨h3, hu'.2.le⟩ : u' ∈ Ioc (1 - δ) b)
      rw [hS.trackA_eq₁ (by linarith), hS.trackA_eq₁ (by linarith)] at h
      have h4 : c₁ (S u - 1) + Y u • e + 0 - (c₁ (S u' - 1) + Y u' • e) ∈ lattice := by
        have e0 : c₁ (S u - 1) + Y u • e + 0 - (c₁ (S u' - 1) + Y u' • e) =
            c₁ (S u - 1) + Y u • e + ((w₁.1 : ℝ), (w₁.2 : ℝ)) -
              (c₁ (S u' - 1) + Y u' • e + ((w₁.1 : ℝ), (w₁.2 : ℝ))) := by abel
        rwa [e0]
      obtain ⟨e1, e2⟩ := hS.eq_of_window_sub_window hs hy hs' hy' (zero_mem _) h4
      exact hT.inj₁ u ⟨h2, hu.2⟩ u' ⟨h3, hu'.2⟩ (by linarith) e2.symm

/-- The part of the curve of a track along the second curve has no double point modulo the
lattice at parameters less than `1` apart. -/
theorem trackB_injOn (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) {p u u' : ℝ}
    (huu : |u - u'| < 1)
    (h : trackB c₂ ν₂ w₁ η ε p u - trackB c₂ ν₂ w₁ η ε p u' ∈ lattice) : u = u' := by
  have hη : |(-η)| < ρ := by
    rw [abs_neg, abs_of_pos hT.η_pos]
    exact hT.η_lt
  rw [trackB_eq, trackB_eq, add_sub_add_right_eq_sub] at h
  obtain ⟨-, k, hk⟩ := hS.inj₂ _ _ (-η) (-η) hη hη h
  have hk1 : |(k : ℝ)| < 1 := by
    have e0 : (k : ℝ) = ε * (u' - u) := by linarith
    rw [e0, abs_mul, abs_sub_comm]
    rcases hε with rfl | rfl <;> simpa using huu
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  rw [hk0, Int.cast_zero, add_zero] at hk
  rcases hε with rfl | rfl <;> linarith

/-- The two parts of the curve of a track have no common point modulo the lattice. -/
theorem trackA_sub_trackB_notMem (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) {u u' : ℝ} (hu : u ∈ Ico a b)
    (hu' : u' ∈ Ico b (a + (ε * (S a - S b + 1) + b + 1 - a))) :
    trackA c₁ ν₁ S Y u - trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b) u' ∉ lattice := by
  intro h
  have hδ := hS.δ_pos
  have hδ' := hS.δ_lt
  have hη : |(-η)| < ρ := by
    rw [abs_neg, abs_of_pos hT.η_pos]
    exact hT.η_lt
  have hW : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice := ⟨w₁, rfl⟩
  have hx0 : 0 ≤ u' - b := by linarith [hu'.1]
  have hx : u' - b < ε * (S a - S b + 1) + 1 := by linarith [hu'.2]
  have ht : ε * u' + (S b - 1 - ε * b) = S b - 1 + ε * (u' - b) := by ring
  rw [trackB_eq, ht] at h
  rcases lt_or_ge u δ with h1 | h1
  · obtain ⟨hs, hy⟩ := hT.window₀ hδ' (⟨hu.1, h1⟩ : u ∈ Ico a δ)
    rw [hS.trackA_eq₀ (by linarith)] at h
    have h4 : c₁ (S u) + Y u • e + -((w₁.1 : ℝ), (w₁.2 : ℝ)) -
        (c₂ (S b - 1 + ε * (u' - b)) + (-η) • ν₂ (S b - 1 + ε * (u' - b))) ∈ lattice := by
      have e0 : c₁ (S u) + Y u • e + -((w₁.1 : ℝ), (w₁.2 : ℝ)) -
          (c₂ (S b - 1 + ε * (u' - b)) + (-η) • ν₂ (S b - 1 + ε * (u' - b))) =
          c₁ (S u) + Y u • e - (c₂ (S b - 1 + ε * (u' - b)) +
            (-η) • ν₂ (S b - 1 + ε * (u' - b)) + ((w₁.1 : ℝ), (w₁.2 : ℝ))) := by abel
      rwa [e0]
    obtain ⟨e1, l, hl⟩ := hS.eq_of_window_sub_tube₂ hs hy hη (neg_mem hW) h4
    exact hT.avoid₀ u ⟨hu.1, h1⟩ (side_of_eq hε hx0 hx hl) (by linarith)
  · rcases le_or_gt u (1 - δ) with h2 | h2
    · obtain ⟨e1, e2⟩ := hT.along u ⟨by linarith [hT.d_lt], by linarith [hT.d_lt]⟩
      rw [trackA, e1, e2] at h
      have h4 : c₁ u + (-η) • ν₁ u - (c₂ (S b - 1 + ε * (u' - b)) +
          (-η) • ν₂ (S b - 1 + ε * (u' - b))) ∈ lattice := by
        have e0 : c₁ u + (-η) • ν₁ u - (c₂ (S b - 1 + ε * (u' - b)) +
            (-η) • ν₂ (S b - 1 + ε * (u' - b))) =
            c₁ u + (-η) • ν₁ u - (c₂ (S b - 1 + ε * (u' - b)) +
              (-η) • ν₂ (S b - 1 + ε * (u' - b)) + ((w₁.1 : ℝ), (w₁.2 : ℝ))) +
              ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by abel
        rw [e0]
        exact add_mem h hW
      obtain ⟨k, l, hk, -, -⟩ := hS.inj₁₂ u _ (-η) (-η) hη hη h4
      refine add_intCast_notMem_Icc hk k ?_
      rw [sub_add_cancel]
      exact ⟨h1, h2⟩
    · obtain ⟨hs, hy⟩ := hT.window₁ hδ' (⟨h2, hu.2.le⟩ : u ∈ Ioc (1 - δ) b)
      rw [hS.trackA_eq₁ (by linarith)] at h
      have h4 : c₁ (S u - 1) + Y u • e + 0 -
          (c₂ (S b - 1 + ε * (u' - b)) + (-η) • ν₂ (S b - 1 + ε * (u' - b))) ∈ lattice := by
        have e0 : c₁ (S u - 1) + Y u • e + 0 -
            (c₂ (S b - 1 + ε * (u' - b)) + (-η) • ν₂ (S b - 1 + ε * (u' - b))) =
            c₁ (S u - 1) + Y u • e + ((w₁.1 : ℝ), (w₁.2 : ℝ)) -
              (c₂ (S b - 1 + ε * (u' - b)) + (-η) • ν₂ (S b - 1 + ε * (u' - b)) +
                ((w₁.1 : ℝ), (w₁.2 : ℝ))) := by abel
        rwa [e0]
      obtain ⟨e1, l, hl⟩ := hS.eq_of_window_sub_tube₂ hs hy hη (zero_mem _) h4
      have hside := side_of_eq hε hx0 hx hl
      have e2 : ε * (S u - 1 - (S b - 1)) = ε * (S u - S b) := by ring
      rw [e2] at hside
      exact hT.avoid₁ u ⟨h2, hu.2⟩ hside (by linarith)

/-- A closed curve made of the two parts of a track has exactly one point in common with the
first curve, with independent velocities. -/
theorem isCrossing₁_of_track (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) {Γ : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    {L : ℝ} (hL : L = ε * (S a - S b + 1) + b + 1 - a) (hΓ : IsPLoop Γ w)
    (hcover : ∀ σ, ∃ (k : ℤ) (u : ℝ),
      (u ∈ Ico a b ∧ Γ σ = trackA c₁ ν₁ S Y u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))) ∨
      (u ∈ Ico b (a + L) ∧
        Γ σ = trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b) u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))))
    (hpass : ∀ u ∈ Ioo a b, ∃ σ, Γ σ = trackA c₁ ν₁ S Y u ∧
      deriv Γ σ = L • deriv (trackA c₁ ν₁ S Y) u) : IsCrossing Γ c₁ := by
  have hδ := hS.δ_pos
  have hδ' := hS.δ_lt
  have hd := hT.d_pos
  have hdδ := hT.d_lt
  have hη0 := hT.η_pos
  have hη : |(-η)| < ρ := by
    rw [abs_neg, abs_of_pos hT.η_pos]
    exact hT.η_lt
  have hρ0 : |(0 : ℝ)| < ρ := by
    rw [abs_zero]
    exact hS.ρ_pos
  have hW : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice := ⟨w₁, rfl⟩
  obtain ⟨hl1, hl2⟩ := hT.length_bounds hδ' hε
  have hL0 : L ≠ 0 := by
    rw [hL]
    linarith [hT.a_lt, hT.lt_b]
  obtain ⟨u₁, hu₁, hY0, hY', huniq⟩ := hT.cross₁
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := hpass u₁ hu₁
  have hA1 : trackA c₁ ν₁ S Y u₁ = c₁ (S u₁) := by rw [trackA, hY0, zero_smul, add_zero]
  refine ⟨σ₁, S u₁, ?_, ?_, ?_⟩
  · rw [hσ₁, hA1, sub_self]
    exact zero_mem _
  · -- the crossing point is in one of the passages through the window
    obtain ⟨j, hj⟩ : ∃ j : ℤ, |S u₁ - j| < 2 * δ := by
      by_cases h1 : u₁ ≤ d
      · refine ⟨0, ?_⟩
        rw [Int.cast_zero, sub_zero]
        linarith [hT.near₀ u₁ ⟨hu₁.1.le, h1⟩]
      · by_cases h2 : 1 - d ≤ u₁
        · refine ⟨1, ?_⟩
          rw [Int.cast_one]
          linarith [hT.near₁ u₁ ⟨h2, hu₁.2.le⟩]
        · have h3 := (hT.along u₁ ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩).2
          rw [hY0] at h3
          linarith
    have hdet := hS.det₁ (S u₁)
    rw [hS.field₁_of_abs_sub_lt j hj] at hdet
    rw [hσ₁', (hS.hasDerivAt_trackA_window hT j hj).deriv]
    have e0 : (L • (deriv S u₁ • deriv c₁ (S u₁) + deriv Y u₁ • e)).1 * (deriv c₁ (S u₁)).2 -
        (L • (deriv S u₁ • deriv c₁ (S u₁) + deriv Y u₁ • e)).2 * (deriv c₁ (S u₁)).1 =
        -(L * deriv Y u₁ * ((deriv c₁ (S u₁)).1 * e.2 - (deriv c₁ (S u₁)).2 * e.1)) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [e0]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hL0 hY') hdet)
  · intro σ t h
    obtain ⟨k, u, hu | hu⟩ := hcover σ
    · obtain ⟨hu, hσ⟩ := hu
      have hk := intCast_smul_mem_lattice k w
      have h' : trackA c₁ ν₁ S Y u - (c₁ t + (0 : ℝ) • ν₁ t) ∈ lattice := by
        have e0 : trackA c₁ ν₁ S Y u - (c₁ t + (0 : ℝ) • ν₁ t) =
            Γ σ - c₁ t - (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
          rw [hσ, zero_smul, add_zero]
          abel
        rw [e0]
        exact sub_mem h hk
      -- the point lies on the first curve only if its height vanishes
      have hYu : Y u = 0 := by
        rcases lt_or_ge u δ with h1 | h1
        · obtain ⟨hs, hy⟩ := hT.window₀ hδ' (⟨hu.1, h1⟩ : u ∈ Ico a δ)
          rw [hS.trackA_eq₀ (by linarith)] at h'
          exact (hS.eq_of_window_sub_tube₁ hs hy hρ0 (zero_mem _) (by rwa [add_zero])).1.symm
        · rcases le_or_gt u (1 - δ) with h2 | h2
          · obtain ⟨e1, e2⟩ := hT.along u ⟨by linarith, by linarith⟩
            rw [trackA, e1, e2] at h'
            have := (hS.inj₁ u t (-η) 0 hη hρ0 h').1
            linarith
          · obtain ⟨hs, hy⟩ := hT.window₁ hδ' (⟨h2, hu.2.le⟩ : u ∈ Ioc (1 - δ) b)
            rw [hS.trackA_eq₁ (by linarith)] at h'
            exact (hS.eq_of_window_sub_tube₁ hs hy hρ0 hW h').1.symm
      have huu : u = u₁ := huniq u hu hYu
      rw [huu, ← hσ₁] at hσ
      constructor
      · obtain ⟨j, hj⟩ := hΓ.2.2.2.2 σ σ₁ (by rw [hσ, add_sub_cancel_left]; exact hk)
        exact ⟨-j, by push_cast; linarith⟩
      · refine hS.loop₁.2.2.2.2 (S u₁) t ?_
        have e0 : c₁ (S u₁) - c₁ t = Γ σ - c₁ t - (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
          rw [hσ, hσ₁, hA1]
          abel
        rw [e0]
        exact sub_mem h hk
    · obtain ⟨hu, hσ⟩ := hu
      exfalso
      have hk := intCast_smul_mem_lattice k w
      have hx0 : 0 ≤ u - b := by linarith [hu.1]
      have hx : u - b < ε * (S a - S b + 1) + 1 := by
        have := hu.2
        rw [hL] at this
        linarith
      have ht : ε * u + (S b - 1 - ε * b) = S b - 1 + ε * (u - b) := by ring
      rw [trackB_eq, ht] at hσ
      have h' : c₁ t + (0 : ℝ) • ν₁ t - (c₂ (S b - 1 + ε * (u - b)) +
          (-η) • ν₂ (S b - 1 + ε * (u - b))) ∈ lattice := by
        have e0 : c₁ t + (0 : ℝ) • ν₁ t - (c₂ (S b - 1 + ε * (u - b)) +
            (-η) • ν₂ (S b - 1 + ε * (u - b))) =
            -(Γ σ - c₁ t) + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
          rw [hσ, zero_smul, add_zero]
          abel
        rw [e0]
        exact add_mem (add_mem (neg_mem h) hk) hW
      obtain ⟨k', l, hk', hl, hyy⟩ := hS.inj₁₂ t _ 0 (-η) hρ0 hη h'
      exact hT.avoid (t - k') hk' (side_of_eq (l := l) hε hx0 hx (by linarith)) (by linarith)

/-- The velocity of the curve of a track in its second passage through the window, written
along the second curve. -/
theorem hasDerivAt_trackA_window₂ (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) {u : ℝ} (hu : |S u - 1| < 2 * δ) :
    HasDerivAt (trackA c₁ ν₁ S Y)
      (deriv S u • deriv c₂ (S u - 1) + deriv (fun u => Y u - f (S u - 1)) u • e) u := by
  have hcont : ∀ᶠ u' in 𝓝 u, |S u' - 1| < 2 * δ := by
    have hc : Continuous fun u => |S u - 1| :=
      (hT.contDiff_S.continuous.sub continuous_const).abs
    exact (hc.tendsto u).eventually (gt_mem_nhds hu)
  have heq : trackA c₁ ν₁ S Y =ᶠ[𝓝 u] fun u' =>
      c₂ (S u' - 1) + (Y u' - f (S u' - 1)) • e + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
    filter_upwards [hcont] with u' hu'
    rw [hS.trackA_eq₁ hu', hS.window_eq hu', hS.field₂ _ hu']
  have hS' : HasDerivAt (fun u => S u - 1) (deriv S u) u :=
    ((hT.contDiff_S.differentiable (by simp)).differentiableAt.hasDerivAt).sub_const 1
  have hg : ContDiff ℝ ∞ fun u => Y u - f (S u - 1) :=
    hT.contDiff_Y.sub (hS.contDiff_f.comp (hT.contDiff_S.sub contDiff_const))
  have hg' : HasDerivAt (fun u => Y u - f (S u - 1)) (deriv (fun u => Y u - f (S u - 1)) u) u :=
    (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc' : HasDerivAt c₂ (deriv c₂ (S u - 1)) (S u - 1) :=
    (hS.loop₂.1.differentiable (by simp)).differentiableAt.hasDerivAt
  exact (((hc'.scomp u hS').add (hg'.smul_const e)).add_const _).congr_of_eventuallyEq heq

/-- A closed curve made of the two parts of a track has exactly one point in common with the
second curve, with independent velocities. -/
theorem isCrossing₂_of_track (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    (hT : IsTrack f δ ρ η ε S Y a b d) (hε : ε = 1 ∨ ε = -1) {Γ : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    {L : ℝ} (hL : L = ε * (S a - S b + 1) + b + 1 - a) (hΓ : IsPLoop Γ w)
    (hcover : ∀ σ, ∃ (k : ℤ) (u : ℝ),
      (u ∈ Ico a b ∧ Γ σ = trackA c₁ ν₁ S Y u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))) ∨
      (u ∈ Ico b (a + L) ∧
        Γ σ = trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b) u + (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))))
    (hpass : ∀ u ∈ Ioo a b, ∃ σ, Γ σ = trackA c₁ ν₁ S Y u ∧
      deriv Γ σ = L • deriv (trackA c₁ ν₁ S Y) u) : IsCrossing Γ c₂ := by
  have hδ := hS.δ_pos
  have hδ' := hS.δ_lt
  have hd := hT.d_pos
  have hdδ := hT.d_lt
  have hη0 := hT.η_pos
  have hη : |(-η)| < ρ := by
    rw [abs_neg, abs_of_pos hT.η_pos]
    exact hT.η_lt
  have hρ0 : |(0 : ℝ)| < ρ := by
    rw [abs_zero]
    exact hS.ρ_pos
  have hW : ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈ lattice := ⟨w₁, rfl⟩
  obtain ⟨hl1, hl2⟩ := hT.length_bounds hδ' hε
  have hL0 : L ≠ 0 := by
    rw [hL]
    linarith [hT.a_lt, hT.lt_b]
  obtain ⟨u₂, hu₂, hYf, hg', huniq⟩ := hT.cross₂
  have hu₂' : u₂ ∈ Ioo a b := ⟨by linarith [hu₂.1, hT.a_lt], hu₂.2⟩
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := hpass u₂ hu₂'
  obtain ⟨hs₂, -⟩ := hT.window₁ hδ' (⟨hu₂.1, hu₂.2.le⟩ : u₂ ∈ Ioc (1 - δ) b)
  have hs₂' : |S u₂ - 1| < 2 * δ := by linarith
  have hA2 : trackA c₁ ν₁ S Y u₂ = c₂ (S u₂ - 1) + ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
    rw [hS.trackA_eq₁ hs₂', hS.window_eq hs₂', hYf, sub_self, zero_smul, add_zero]
  refine ⟨σ₂, S u₂ - 1, ?_, ?_, ?_⟩
  · rw [hσ₂, hA2, add_sub_cancel_left]
    exact hW
  · have hdet := hS.det₂ (S u₂ - 1)
    rw [hS.field₂ _ hs₂'] at hdet
    rw [hσ₂', (hS.hasDerivAt_trackA_window₂ hT hs₂').deriv]
    set g' := deriv (fun u => Y u - f (S u - 1)) u₂ with hg'def
    have e0 : (L • (deriv S u₂ • deriv c₂ (S u₂ - 1) + g' • e)).1 * (deriv c₂ (S u₂ - 1)).2 -
        (L • (deriv S u₂ • deriv c₂ (S u₂ - 1) + g' • e)).2 * (deriv c₂ (S u₂ - 1)).1 =
        -(L * g' * ((deriv c₂ (S u₂ - 1)).1 * e.2 - (deriv c₂ (S u₂ - 1)).2 * e.1)) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [e0]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hL0 hg') hdet)
  · intro σ t h
    obtain ⟨k, u, hu | hu⟩ := hcover σ
    · obtain ⟨hu, hσ⟩ := hu
      have hk := intCast_smul_mem_lattice k w
      have h' : trackA c₁ ν₁ S Y u - (c₂ t + (0 : ℝ) • ν₂ t) ∈ lattice := by
        have e0 : trackA c₁ ν₁ S Y u - (c₂ t + (0 : ℝ) • ν₂ t) =
            Γ σ - c₂ t - (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
          rw [hσ, zero_smul, add_zero]
          abel
        rw [e0]
        exact sub_mem h hk
      -- the point lies on the second curve only in the second passage, at its height
      have huu : u = u₂ := by
        rcases lt_or_ge u δ with h1 | h1
        · obtain ⟨hs, hy⟩ := hT.window₀ hδ' (⟨hu.1, h1⟩ : u ∈ Ico a δ)
          rw [hS.trackA_eq₀ (by linarith)] at h'
          have := (hS.eq_of_window_sub_tube₂ hs hy hρ0 (zero_mem _) (by rwa [add_zero])).1
          exact absurd (by linarith) (hT.notMem₂ u ⟨hu.1, h1⟩)
        · rcases le_or_gt u (1 - δ) with h2 | h2
          · exfalso
            obtain ⟨e1, e2⟩ := hT.along u ⟨by linarith, by linarith⟩
            rw [trackA, e1, e2] at h'
            obtain ⟨k', l, hk', -, -⟩ := hS.inj₁₂ u t (-η) 0 hη hρ0 h'
            refine add_intCast_notMem_Icc hk' k' ?_
            rw [sub_add_cancel]
            exact ⟨h1, h2⟩
          · obtain ⟨hs, hy⟩ := hT.window₁ hδ' (⟨h2, hu.2.le⟩ : u ∈ Ioc (1 - δ) b)
            rw [hS.trackA_eq₁ (by linarith)] at h'
            have := (hS.eq_of_window_sub_tube₂ hs hy hρ0 hW h').1
            exact huniq u ⟨h2, hu.2⟩ (by linarith)
      rw [huu, ← hσ₂] at hσ
      constructor
      · obtain ⟨j, hj⟩ := hΓ.2.2.2.2 σ σ₂ (by rw [hσ, add_sub_cancel_left]; exact hk)
        exact ⟨-j, by push_cast; linarith⟩
      · refine hS.loop₂.2.2.2.2 (S u₂ - 1) t ?_
        have e0 : c₂ (S u₂ - 1) - c₂ t =
            Γ σ - c₂ t - (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) - ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
          rw [hσ, hσ₂, hA2]
          abel
        rw [e0]
        exact sub_mem (sub_mem h hk) hW
    · obtain ⟨hu, hσ⟩ := hu
      exfalso
      have hk := intCast_smul_mem_lattice k w
      rw [trackB_eq] at hσ
      have h' : c₂ (ε * u + (S b - 1 - ε * b)) + (-η) • ν₂ (ε * u + (S b - 1 - ε * b)) -
          (c₂ t + (0 : ℝ) • ν₂ t) ∈ lattice := by
        have e0 : c₂ (ε * u + (S b - 1 - ε * b)) + (-η) • ν₂ (ε * u + (S b - 1 - ε * b)) -
            (c₂ t + (0 : ℝ) • ν₂ t) =
            Γ σ - c₂ t - (k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) - ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
          rw [hσ, zero_smul, add_zero]
          abel
        rw [e0]
        exact sub_mem (sub_mem h hk) hW
      have := (hS.inj₂ _ t (-η) 0 hη hρ0 h').1
      linarith

/-- **The closed curve of a track.**  In the window and the tubes of two lifted curves `c₁`,
`c₂` which cross once, a track of direction `ε = ±1` is realised by a lifted simple closed curve
which advances by `w₁ + ε • w₂` and which has exactly one point in common with each of `c₁` and
`c₂` modulo the lattice, with linearly independent velocities there. -/
theorem exists_isPLoop_of_isTrack (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {η : ℝ} {S Y : ℝ → ℝ} {a b d : ℝ}
    (hT : IsTrack f δ ρ η ε S Y a b d) :
    ∃ Γ : ℝ → ℝ × ℝ, IsPLoop Γ (w₁ + ε • w₂) ∧ IsCrossing Γ c₁ ∧ IsCrossing Γ c₂ := by
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> simp
  have hδ := hS.δ_pos
  have hδ' := hS.δ_lt
  obtain ⟨hl1, hl2⟩ := hT.length_bounds hδ' hεr
  have hW : ((((w₁ + ε • w₂).1 : ℤ) : ℝ), (((w₁ + ε • w₂).2 : ℤ) : ℝ)) =
      ((w₁.1 : ℝ), (w₁.2 : ℝ)) + (ε : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
    ext <;> simp
  have hAc : ContDiff ℝ ∞ (trackA c₁ ν₁ S Y) :=
    (hS.loop₁.1.comp hT.contDiff_S).add
      (hT.contDiff_Y.smul (hS.contDiff₁.comp hT.contDiff_S))
  have hlin : ContDiff ℝ ∞ fun u : ℝ => (ε : ℝ) * u + (S b - 1 - ε * b) := by fun_prop
  have hBc : ContDiff ℝ ∞ (trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b)) := by
    have h1 : ContDiff ℝ ∞ fun u : ℝ => c₂ ((ε : ℝ) * u + (S b - 1 - ε * b)) :=
      hS.loop₂.1.comp hlin
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ν₂ ((ε : ℝ) * u + (S b - 1 - ε * b)) :=
      hS.contDiff₂.comp hlin
    exact (h1.sub (h2.const_smul η)).add contDiff_const
  have hab : a < b := by linarith [hT.a_lt, hT.lt_b, hT.d_lt]
  obtain ⟨Γ, hΓ, hcover, hpass⟩ := exists_isPLoop_of_pieces (A := trackA c₁ ν₁ S Y)
    (B := trackB c₂ ν₂ w₁ η ε (S b - 1 - ε * b)) (w := w₁ + ε • w₂) (a := a) (b := b)
    (L := ε * (S a - S b + 1) + b + 1 - a) hAc hBc hab (by linarith)
    (hS.trackA_eventuallyEq_trackB hT)
    (by rw [hW]; exact hS.trackB_add_eventuallyEq hT hεr)
    (fun u hu => hS.deriv_trackA_ne_zero hT hu)
    (fun u _ => hS.deriv_trackB_ne_zero hT hεr _ u)
    (fun u hu => hS.trackA_notMem hT hu)
    (fun u _ => hS.trackB_notMem hT _ u)
    (fun u hu u' hu' h => hS.trackA_injOn hT hu hu' h)
    (fun u hu u' hu' h => hS.trackB_injOn hT hεr
      (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]) h)
    (fun u hu u' hu' => hS.trackA_sub_trackB_notMem hT hεr hu hu')
  exact ⟨Γ, hΓ, hS.isCrossing₁_of_track hT hεr rfl hΓ hcover hpass,
    hS.isCrossing₂_of_track hT hεr rfl hΓ hcover hpass⟩

end IsPushSetup

end Skein.Punctured
