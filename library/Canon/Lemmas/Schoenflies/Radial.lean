/-
Radial homeomorphisms of a real normed space.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Radial homeomorphisms

Homeomorphisms of a real normed space `E` which move every point along its ray from a centre `p`,
the new distance from `p` being a function (the profile) of the old one. They are the only
homeomorphisms used in the proof of the generalized Schoenflies theorem in this folder.

* `Schoenflies.radialFun p μ`: the radial map with centre `p` and profile `μ`.
* `Schoenflies.radialHomeo`: the radial homeomorphism given by a profile and its inverse profile.
* `Schoenflies.stretchHomeo p hr hM`: the identity on the closed ball of radius `r` about `p`,
  distances beyond `r` multiplied by `1 + M` (an expansion for `M > 0`, a contraction for
  `-1 < M < 0`).
* `Schoenflies.slideHomeo z₀`: a homeomorphism with bounded support moving `z₀` to `0`.
-/

open Set Metric Topology

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map about the centre `p` with profile `μ`: a point at distance `s` from `p` is
moved along its ray from `p` to distance `μ s`. The centre is fixed. -/
noncomputable def radialFun (p : E) (μ : ℝ → ℝ) (y : E) : E :=
  p + (μ ‖y - p‖ / ‖y - p‖) • (y - p)

/-- The radial map fixes its centre. -/
theorem radialFun_center (p : E) (μ : ℝ → ℝ) : radialFun p μ p = p := by
  simp [radialFun]

/-- The displacement from the centre of the image of a point under a radial map. -/
theorem radialFun_sub (p : E) (μ : ℝ → ℝ) (y : E) :
    radialFun p μ y - p = (μ ‖y - p‖ / ‖y - p‖) • (y - p) := by
  simp [radialFun]

/-- A radial map with a nonnegative profile vanishing at `0` sends a point at distance `s` from the centre to distance `μ s`. -/
theorem norm_radialFun_sub {p : E} {μ : ℝ → ℝ} (h0 : μ 0 = 0) (hnn : ∀ s, 0 ≤ s → 0 ≤ μ s)
    (y : E) : ‖radialFun p μ y - p‖ = μ ‖y - p‖ := by
  rw [radialFun_sub, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne ‖y - p‖ 0 with h | h
  · simp [h, h0]
  · rw [abs_div, abs_norm, div_mul_cancel₀ _ h, abs_of_nonneg (hnn _ (norm_nonneg _))]

/-- The radial map with the identity profile is the identity. -/
theorem radialFun_id (p : E) (y : E) : radialFun p (fun s => s) y = y := by
  rcases eq_or_ne ‖y - p‖ 0 with h | h
  · have : y = p := by simpa [sub_eq_zero] using h
    simp [radialFun, this]
  · simp [radialFun, div_self h]

/-- Two radial maps with the same centre agree at a point where their profiles agree on the distance from the centre. -/
theorem radialFun_congr {p : E} {μ ν : ℝ → ℝ} {y : E} (h : μ ‖y - p‖ = ν ‖y - p‖) :
    radialFun p μ y = radialFun p ν y := by
  simp [radialFun, h]

/-- A radial map fixes every point at whose distance from the centre the profile is the identity. -/
theorem radialFun_eq_self {p : E} {μ : ℝ → ℝ} {y : E} (h : μ ‖y - p‖ = ‖y - p‖) :
    radialFun p μ y = y := by
  rw [radialFun_congr (ν := fun s => s) h, radialFun_id]

/-- The composition of two radial maps with the same centre is the radial map of the composed profile. -/
theorem radialFun_radialFun {p : E} {μ ν : ℝ → ℝ} (hμ0 : μ 0 = 0) (hν0 : ν 0 = 0)
    (hνnn : ∀ s, 0 ≤ s → 0 ≤ ν s) (y : E) :
    radialFun p μ (radialFun p ν y) = radialFun p (fun s => μ (ν s)) y := by
  have hn := norm_radialFun_sub (p := p) hν0 hνnn y
  rcases eq_or_ne (ν ‖y - p‖) 0 with h | h
  · have h1 : radialFun p ν y = p := by
      rw [h] at hn
      simpa [sub_eq_zero] using hn
    rw [h1, radialFun_center]
    simp [radialFun, h, hμ0]
  · rcases eq_or_ne ‖y - p‖ 0 with h' | h'
    · rw [h', hν0] at h
      exact absurd rfl h
    · unfold radialFun at hn ⊢
      rw [hn]
      simp only [add_sub_cancel_left, smul_smul]
      congr 2
      field_simp

/-- A radial map with a continuous profile vanishing at `0` is continuous. -/
theorem continuous_radialFun (p : E) {μ : ℝ → ℝ} (hμ : Continuous μ) (h0 : μ 0 = 0) :
    Continuous (radialFun p μ) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases eq_or_ne y p with rfl | hy
  · -- at the centre
    rw [ContinuousAt, radialFun_center, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ z : E, ‖radialFun y μ z - y‖ = |μ ‖z - y‖| := by
      intro z
      rw [radialFun_sub, norm_smul, Real.norm_eq_abs]
      rcases eq_or_ne ‖z - y‖ 0 with h | h
      · simp [h, h0]
      · rw [abs_div, abs_norm, div_mul_cancel₀ _ h]
    simp_rw [h1]
    have h2 : Continuous fun z : E => |μ ‖z - y‖| := by fun_prop
    have h3 := h2.tendsto y
    simpa [h0] using h3
  · have hne : ‖y - p‖ ≠ 0 := by simpa [sub_eq_zero] using hy
    unfold radialFun
    refine continuousAt_const.add (ContinuousAt.smul ?_ (by fun_prop))
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hne

/-- The radial homeomorphism about `p` with profile `μ`, whose inverse is radial with the inverse
profile `ν`. -/
noncomputable def radialHomeo (p : E) (μ ν : ℝ → ℝ) (hμ : Continuous μ) (hν : Continuous ν)
    (hμ0 : μ 0 = 0) (hν0 : ν 0 = 0) (hμnn : ∀ s, 0 ≤ s → 0 ≤ μ s) (hνnn : ∀ s, 0 ≤ s → 0 ≤ ν s)
    (hνμ : ∀ s, 0 ≤ s → ν (μ s) = s) (hμν : ∀ s, 0 ≤ s → μ (ν s) = s) : E ≃ₜ E where
  toFun := radialFun p μ
  invFun := radialFun p ν
  left_inv y := by
    rw [radialFun_radialFun hν0 hμ0 hμnn]
    exact radialFun_eq_self (hνμ _ (norm_nonneg _))
  right_inv y := by
    rw [radialFun_radialFun hμ0 hν0 hνnn]
    exact radialFun_eq_self (hμν _ (norm_nonneg _))
  continuous_toFun := continuous_radialFun p hμ hμ0
  continuous_invFun := continuous_radialFun p hν hν0


/-- The radial homeomorphism acts as the radial map of its profile. -/
@[simp]
theorem radialHomeo_apply (p : E) (μ ν : ℝ → ℝ) (hμ : Continuous μ) (hν : Continuous ν)
    (hμ0 : μ 0 = 0) (hν0 : ν 0 = 0) (hμnn : ∀ s, 0 ≤ s → 0 ≤ μ s) (hνnn : ∀ s, 0 ≤ s → 0 ≤ ν s)
    (hνμ : ∀ s, 0 ≤ s → ν (μ s) = s) (hμν : ∀ s, 0 ≤ s → μ (ν s) = s) (y : E) :
    radialHomeo p μ ν hμ hν hμ0 hν0 hμnn hνnn hνμ hμν y = radialFun p μ y := rfl

/-- The inverse of the radial homeomorphism is the radial map of the inverse profile. -/
@[simp]
theorem radialHomeo_symm_apply (p : E) (μ ν : ℝ → ℝ) (hμ : Continuous μ) (hν : Continuous ν)
    (hμ0 : μ 0 = 0) (hν0 : ν 0 = 0) (hμnn : ∀ s, 0 ≤ s → 0 ≤ μ s) (hνnn : ∀ s, 0 ≤ s → 0 ≤ ν s)
    (hνμ : ∀ s, 0 ≤ s → ν (μ s) = s) (hμν : ∀ s, 0 ≤ s → μ (ν s) = s) (y : E) :
    (radialHomeo p μ ν hμ hν hμ0 hν0 hμnn hνnn hνμ hμν).symm y = radialFun p ν y := rfl

/-! ### The stretching profile -/

/-- The profile `s ↦ s + M * max (s - r) 0`: the identity up to `r`, slope `1 + M` beyond. -/
noncomputable def stretch (r M s : ℝ) : ℝ := s + M * max (s - r) 0

/-- The stretching profile is continuous. -/
theorem continuous_stretch (r M : ℝ) : Continuous (stretch r M) := by
  unfold stretch
  fun_prop

/-- The stretching profile is the identity up to `r`. -/
theorem stretch_of_le {r M s : ℝ} (h : s ≤ r) : stretch r M s = s := by
  simp [stretch, max_eq_right (sub_nonpos.2 h)]

/-- The stretching profile beyond `r`. -/
theorem stretch_of_ge {r M s : ℝ} (h : r ≤ s) : stretch r M s = s + M * (s - r) := by
  simp [stretch, max_eq_left (sub_nonneg.2 h)]

/-- The stretching profile vanishes at `0`. -/
theorem stretch_zero {r : ℝ} (hr : 0 ≤ r) (M : ℝ) : stretch r M 0 = 0 := stretch_of_le hr

/-- The stretching profile with `-1 < M` is nonnegative on nonnegative numbers. -/
theorem stretch_nonneg {r M : ℝ} (hr : 0 ≤ r) (hM : -1 < M) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ stretch r M s := by
  rcases le_total s r with h | h
  · rw [stretch_of_le h]
    exact hs
  · rw [stretch_of_ge h]
    nlinarith

/-- The stretching profile with parameter `-M / (1 + M)` inverts the one with parameter `M`. -/
theorem stretch_stretch {r M : ℝ} (hM : -1 < M) (s : ℝ) :
    stretch r (-M / (1 + M)) (stretch r M s) = s := by
  have hM' : (1 + M) ≠ 0 := by linarith
  rcases le_total s r with h | h
  · rw [stretch_of_le h, stretch_of_le h]
  · rw [stretch_of_ge h]
    have h2 : r ≤ s + M * (s - r) := by nlinarith
    rw [stretch_of_ge h2]
    field_simp
    ring

/-- The inverse parameter `-M / (1 + M)` is again greater than `-1`. -/
theorem neg_div_one_add_gt {M : ℝ} (hM : -1 < M) : -1 < -M / (1 + M) := by
  have hM' : 0 < 1 + M := by linarith
  rw [lt_div_iff₀ hM']
  linarith

/-- Passing to the inverse parameter twice gives back `M`. -/
theorem neg_div_one_add_neg_div {M : ℝ} (hM : -1 < M) :
    -(-M / (1 + M)) / (1 + -M / (1 + M)) = M := by
  have hM' : (1 + M) ≠ 0 := by linarith
  field_simp
  ring

/-- The radial homeomorphism about `p` which is the identity on the closed ball of radius `r`
about `p` and stretches distances beyond `r` by the factor `1 + M`. -/
noncomputable def stretchHomeo (p : E) {r M : ℝ} (hr : 0 ≤ r) (hM : -1 < M) : E ≃ₜ E :=
  radialHomeo p (stretch r M) (stretch r (-M / (1 + M))) (continuous_stretch r M)
    (continuous_stretch r _) (stretch_zero hr M) (stretch_zero hr _)
    (fun _ hs => stretch_nonneg hr hM hs) (fun _ hs => stretch_nonneg hr (neg_div_one_add_gt hM) hs)
    (fun s _ => stretch_stretch hM s)
    (fun s _ => by
      have := stretch_stretch (r := r) (neg_div_one_add_gt hM) s
      rwa [neg_div_one_add_neg_div hM] at this)

/-- The stretching homeomorphism fixes the closed ball of radius `r` about its centre. -/
theorem stretchHomeo_apply_of_le (p : E) {r M : ℝ} (hr : 0 ≤ r) (hM : -1 < M) {y : E}
    (hy : ‖y - p‖ ≤ r) : stretchHomeo p hr hM y = y :=
  radialFun_eq_self (stretch_of_le hy)

/-- The inverse of the stretching homeomorphism fixes the closed ball of radius `r` about its centre. -/
theorem stretchHomeo_symm_apply_of_le (p : E) {r M : ℝ} (hr : 0 ≤ r) (hM : -1 < M) {y : E}
    (hy : ‖y - p‖ ≤ r) : (stretchHomeo p hr hM).symm y = y :=
  radialFun_eq_self (stretch_of_le hy)

/-- The stretching homeomorphism changes the distance from the centre by the stretching profile. -/
theorem norm_stretchHomeo_sub (p : E) {r M : ℝ} (hr : 0 ≤ r) (hM : -1 < M) (y : E) :
    ‖stretchHomeo p hr hM y - p‖ = stretch r M ‖y - p‖ :=
  norm_radialFun_sub (stretch_zero hr M) (fun _ hs => stretch_nonneg hr hM hs) y

/-! ### The sliding profile -/

/-- The profile `s ↦ min s (max (s / 2) (2 * s - 3 * d))`: slope `1 / 2` up to `2 * d`, slope `2`
up to `3 * d`, the identity beyond. -/
noncomputable def bump (d s : ℝ) : ℝ := min s (max (s / 2) (2 * s - 3 * d))

/-- The inverse profile of `bump d`. -/
noncomputable def bumpInv (d t : ℝ) : ℝ := max t (min (2 * t) ((t + 3 * d) / 2))

/-- The sliding profile is continuous. -/
theorem continuous_bump (d : ℝ) : Continuous (bump d) := by
  unfold bump
  fun_prop

/-- The inverse sliding profile is continuous. -/
theorem continuous_bumpInv (d : ℝ) : Continuous (bumpInv d) := by
  unfold bumpInv
  fun_prop

/-- The sliding profile halves distances up to `2 * d`. -/
theorem bump_of_le {d s : ℝ} (hs : 0 ≤ s) (h : s ≤ 2 * d) : bump d s = s / 2 := by
  unfold bump
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

/-- The sliding profile between `2 * d` and `3 * d`. -/
theorem bump_of_le_of_le {d s : ℝ} (h1 : 2 * d ≤ s) (h2 : s ≤ 3 * d) : bump d s = 2 * s - 3 * d := by
  unfold bump
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]

/-- The sliding profile is the identity from `3 * d` on. -/
theorem bump_of_ge {d s : ℝ} (h : 3 * d ≤ s) : bump d s = s := by
  unfold bump
  exact min_eq_left (le_max_of_le_right (by linarith))

/-- The inverse sliding profile doubles distances up to `d`. -/
theorem bumpInv_of_le {d t : ℝ} (ht : 0 ≤ t) (h : t ≤ d) : bumpInv d t = 2 * t := by
  unfold bumpInv
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The inverse sliding profile between `d` and `3 * d`. -/
theorem bumpInv_of_le_of_le {d t : ℝ} (h1 : d ≤ t) (h2 : t ≤ 3 * d) :
    bumpInv d t = (t + 3 * d) / 2 := by
  unfold bumpInv
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The inverse sliding profile is the identity from `3 * d` on. -/
theorem bumpInv_of_ge {d t : ℝ} (h : 3 * d ≤ t) : bumpInv d t = t := by
  unfold bumpInv
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The sliding profile is nonnegative on nonnegative numbers. -/
theorem bump_nonneg {d s : ℝ} (hs : 0 ≤ s) : 0 ≤ bump d s := by
  unfold bump
  exact le_min hs (le_max_of_le_left (by linarith))

/-- The inverse sliding profile is nonnegative on nonnegative numbers. -/
theorem bumpInv_nonneg {d t : ℝ} (ht : 0 ≤ t) : 0 ≤ bumpInv d t := by
  unfold bumpInv
  exact le_max_of_le_left ht

/-- The inverse sliding profile inverts the sliding profile on the left. -/
theorem bumpInv_bump {d s : ℝ} (hs : 0 ≤ s) : bumpInv d (bump d s) = s := by
  rcases le_total s (2 * d) with h | h
  · rw [bump_of_le hs h, bumpInv_of_le (by linarith) (by linarith)]
    ring
  · rcases le_total s (3 * d) with h' | h'
    · rw [bump_of_le_of_le h h', bumpInv_of_le_of_le (by linarith) (by linarith)]
      ring
    · rw [bump_of_ge h', bumpInv_of_ge h']

/-- The inverse sliding profile inverts the sliding profile on the right. -/
theorem bump_bumpInv {d t : ℝ} (ht : 0 ≤ t) : bump d (bumpInv d t) = t := by
  rcases le_total t d with h | h
  · rw [bumpInv_of_le ht h, bump_of_le (by linarith) (by linarith)]
    ring
  · rcases le_total t (3 * d) with h' | h'
    · rw [bumpInv_of_le_of_le h h', bump_of_le_of_le (by linarith) (by linarith)]
      ring
    · rw [bumpInv_of_ge h', bump_of_ge h']

/-- A homeomorphism of `E` which moves `z₀` to the origin and is the identity outside the ball of
radius `3 * ‖z₀‖` about `-z₀`: the radial map about `-z₀` with the profile `bump ‖z₀‖`. -/
noncomputable def slideHomeo (z₀ : E) : E ≃ₜ E :=
  radialHomeo (-z₀) (bump ‖z₀‖) (bumpInv ‖z₀‖) (continuous_bump _) (continuous_bumpInv _)
    (by simp [bump]) (by simp [bumpInv]) (fun _ hs => bump_nonneg hs) (fun _ hs => bumpInv_nonneg hs)
    (fun _ hs => bumpInv_bump hs) (fun _ hs => bump_bumpInv hs)

/-- The sliding homeomorphism moves `z₀` to the origin. -/
theorem slideHomeo_apply_self (z₀ : E) : slideHomeo z₀ z₀ = 0 := by
  show radialFun (-z₀) (bump ‖z₀‖) z₀ = 0
  rcases eq_or_ne z₀ 0 with rfl | h
  · simp [radialFun]
  · have hn : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h2 : z₀ - -z₀ = (2 : ℝ) • z₀ := by rw [two_smul]; abel
    have h3 : ‖z₀ - -z₀‖ = 2 * ‖z₀‖ := by rw [h2, norm_smul]; simp
    unfold radialFun
    rw [h3, bump_of_le (by positivity) le_rfl, h2, smul_smul]
    have : 2 * ‖z₀‖ / 2 / (2 * ‖z₀‖) * 2 = 1 := by field_simp
    rw [this, one_smul]
    abel

/-- The sliding homeomorphism moves the origin to `-z₀ / 2`. -/
theorem slideHomeo_apply_zero (z₀ : E) : slideHomeo z₀ 0 = -((1 / 2 : ℝ) • z₀) := by
  show radialFun (-z₀) (bump ‖z₀‖) 0 = _
  rcases eq_or_ne z₀ 0 with rfl | h
  · simp [radialFun]
  · have hn : ‖z₀‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h3 : ‖(0 : E) - -z₀‖ = ‖z₀‖ := by simp
    unfold radialFun
    rw [h3, bump_of_le (norm_nonneg _) (by linarith [norm_nonneg z₀])]
    have : ‖z₀‖ / 2 / ‖z₀‖ = 1 / 2 := by field_simp
    rw [this]
    simp only [zero_sub, neg_neg]
    rw [show (-z₀ : E) = -((1 : ℝ) • z₀) by simp]
    rw [← neg_smul, ← neg_smul, ← add_smul]
    norm_num

/-- The sliding homeomorphism fixes every point at distance at least `3 * ‖z₀‖` from `-z₀`. -/
theorem slideHomeo_apply_of_le (z₀ : E) {y : E} (hy : 3 * ‖z₀‖ ≤ ‖y + z₀‖) :
    slideHomeo z₀ y = y := by
  refine radialFun_eq_self ?_
  rw [sub_neg_eq_add]
  exact bump_of_ge hy

/-- The inverse of the sliding homeomorphism fixes every point at distance at least `3 * ‖z₀‖` from `-z₀`. -/
theorem slideHomeo_symm_apply_of_le (z₀ : E) {y : E} (hy : 3 * ‖z₀‖ ≤ ‖y + z₀‖) :
    (slideHomeo z₀).symm y = y := by
  refine radialFun_eq_self ?_
  rw [sub_neg_eq_add]
  exact bumpInv_of_ge hy

end Schoenflies
