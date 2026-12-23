/-
Full turns of the inside of a vertical cylinder.
-/
import Canon.Lemmas.Tangle.Ribbon.SpunCable

/-!
# Twists along a horizontal disc

The inside of an upright cylinder is turned fully between two levels, while everything else is kept.
This map is smooth off the wall of the cylinder, and the opposite twist undoes it.

## Main definitions

* `StatementNotions.BlowDown.ringTwist x₀ r z₀ h n`: `n` full turns of the cylinder of radius `r` and
  height `2 h` about `(x₀, 0, z₀)`.
* `StatementNotions.BlowDown.ringWall`: its wall.

## Main results

* `StatementNotions.BlowDown.contDiffAt_ringTwist`: the twist is smooth off the wall.
* `StatementNotions.BlowDown.ringTwist_ringTwist_neg`: the opposite twist undoes it.
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace StatementNotions.BlowDown

variable {x₀ r z₀ h : ℝ} {p : ℝ × ℝ × ℝ}

/-- The phase of `n` full turns made between the heights `z₀ - h` and `z₀ + h`. -/
def twistPhase (n : ℤ) (z₀ h z : ℝ) : ℝ :=
  2 * π * n * smoothTransition (((z - z₀) / h + 1) / 2)

/-- The phase is smooth. -/
theorem contDiff_twistPhase (n : ℤ) (z₀ h : ℝ) : ContDiff ℝ ∞ (twistPhase n z₀ h) := by
  unfold twistPhase
  exact contDiff_const.mul (smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).div_const _).add contDiff_const).div_const _))

/-- Outside its levels the turns are full. -/
theorem cos_sin_twistPhase (hh : 0 < h) (n : ℤ) {z : ℝ} (hz : h ≤ |z - z₀|) :
    cos (twistPhase n z₀ h z) = 1 ∧ sin (twistPhase n z₀ h z) = 0 := by
  have key : ∀ m : ℤ, cos (2 * π * m) = 1 ∧ sin (2 * π * m) = 0 := fun m => by
    rw [mul_comm, cos_int_mul_two_pi]
    exact ⟨rfl, by rw [← mul_assoc, mul_comm (m : ℝ) 2, ← Int.cast_ofNat, ← Int.cast_mul,
      sin_int_mul_pi]⟩
  rcases le_abs'.1 hz with h' | h'
  · have e : ((z - z₀) / h + 1) / 2 ≤ 0 := by
      have := (div_le_iff₀ hh).2 (show z - z₀ ≤ -1 * h by linarith)
      linarith
    simp [twistPhase, smoothTransition.zero_of_nonpos e]
  · have e : 1 ≤ ((z - z₀) / h + 1) / 2 := by
      have := (le_div_iff₀ hh).2 (show 1 * h ≤ z - z₀ by linarith)
      linarith
    simpa [twistPhase, smoothTransition.one_of_one_le e] using key n

/-- The rotation of a point about the vertical line through `(x₀, 0)`. -/
def turnAbout (x₀ φ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + ((p.1 - x₀) * cos φ - p.2.1 * sin φ), (p.1 - x₀) * sin φ + p.2.1 * cos φ, p.2.2)

/-- Rotations keep the distance to the line. -/
theorem radius_turnAbout (x₀ φ : ℝ) (p : ℝ × ℝ × ℝ) :
    ((turnAbout x₀ φ p).1 - x₀) ^ 2 + (turnAbout x₀ φ p).2.1 ^ 2 = (p.1 - x₀) ^ 2 + p.2.1 ^ 2 := by
  simp only [turnAbout]
  linear_combination ((p.1 - x₀) ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq φ

/-- The opposite turn undoes a turn. -/
theorem turnAbout_turnAbout_neg (x₀ φ : ℝ) (p : ℝ × ℝ × ℝ) :
    turnAbout x₀ (-φ) (turnAbout x₀ φ p) = p := by
  have h := sin_sq_add_cos_sq φ
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [turnAbout, cos_neg, sin_neg]
  · linear_combination (p.1 - x₀) * h
  · linear_combination p.2.1 * h

/-- The wall of the cylinder of radius `r` and height `2 h` about `(x₀, 0, z₀)`. -/
def ringWall (x₀ r z₀ h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 - x₀) ^ 2 + p.2.1 ^ 2 = r ^ 2 ∧ |p.2.2 - z₀| ≤ h}

open Classical in
/-- The inside of the upright cylinder of radius `r` about `(x₀, 0)` makes `n` full turns between
the heights `z₀ - h` and `z₀ + h`; every other point is kept. -/
def ringTwist (x₀ r z₀ h : ℝ) (n : ℤ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2 then turnAbout x₀ (twistPhase n z₀ h p.2.2) p else p

/-- Inside the cylinder the twist is the turn by the phase of the height. -/
theorem ringTwist_of_inside (n : ℤ) (hp : (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2) :
    ringTwist x₀ r z₀ h n p = turnAbout x₀ (twistPhase n z₀ h p.2.2) p :=
  if_pos hp

/-- Beside the cylinder nothing moves. -/
theorem ringTwist_of_le_radius (n : ℤ) (hp : r ^ 2 ≤ (p.1 - x₀) ^ 2 + p.2.1 ^ 2) :
    ringTwist x₀ r z₀ h n p = p :=
  if_neg hp.not_gt

/-- Above and below the turns nothing moves. -/
theorem ringTwist_of_le_height (hh : 0 < h) (n : ℤ) (hp : h ≤ |p.2.2 - z₀|) :
    ringTwist x₀ r z₀ h n p = p := by
  unfold ringTwist
  split_ifs with hr
  · obtain ⟨hc, hs⟩ := cos_sin_twistPhase hh n hp
    simp [turnAbout, hc, hs]
  · rfl

/-- The twist keeps the heights. -/
theorem ringTwist_snd_snd (x₀ r z₀ h : ℝ) (n : ℤ) (p : ℝ × ℝ × ℝ) :
    (ringTwist x₀ r z₀ h n p).2.2 = p.2.2 := by
  unfold ringTwist
  split_ifs <;> rfl

/-- The twist keeps the distance to the axis. -/
theorem radius_ringTwist (x₀ r z₀ h : ℝ) (n : ℤ) (p : ℝ × ℝ × ℝ) :
    ((ringTwist x₀ r z₀ h n p).1 - x₀) ^ 2 + (ringTwist x₀ r z₀ h n p).2.1 ^ 2 =
      (p.1 - x₀) ^ 2 + p.2.1 ^ 2 := by
  unfold ringTwist
  split_ifs
  exacts [radius_turnAbout _ _ p, rfl]

/-- The twist keeps the wall. -/
theorem ringTwist_mem_ringWall_iff (n : ℤ) :
    ringTwist x₀ r z₀ h n p ∈ ringWall x₀ r z₀ h ↔ p ∈ ringWall x₀ r z₀ h := by
  simp only [ringWall, mem_ofPred_eq, radius_ringTwist, ringTwist_snd_snd]

/-- The opposite twist undoes the twist. -/
theorem ringTwist_ringTwist_neg (x₀ r z₀ h : ℝ) (n : ℤ) (p : ℝ × ℝ × ℝ) :
    ringTwist x₀ r z₀ h (-n) (ringTwist x₀ r z₀ h n p) = p := by
  by_cases hp : (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2
  · have hφ : ∀ z, twistPhase (-n) z₀ h z = -twistPhase n z₀ h z := fun z => by
      simp [twistPhase]
    rw [ringTwist_of_inside (-n) (by rwa [radius_ringTwist]), ringTwist_snd_snd,
      ringTwist_of_inside n hp, hφ, turnAbout_turnAbout_neg]
  · rw [ringTwist_of_le_radius n (not_lt.1 hp), ringTwist_of_le_radius _ (not_lt.1 hp)]

/-- A point at a height off the cylinder is kept by the twist near it. -/
theorem ringTwist_eventuallyEq_id (hh : 0 < h) (n : ℤ) (hp : h < |p.2.2 - z₀|) :
    ringTwist x₀ r z₀ h n =ᶠ[𝓝 p] id := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_snd.snd.sub continuous_const).abs).mem_nhds hp] with q hq
  exact ringTwist_of_le_height hh n hq.le

/-- Off the wall the twist is smooth. -/
theorem contDiffAt_ringTwist (hh : 0 < h) (n : ℤ) (hp : p ∉ ringWall x₀ r z₀ h) :
    ContDiffAt ℝ ∞ (ringTwist x₀ r z₀ h n) p := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - x₀) ^ 2 + q.2.1 ^ 2 := by fun_prop
  rcases lt_trichotomy ((p.1 - x₀) ^ 2 + p.2.1 ^ 2) (r ^ 2) with h' | h' | h'
  · have hφ := contDiff_twistPhase n z₀ h
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnAbout x₀ (twistPhase n z₀ h q.2.2) q := by
      unfold turnAbout
      fun_prop
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h'] with q hq
    exact ringTwist_of_inside n hq
  · exact contDiffAt_id.congr_of_eventuallyEq
      (ringTwist_eventuallyEq_id hh n (lt_of_not_ge fun hz => hp ⟨h', hz⟩))
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h'] with q hq
    exact ringTwist_of_le_radius n hq.le

/-- Off the wall the differential of the twist is injective. -/
theorem injective_fderiv_ringTwist (hh : 0 < h) (n : ℤ) (hp : p ∉ ringWall x₀ r z₀ h) :
    Injective (fderiv ℝ (ringTwist x₀ r z₀ h n) p) := by
  have hf := (contDiffAt_ringTwist hh n hp).differentiableAt (by simp)
  have hg := (contDiffAt_ringTwist hh (-n)
    ((ringTwist_mem_ringWall_iff n).not.2 hp)).differentiableAt (by simp)
  refine LeftInverse.injective
    (g := fderiv ℝ (ringTwist x₀ r z₀ h (-n)) (ringTwist x₀ r z₀ h n p)) fun v => ?_
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p hg hf,
    show ringTwist x₀ r z₀ h (-n) ∘ ringTwist x₀ r z₀ h n = id from
      funext (ringTwist_ringTwist_neg x₀ r z₀ h n), fderiv_id]
  rfl

/-- The twist keeps an open box round the cylinder. -/
theorem ringTwist_mem_openBox {w H : ℝ} (hr : 0 < r) (hr1 : r < 1) (hrx : r < x₀)
    (hxw : x₀ + r < w) (n : ℤ) (hp : p ∈ TangleB.openBox w H) :
    ringTwist x₀ r z₀ h n p ∈ TangleB.openBox w H := by
  by_cases h' : (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2
  · obtain ⟨-, -, -, -, h5, h6⟩ := hp
    have hz := ringTwist_snd_snd x₀ r z₀ h n p
    have hR := radius_ringTwist x₀ r z₀ h n p
    have h0 := abs_lt_of_sq_lt_sq (hR.trans_lt h' |> (le_add_of_nonneg_right
      (sq_nonneg (ringTwist x₀ r z₀ h n p).2.1)).trans_lt) hr.le
    have h1 := abs_lt_of_sq_lt_sq (hR.trans_lt h' |> (le_add_of_nonneg_left
      (sq_nonneg ((ringTwist x₀ r z₀ h n p).1 - x₀))).trans_lt) hr.le
    rw [abs_lt] at h0 h1
    exact ⟨by linarith, by linarith, by linarith, by linarith, hz ▸ h5, hz ▸ h6⟩
  · rwa [ringTwist_of_le_radius n (not_lt.1 h')]

/-- The twist of a cylinder that is moved up. -/
theorem ringTwist_add (x₀ r z₀ h : ℝ) (n : ℤ) (s : ℝ) (p : ℝ × ℝ × ℝ) :
    ringTwist x₀ r (z₀ + s) h n (p + (0, 0, s)) = ringTwist x₀ r z₀ h n p + (0, 0, s) := by
  have e : twistPhase n (z₀ + s) h (p.2.2 + s) = twistPhase n z₀ h p.2.2 := by
    rw [twistPhase, add_sub_add_right_eq_sub]
    rfl
  unfold ringTwist
  simp only [Prod.fst_add, Prod.snd_add, add_zero, e]
  split_ifs
  · exact Prod.ext (by simp [turnAbout]) (Prod.ext (by simp [turnAbout]) rfl)
  · rfl

end StatementNotions.BlowDown

end
