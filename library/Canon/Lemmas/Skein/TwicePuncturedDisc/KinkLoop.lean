/-
The curve of slope (1, 2) of the punctured torus is a simple closed curve in the cross, and the
kinked loop, its image under the plumbing immersion, changes sides of the axis four times.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.KinkPath
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingInterior

/-!
# The kinked loop: the lift is a simple closed curve, heights and sides

This file completes the description of the lift `Skein.TwicePuncturedDisc.Plumbing.kinkPath` of
the curve of slope `(1, 2)` of the punctured torus and of its image
`Skein.TwicePuncturedDisc.Plumbing.kinkCurve` under the plumbing immersion.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.kinkPath_mem_cross`: the lift stays in the cross of
  half-width `1/76`, so the squeeze of the plane onto the cross fixes it
  (`Skein.TwicePuncturedDisc.Plumbing.squeeze_kinkPath`).
* `Skein.TwicePuncturedDisc.Plumbing.isPLoop_kinkPath`: the lift is the lift of a simple closed
  curve of the punctured torus of slope `(1, 2)`.
* `Skein.TwicePuncturedDisc.Plumbing.contDiff_kinkCurve`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_mem_interior`: the kinked loop is a smooth closed
  curve in the interior of the twice-punctured disc.
* `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_zero`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_half`: the kinked loop passes through the origin
  at the parameters `0` and `1/2`; there the heights of the plumbing are `1` and `0`
  (`Skein.TwicePuncturedDisc.Plumbing.planeHeight_kinkPath_zero`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_kinkPath_half`).
* `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_apply_zero_pos`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_apply_zero_neg`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_apply_zero_pos'`,
  `Skein.TwicePuncturedDisc.Plumbing.kinkCurve_apply_zero_neg'`: the kinked loop is to the right
  of the vertical axis for the parameters of `(0, 1/4)` and `(1/2, 3/4)` and to its left for
  those of `(1/4, 1/2)` and `(3/4, 1)`.
* `Skein.TwicePuncturedDisc.Plumbing.kinkSweep_le_of_rise_ne_zero`,
  `Skein.TwicePuncturedDisc.Plumbing.abs_sin_pi_rise_le`: where a crossing has left the core of
  the band on the side of an outer foot, its angle is close to the angle of the foot, and while
  its angle changes, it is close to the core.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The lift in the cross -/

/-- The distance `3/(80π)` of the vertical lines of the lift from the centre line of the strip
is less than `1/76`. -/
theorem abs_three_div_lt : |3 / (80 * π)| < 1 / 76 := by
  have hpi := pi_gt_three
  rw [abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- One period of the curve of slope `(1, 2)` lies in the cross of half-width `1/76`. -/
theorem kinkArc_mem_cross (x : ℝ) : kinkArc x ∈ Skein.Punctured.cross (1 / 76) := by
  have hpi := pi_ne_zero
  have ha := abs_three_div_lt
  have ha' : |-(3 / (80 * π))| < 1 / 76 := by rwa [abs_neg]
  rcases le_total x (1 / 2) with h | h
  · rw [kinkArc_of_le (by linarith)]
    refine crossing_mem_cross (fun y hy => kinkSweep_of_le hy) (fun y hy => kinkSweep_of_ge hy)
      (k₀ := 0) (k₁ := 1) (a₀ := 3 / (80 * π)) (a₁ := -(3 / (80 * π))) ?_ ?_ ha ha' x
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  · rw [kinkArc_of_ge (by linarith)]
    have key := crossing_mem_cross (fun y hy => kinkSweepBack_of_le hy)
      (fun y hy => kinkSweepBack_of_ge hy) (k₀ := 1) (k₁ := 1) (a₀ := -(3 / (80 * π)))
      (a₁ := 3 / (80 * π)) (by
        push_cast
        field_simp
        ring) (by
        push_cast
        field_simp
        ring) ha' ha (x - 1)
    have := (Skein.Punctured.add_mem_cross_iff (w := 1 / 76) 0 1).2 key
    simpa using this

/-- The curve of slope `(1, 2)` lies in the cross of half-width `1/76`. -/
theorem kinkPath_mem_cross (t : ℝ) : kinkPath t ∈ Skein.Punctured.cross (1 / 76) := by
  have key := (Skein.Punctured.add_mem_cross_iff (w := 1 / 76) (round (t - 1 / 4))
    (2 * round (t - 1 / 4))).2 (kinkArc_mem_cross (2 * offInt (t - 1 / 4) + 1 / 2))
  have e : (round (t - 1 / 4) : ℝ) • ((1 : ℝ), (2 : ℝ)) =
      (((round (t - 1 / 4) : ℤ) : ℝ), (((2 * round (t - 1 / 4) : ℤ)) : ℝ)) := by
    ext
    · simp
    · simp [mul_comm]
  rw [kinkPath, periodize, e]
  exact key

/-- The squeeze of the plane onto the cross fixes the curve of slope `(1, 2)`. -/
theorem squeeze_kinkPath (t : ℝ) : Skein.Punctured.squeeze (5 / 76) (kinkPath t) = kinkPath t :=
  Skein.Punctured.squeeze_eq_self (by norm_num) (by norm_num) (by
    have h := kinkPath_mem_cross t
    norm_num at h ⊢
    exact h)

/-- The curve of slope `(1, 2)` lies in the union of the band and the strip. -/
theorem kinkPath_mem (t : ℝ) : kinkPath t ∈ band ∪ strip :=
  mem_band_union_strip_of_mem_cross (kinkPath_mem_cross t)

/-! ### The kinked loop is a smooth closed curve of the twice-punctured disc -/

/-- The kinked loop is smooth. -/
theorem contDiff_kinkCurve : ContDiff ℝ ∞ kinkCurve :=
  contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_planeMap (kinkPath_mem t)).comp t contDiff_kinkPath.contDiffAt

/-- The kinked loop lies in the interior of the twice-punctured disc. -/
theorem kinkCurve_mem_interior (t : ℝ) :
    kinkCurve t ∈ TopologicalSpace.Opens.interior twicePuncturedDisc :=
  planeMap_mem_interior (kinkPath_mem t)

/-- The height of the plumbing along the curve of slope `(1, 2)` is smooth. -/
theorem contDiff_planeHeight_kinkPath : ContDiff ℝ ∞ fun t => planeHeight (kinkPath t) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_planeHeight (kinkPath_mem t)).comp t contDiff_kinkPath.contDiffAt

/-- The height of the plumbing along the curve of slope `(1, 2)` has period `1`. -/
theorem planeHeight_kinkPath_add_one (t : ℝ) :
    planeHeight (kinkPath (t + 1)) = planeHeight (kinkPath t) := by
  rw [kinkPath_add_one]
  simpa using planeHeight_add (kinkPath t) 1 2

/-! ### The lift is a simple closed curve -/

/-- The velocity of one period of the curve of slope `(1, 2)` vanishes nowhere. -/
theorem deriv_kinkArc_ne_zero (x : ℝ) : deriv kinkArc x ≠ 0 := by
  rcases lt_or_ge x (1 / 2) with h | h
  · have e : kinkArc =ᶠ[𝓝 x] crossing kinkSweep := by
      filter_upwards [Iio_mem_nhds (show x < 1 - 7 / 400 by linarith)] with y hy
      exact kinkArc_of_le (le_of_lt hy)
    rw [e.deriv_eq]
    exact deriv_crossing_ne_zero (contDiff_kinkSweep.differentiable (by simp))
      (fun y hy => (deriv_kinkSweep_pos hy).ne') x
  · have e : kinkArc =ᶠ[𝓝 x] fun y => crossing kinkSweepBack (y - 1) + (0, 1) := by
      filter_upwards [Ioi_mem_nhds (show 7 / 400 < x by linarith)] with y hy
      exact kinkArc_of_ge (le_of_lt hy)
    rw [e.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact deriv_crossing_ne_zero (contDiff_kinkSweepBack.differentiable (by simp))
      (fun y hy => (deriv_kinkSweepBack_neg hy).ne) (x - 1)

/-- A point of the first crossing and a point of the second crossing never differ by a lattice
vector: their angles differ by more than `0` and less than a full turn. -/
theorem crossing_kinkSweep_sub_notMem_lattice {x y : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x < 1 / 2)
    (hy : -(1 / 2) ≤ y) (hy' : y < 1 / 2) :
    crossing kinkSweep x - crossing kinkSweepBack y ∉ Skein.Punctured.lattice := by
  intro hl
  obtain ⟨m, n, hm, hn⟩ := Skein.Punctured.Cell.mem_lattice_iff.1 hl
  have hrise : rise x = rise y := by
    refine rise_eq_of_sub_eq_intCast hx hx' hy hy' (n := n) ?_
    rw [hn, crossing, crossing]
    simp
  have hpi := pi_pos
  have e : (m : ℝ) = (kinkSweep x - kinkSweepBack y) / (2 * π) := by
    rw [hm, crossing, crossing, hrise]
    simp only [Prod.fst_sub]
    ring
  have h1 := kinkSweep_mem x
  have h2 := kinkSweepBack_mem y
  have h5 : m < 0 := by
    have : (m : ℝ) < ((0 : ℤ) : ℝ) := by
      rw [e, div_lt_iff₀ (by positivity)]
      push_cast
      linarith [h1.2, h2.1]
    exact_mod_cast this
  have h6 : -1 < m := by
    have : ((-1 : ℤ) : ℝ) < (m : ℝ) := by
      rw [e, lt_div_iff₀ (by positivity)]
      push_cast
      linarith [h1.1, h2.2]
    exact_mod_cast this
  omega

/-- Two points of one period of the curve of slope `(1, 2)` differ by a lattice vector only if
they coincide. -/
theorem eq_of_kinkArc_sub_mem_lattice {x y : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x < 3 / 2)
    (hy : -(1 / 2) ≤ y) (hy' : y < 3 / 2)
    (hl : kinkArc x - kinkArc y ∈ Skein.Punctured.lattice) : x = y := by
  have hpi := pi_gt_three
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Skein.Punctured.lattice :=
    Skein.Punctured.Cell.mem_lattice_iff.2 ⟨0, 1, by simp, by simp⟩
  have hr : ∀ a b, |kinkSweep a - kinkSweep b| < 2 * π := fun a b => by
    have h1 := kinkSweep_mem a
    have h2 := kinkSweep_mem b
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hr' : ∀ a b, |kinkSweepBack a - kinkSweepBack b| < 2 * π := fun a b => by
    have h1 := kinkSweepBack_mem a
    have h2 := kinkSweepBack_mem b
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases lt_or_ge x (1 / 2) with h | h <;> rcases lt_or_ge y (1 / 2) with h' | h'
  · rw [kinkArc_of_le (by linarith), kinkArc_of_le (by linarith)] at hl
    exact eq_of_crossing_sub_mem_lattice (fun _ _ => eq_of_kinkSweep_eq) hr hx h hy h' hl
  · rw [kinkArc_of_le (by linarith), kinkArc_of_ge (by linarith)] at hl
    refine absurd ?_ (crossing_kinkSweep_sub_notMem_lattice hx h (y := y - 1) (by linarith)
      (by linarith))
    have := Skein.Punctured.lattice.add_mem hl h01
    convert this using 1
    abel
  · rw [kinkArc_of_ge (by linarith), kinkArc_of_le (by linarith)] at hl
    refine absurd ?_ (crossing_kinkSweep_sub_notMem_lattice hy h' (y := x - 1) (by linarith)
      (by linarith))
    have := Skein.Punctured.lattice.add_mem (Skein.Punctured.lattice.neg_mem hl) h01
    convert this using 1
    abel
  · rw [kinkArc_of_ge (by linarith), kinkArc_of_ge (by linarith)] at hl
    have h2 : crossing kinkSweepBack (x - 1) - crossing kinkSweepBack (y - 1) ∈
        Skein.Punctured.lattice := by
      convert hl using 1
      abel
    have := eq_of_crossing_sub_mem_lattice (fun _ _ => eq_of_kinkSweepBack_eq) hr'
      (by linarith) (by linarith) (by linarith) (by linarith) h2
    linarith

/-- The lift of a simple closed curve of the punctured torus remains one after a shift of the
parameter. -/
theorem isPLoop_comp_sub_const {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : Skein.Punctured.IsPLoop c w)
    (a : ℝ) : Skein.Punctured.IsPLoop (fun s => c (s - a)) w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨h1.comp (contDiff_id.sub contDiff_const), fun s => ?_, fun s => ?_, fun s => h4 _,
    fun s s' h => ?_⟩
  · have := h2 (s - a)
    rwa [show s - a + 1 = s + 1 - a by ring] at this
  · rw [deriv_comp_sub_const]
    exact h3 _
  · obtain ⟨k, hk⟩ := h5 _ _ h
    exact ⟨k, by linarith⟩

/-- **The curve of slope `(1, 2)`** is the lift of a simple closed curve of the punctured torus
which advances by the vector `(1, 2)` in a period. -/
theorem isPLoop_kinkPath : Skein.Punctured.IsPLoop kinkPath (1, 2) := by
  have hc : ∀ y : ℝ, -1 + 207 / 800 < y → y < -(207 / 800) →
      kinkArc (2 * (y + 1) + 1 / 2) =
        kinkArc (2 * y + 1 / 2) + ((((1, 2) : ℤ × ℤ).1 : ℝ), (((1, 2) : ℤ × ℤ).2 : ℝ)) := by
    intro y h h'
    rw [kinkArc_continuation y h h']
    simp
  have hd : ∀ y : ℝ, -(1 / 2) ≤ y → y < 1 / 2 →
      deriv (fun y => kinkArc (2 * y + 1 / 2)) y ≠ 0 := by
    intro y _ _
    have hk : HasDerivAt kinkArc (deriv kinkArc (2 * y + 1 / 2)) (2 * y + 1 / 2) :=
      (contDiff_kinkArc.differentiable (by simp) _).hasDerivAt
    have hin : HasDerivAt (fun y : ℝ => 2 * y + 1 / 2) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul 2).add_const (1 / 2)
    have := (hk.scomp y hin).deriv
    rw [show (fun y => kinkArc (2 * y + 1 / 2)) = kinkArc ∘ fun y => 2 * y + 1 / 2 from rfl, this]
    exact smul_ne_zero two_ne_zero (deriv_kinkArc_ne_zero _)
  have h := isPLoop_periodize (c := fun y => kinkArc (2 * y + 1 / 2)) (w := (1, 2))
    (r := 207 / 800) (by norm_num) (by norm_num) hc
    (contDiff_kinkArc.comp ((contDiff_const.mul contDiff_id).add contDiff_const)) hd
    (fun y _ _ => Skein.Punctured.not_mem_lattice_of_mem_cross (by norm_num)
      (kinkArc_mem_cross _))
    (fun y y' h1 h2 h3 h4 hl => by
      have := eq_of_kinkArc_sub_mem_lattice (by linarith) (by linarith) (by linarith)
        (by linarith) hl
      linarith)
  have e : (fun s => periodize (fun y => kinkArc (2 * y + 1 / 2))
      ((((1, 2) : ℤ × ℤ).1 : ℝ), (((1, 2) : ℤ × ℤ).2 : ℝ)) (s - 1 / 4)) = kinkPath := by
    funext s
    simp [kinkPath]
  rw [← e]
  exact isPLoop_comp_sub_const h (1 / 4)

/-! ### The double point -/

/-- At the parameter `0` the kinked loop is at the origin, the double point of the figure-eight
curve. -/
theorem kinkCurve_zero : kinkCurve 0 = !₂[0, 0] := by
  rw [kinkCurve_of_abs_lt (by norm_num), mul_zero, kinkSweep_zero, rise_of_sq_le (by norm_num)]
  simp [foldX, foldY]

/-- At the parameter `1/2` the kinked loop is at the origin again. -/
theorem kinkCurve_half : kinkCurve (1 / 2) = !₂[0, 0] := by
  have h3 : sin (3 * π) = 0 := by
    rw [show 3 * π = π + 2 * π by ring, sin_add_two_pi, sin_pi]
  rw [kinkCurve_of_abs_sub_lt (by norm_num), show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
    kinkSweepBack_zero, rise_of_sq_le (by norm_num)]
  simp [foldX, foldY, h3]

/-- At the parameter `0` the curve of slope `(1, 2)` is on the upper sheet of the plumbing. -/
theorem planeHeight_kinkPath_zero : planeHeight (kinkPath 0) = 1 := by
  rw [kinkPath_eq (by norm_num) (by norm_num), mul_zero, kinkArc_of_le (by norm_num),
    planeHeight_crossing kinkSweep (by norm_num), kinkSweep_zero,
    show 2 * π = 0 + 2 * π by ring, lift_add_two_pi, lift_zero]

/-- At the parameter `1/2` the curve of slope `(1, 2)` is on the lower sheet of the plumbing. -/
theorem planeHeight_kinkPath_half : planeHeight (kinkPath (1 / 2)) = 0 := by
  have h2 := planeHeight_add (crossing kinkSweepBack 0) 0 1
  rw [Int.cast_zero, Int.cast_one] at h2
  rw [kinkPath_eq (by norm_num) (by norm_num), kinkArc_of_ge (by norm_num),
    show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, h2,
    planeHeight_crossing kinkSweepBack (by norm_num), kinkSweepBack_zero,
    show 3 * π = π + 2 * π by ring, lift_add_two_pi, lift_pi]

/-! ### The sides of the vertical axis -/

/-- The first coordinate of the fold is positive exactly when the sine of the angle is. -/
theorem foldX_pos_iff {μ ϑ : ℝ} : 0 < foldX μ ϑ ↔ 0 < sin ϑ := by
  have hK : 0 < 10 / 3 * nrm μ / nrm (sin ϑ) :=
    div_pos (mul_pos (by norm_num) (nrm_pos μ)) (nrm_pos _)
  rw [show foldX μ ϑ = 10 / 3 * nrm μ / nrm (sin ϑ) * sin ϑ by rw [foldX]; ring]
  exact mul_pos_iff_of_pos_left hK

/-- The first coordinate of the fold is negative exactly when the sine of the angle is. -/
theorem foldX_neg_iff {μ ϑ : ℝ} : foldX μ ϑ < 0 ↔ sin ϑ < 0 := by
  have hK : 0 < 10 / 3 * nrm μ / nrm (sin ϑ) :=
    div_pos (mul_pos (by norm_num) (nrm_pos μ)) (nrm_pos _)
  rw [show foldX μ ϑ = 10 / 3 * nrm μ / nrm (sin ϑ) * sin ϑ by rw [foldX]; ring]
  constructor
  · intro h
    by_contra h0
    nlinarith [mul_nonneg hK.le (not_lt.1 h0)]
  · intro h
    nlinarith [mul_pos hK (neg_pos.2 h)]

/-- The sine of the angle of the first crossing is positive exactly after the double point. -/
theorem sin_kinkSweep_pos_iff {x : ℝ} : 0 < sin (kinkSweep x) ↔ 0 < x := by
  have hpi := pi_gt_three
  have h1 := kinkSweep_mem x
  rw [← sin_sub_two_pi]
  constructor
  · intro h
    by_contra h0
    have h2 : ¬2 * π < kinkSweep x := fun h2 => h0 (two_pi_lt_kinkSweep_iff.1 h2)
    exact absurd h (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
  · intro h
    have h2 := two_pi_lt_kinkSweep_iff.2 h
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The sine of the angle of the first crossing is negative exactly before the double point. -/
theorem sin_kinkSweep_neg_iff {x : ℝ} : sin (kinkSweep x) < 0 ↔ x < 0 := by
  have hpi := pi_gt_three
  have h1 := kinkSweep_mem x
  rw [← sin_sub_two_pi]
  constructor
  · intro h
    by_contra h0
    have h2 : ¬kinkSweep x < 2 * π := fun h2 => h0 (kinkSweep_lt_two_pi_iff.1 h2)
    exact absurd h (not_lt.2 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  · intro h
    have h2 := kinkSweep_lt_two_pi_iff.2 h
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- The sine of the angle of the second crossing is the opposite of that of the first crossing
run backwards. -/
theorem sin_kinkSweepBack (x : ℝ) : sin (kinkSweepBack x) = -sin (kinkSweep (-x)) := by
  rw [kinkSweepBack, add_comm, sin_add_pi]

/-- On an arch of base angle `b` the sine of the angle is positive exactly before the top. -/
theorem sin_arch_pos_iff {b w : ℝ} (hb : 0 < b) (hb' : b < π) (hw : |w| < 1) :
    0 < sin (-(b * turn (sin (π * w)))) ↔ w < 0 := by
  have hpi := pi_pos
  have hw' := abs_lt.1 hw
  have h1 := turn_le_one (sin (π * w))
  have h2 := neg_one_le_turn (sin (π * w))
  constructor
  · intro h
    by_contra h0
    have h3 : 0 ≤ sin (π * w) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have h4 := turn_nonneg h3
    exact absurd h (not_lt.2 (sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)))
  · intro h
    have h3 : sin (π * w) < 0 := sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    have h4 : 0 < turn (-sin (π * w)) := turn_pos_iff.2 (by linarith)
    rw [turn_neg] at h4
    exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- On an arch of base angle `b` the sine of the angle is negative exactly after the top. -/
theorem sin_arch_neg_iff {b w : ℝ} (hb : 0 < b) (hb' : b < π) (hw : |w| < 1) :
    sin (-(b * turn (sin (π * w)))) < 0 ↔ 0 < w := by
  have h := sin_arch_pos_iff hb hb' (w := -w) (by rwa [abs_neg])
  have e : sin (-(b * turn (sin (π * -w)))) = -sin (-(b * turn (sin (π * w)))) := by
    rw [mul_neg, sin_neg (π * w), turn_neg, mul_neg, neg_neg, sin_neg, neg_neg]
  rwa [e, neg_pos, neg_lt_zero] at h

/-- **The first half of the small loop**, from the double point to the top of the inner arch,
is to the right of the vertical axis. -/
theorem kinkCurve_apply_zero_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    0 < kinkCurve t 0 := by
  rcases lt_or_ge t (1 / 8) with h | h
  · rw [kinkCurve_of_abs_lt (abs_lt.2 ⟨by linarith [ht.1], h⟩)]
    change 0 < foldX _ _
    rw [foldX_pos_iff, sin_kinkSweep_pos_iff]
    linarith [ht.1]
  · rw [kinkCurve_of_mem_Ioo_left (by linarith) (by linarith [ht.2])]
    change 0 < foldX _ _
    rw [foldX_pos_iff, sin_arch_pos_iff (by norm_num) (by linarith [pi_gt_three])
      (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩)]
    linarith [ht.2]

/-- **The second half of the small loop**, from the top of the inner arch back to the double
point, is to the left of the vertical axis. -/
theorem kinkCurve_apply_zero_neg {t : ℝ} (ht : t ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) :
    kinkCurve t 0 < 0 := by
  rcases lt_or_ge t (2 / 5) with h | h
  · rw [kinkCurve_of_mem_Ioo_left (by linarith [ht.1]) (by linarith)]
    change foldX _ _ < 0
    rw [foldX_neg_iff, sin_arch_neg_iff (by norm_num) (by linarith [pi_gt_three])
      (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩)]
    linarith [ht.1]
  · rw [kinkCurve_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩)]
    change foldX _ _ < 0
    rw [foldX_neg_iff, sin_kinkSweepBack, neg_lt_zero, sin_kinkSweep_pos_iff]
    linarith [ht.2]

/-- **The first half of the big loop**, from the double point to the top of the outer arch, is
to the right of the vertical axis. -/
theorem kinkCurve_apply_zero_pos' {t : ℝ} (ht : t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4)) :
    0 < kinkCurve t 0 := by
  rcases lt_or_ge t (5 / 8) with h | h
  · rw [kinkCurve_of_abs_sub_lt (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩)]
    change 0 < foldX _ _
    rw [foldX_pos_iff, sin_kinkSweepBack, neg_pos, sin_kinkSweep_neg_iff]
    linarith [ht.1]
  · rw [kinkCurve_of_mem_Ioo_right (by linarith) (by linarith [ht.2])]
    change 0 < foldX _ _
    rw [foldX_pos_iff, sin_arch_pos_iff (by norm_num) (by linarith [pi_gt_three])
      (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩)]
    linarith [ht.2]

/-- **The second half of the big loop**, from the top of the outer arch back to the double
point, is to the left of the vertical axis. -/
theorem kinkCurve_apply_zero_neg' {t : ℝ} (ht : t ∈ Set.Ioo (3 / 4 : ℝ) 1) :
    kinkCurve t 0 < 0 := by
  rcases lt_or_ge t (9 / 10) with h | h
  · rw [kinkCurve_of_mem_Ioo_right (by linarith [ht.1]) (by linarith)]
    change foldX _ _ < 0
    rw [foldX_neg_iff, sin_arch_neg_iff (by norm_num) (by linarith [pi_gt_three])
      (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩)]
    linarith [ht.1]
  · have e : kinkCurve t = kinkCurve (t - 1) := by
      rw [← kinkCurve_add_one (t - 1), sub_add_cancel]
    rw [e, kinkCurve_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩)]
    change foldX _ _ < 0
    rw [foldX_neg_iff, sin_kinkSweep_neg_iff]
    linarith [ht.2]

/-! ### The crossings next to the double point and next to the feet -/

/-- After the double point the angle of the first crossing is at least `2π`. -/
theorem two_pi_le_kinkSweep {x : ℝ} (h : 0 ≤ x) : 2 * π ≤ kinkSweep x := by
  rw [← kinkSweep_zero]
  exact monotone_kinkSweep h

/-- Before the double point the angle of the first crossing is at most `2π`. -/
theorem kinkSweep_le_two_pi {x : ℝ} (h : x ≤ 0) : kinkSweep x ≤ 2 * π := by
  rw [← kinkSweep_zero]
  exact monotone_kinkSweep h

/-- Where the first crossing is below the core of the band, its angle is within `7/120` of the
angle `π + 19/40` of the outer foot from which it comes. -/
theorem kinkSweep_le_of_rise_ne_zero {x : ℝ} (hx : x ≤ 0) (h : rise x ≠ 0) :
    kinkSweep x ≤ π + 8 / 15 := by
  have hpi := pi_lt_d2
  have hpi' := pi_gt_three
  have h1 : 24 / 25 < (80 * x) ^ 2 := by
    by_contra h0
    exact h (rise_of_sq_le (not_lt.1 h0))
  have h2 : 80 * x < -(979 / 1000) := by
    by_contra h0
    nlinarith
  rcases le_or_gt x (-(1 / 80)) with h3 | h3
  · rw [kinkSweep_of_le h3]
    linarith
  · rw [kinkSweep_eq_sweep_of_le (by linarith)]
    have h4 := abs_sweep_sub_le' (π + 19 / 40) (3 * π - 19 / 40) hx h3.le
    have h5 : |3 * π - 19 / 40 - (π + 19 / 40)| = 2 * π - 19 / 20 := by
      rw [abs_of_pos (by linarith)]
      ring
    rw [h5] at h4
    have h6 := (abs_le.1 h4).2
    have h7 : (2 * π - 19 / 20) / 2 * (1 + 80 * x) ≤ 2675 / 1000 * (21 / 1000) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith

/-- Before the double point the angle of the second crossing is at least `3π`. -/
theorem three_pi_le_kinkSweepBack {x : ℝ} (h : x ≤ 0) : 3 * π ≤ kinkSweepBack x := by
  have := two_pi_le_kinkSweep (x := -x) (by linarith)
  rw [kinkSweepBack]
  linarith

/-- After the double point the angle of the second crossing is at most `3π`. -/
theorem kinkSweepBack_le_three_pi {x : ℝ} (h : 0 ≤ x) : kinkSweepBack x ≤ 3 * π := by
  have := kinkSweep_le_two_pi (x := -x) (by linarith)
  rw [kinkSweepBack]
  linarith

/-- Where the second crossing is above the core of the band, its angle is within `7/120` of the
angle `2π + 19/40` of the outer foot to which it goes. -/
theorem kinkSweepBack_le_of_rise_ne_zero {x : ℝ} (hx : 0 ≤ x) (h : rise x ≠ 0) :
    kinkSweepBack x ≤ 2 * π + 8 / 15 := by
  have := kinkSweep_le_of_rise_ne_zero (x := -x) (by linarith) (by rwa [rise_neg, neg_ne_zero])
  rw [kinkSweepBack]
  linarith

/-- Above the core of the band the transverse offset of a crossing is nonnegative. -/
theorem sin_pi_rise_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ sin (π * rise x) := by
  have hpi := pi_pos
  have h2 := rise_nonneg h0
  have h3 := abs_rise_le x
  rw [abs_of_nonneg h2, abs_of_nonneg h0] at h3
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

/-- Below the core of the band the transverse offset of a crossing is nonpositive. -/
theorem sin_pi_rise_nonpos {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) : sin (π * rise x) ≤ 0 := by
  have := sin_pi_rise_nonneg (x := -x) (by linarith) (by linarith)
  rwa [rise_neg, mul_neg, sin_neg, neg_nonneg] at this

/-- While the angle of a crossing changes, its transverse offset is at most `1/1000`. -/
theorem abs_sin_pi_rise_le {x : ℝ} (h : |x| ≤ 1 / 80) :
    |1 / 40 * sin (π * rise x)| ≤ 1 / 1000 := by
  have hpi := pi_lt_d2
  have hpi' := pi_pos
  have h1 := abs_sin_le_abs (x := π * rise x)
  have h2 := (abs_rise_le x).trans h
  rw [abs_mul, abs_of_pos hpi'] at h1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
  nlinarith [abs_nonneg (rise x), abs_nonneg (sin (π * rise x))]

end Skein.TwicePuncturedDisc.Plumbing
