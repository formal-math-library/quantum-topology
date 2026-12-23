/-
Explicit space curves used to build examples of tangles: the strands of a helix (vertical
strands, half twists, full twists), a strand with a hump, and horizontal round circles, with
their velocities, injectivity and position. Nothing here depends on the definition of a tangle.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set
open scoped ContDiff

namespace TangleB

/-- The strand that winds around the vertical axis through `(c, 0)` at distance `|r|`, with
angular speed `a`, while it descends at constant speed from height `h` to height `0`. For
`r = 0` it is the vertical segment over the point `(c, 0)`. -/
noncomputable def helixStrand (c r h a : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (c + r * Real.cos (a * t), r * Real.sin (a * t), h * (1 - t))

/-- A helix strand is smooth. -/
theorem helixStrand_contDiff (c r h a : ℝ) : ContDiff ℝ ∞ (helixStrand c r h a) := by
  unfold helixStrand
  fun_prop

/-- The velocity of a helix strand. -/
theorem helixStrand_hasDerivAt (c r h a t : ℝ) :
    HasDerivAt (helixStrand c r h a)
      (-(r * a * Real.sin (a * t)), r * a * Real.cos (a * t), -h) t := by
  have h1 : HasDerivAt (fun t : ℝ => c + r * Real.cos (a * t)) (-(r * a * Real.sin (a * t))) t :=
    ((((hasDerivAt_id' t).const_mul a).cos.const_mul r).const_add c).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => r * Real.sin (a * t)) (r * a * Real.cos (a * t)) t :=
    (((hasDerivAt_id' t).const_mul a).sin.const_mul r).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of a helix strand, as a derivative. -/
theorem deriv_helixStrand (c r h a t : ℝ) :
    deriv (helixStrand c r h a) t = (-(r * a * Real.sin (a * t)), r * a * Real.cos (a * t), -h) :=
  (helixStrand_hasDerivAt c r h a t).deriv

/-- A descending helix strand is nowhere stationary. -/
theorem deriv_helixStrand_ne_zero (c r a t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (helixStrand c r h a) t ≠ 0 := by
  rw [deriv_helixStrand]
  intro h0
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp at this
  exact hh this

/-- Two points of descending helix strands that coincide have the same parameter. -/
theorem helixStrand_eq_param {c r c' r' a a' h s t : ℝ} (hh : h ≠ 0)
    (hst : helixStrand c r h a s = helixStrand c' r' h a' t) : s = t := by
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [helixStrand] at hz
  have h2 : 1 - s = 1 - t := mul_left_cancel₀ hh hz
  linarith

/-- Two helix strands around the same axis with the same angular speed and distinct signed
radii are disjoint. -/
theorem helixStrand_ne {c r r' a h : ℝ} (hh : h ≠ 0) (hr : r ≠ r') (s t : ℝ) :
    helixStrand c r h a s ≠ helixStrand c r' h a t := by
  intro hst
  have hs : s = t := helixStrand_eq_param hh hst
  subst hs
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
  simp only [helixStrand] at hx hy
  have hd : r - r' ≠ 0 := sub_ne_zero.mpr hr
  have hc : Real.cos (a * s) = 0 := by
    have : (r - r') * Real.cos (a * s) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hd
  have hsn : Real.sin (a * s) = 0 := by
    have : (r - r') * Real.sin (a * s) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hd
  have := Real.sin_sq_add_cos_sq (a * s)
  rw [hc, hsn] at this
  norm_num at this

/-- Between its end points a helix strand stays in the open box `(0, w) × (-1, 1) × (0, h)`, when
the disc of radius `|r|` around its axis lies inside the box. -/
theorem helixStrand_mem_box {c r w h a t : ℝ} (hh : 0 < h) (hl : |r| < c) (hr : c + |r| < w)
    (hr1 : |r| < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (helixStrand c r h a t).1 ∧ (helixStrand c r h a t).1 < w ∧
      -1 < (helixStrand c r h a t).2.1 ∧ (helixStrand c r h a t).2.1 < 1 ∧
      0 < (helixStrand c r h a t).2.2 ∧ (helixStrand c r h a t).2.2 < h := by
  have hc : |r * Real.cos (a * t)| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _)
  have hs : |r * Real.sin (a * t)| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)
  have hc' := abs_le.mp hc
  have hs' := abs_le.mp hs
  obtain ⟨ht0, ht1⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [helixStrand]
  · linarith
  · linarith
  · linarith
  · linarith
  · exact mul_pos hh (by linarith)
  · nlinarith

/-- The initial point of a helix strand. -/
theorem helixStrand_zero (c r h a : ℝ) : helixStrand c r h a 0 = (c + r, 0, h) := by
  simp [helixStrand]

/-- The final point of a helix strand. -/
theorem helixStrand_one (c r h a : ℝ) :
    helixStrand c r h a 1 = (c + r * Real.cos a, r * Real.sin a, 0) := by
  simp [helixStrand]

/-- The strand in the plane `y = 0` that descends from `(x, 0, h)` to `(x, 0, 0)` along an
S-shaped curve: it first runs down, then up again, then down. -/
noncomputable def humpStrand (x b h : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (x + b * Real.sin (2 * Real.pi * t), 0,
    h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))

/-- A hump strand is smooth. -/
theorem humpStrand_contDiff (x b h : ℝ) : ContDiff ℝ ∞ (humpStrand x b h) := by
  unfold humpStrand
  fun_prop

/-- The velocity of a hump strand. -/
theorem humpStrand_hasDerivAt (x b h t : ℝ) :
    HasDerivAt (humpStrand x b h)
      (b * (2 * Real.pi) * Real.cos (2 * Real.pi * t), 0,
        -h - h / 2 * (2 * Real.pi) * Real.cos (2 * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + b * Real.sin (2 * Real.pi * t))
      (b * (2 * Real.pi) * Real.cos (2 * Real.pi * t)) t :=
    ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.const_mul b).const_add x).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))
      (-h - h / 2 * (2 * Real.pi) * Real.cos (2 * Real.pi * t)) t :=
    ((((hasDerivAt_id' t).const_sub 1).const_mul h).sub
      (((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.const_mul (h / 2))).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk h3)

/-- The velocity of a hump strand, as a derivative. -/
theorem deriv_humpStrand (x b h t : ℝ) :
    deriv (humpStrand x b h) t = (b * (2 * Real.pi) * Real.cos (2 * Real.pi * t), 0,
      -h - h / 2 * (2 * Real.pi) * Real.cos (2 * Real.pi * t)) :=
  (humpStrand_hasDerivAt x b h t).deriv

/-- A hump strand of non-zero amplitude and height is nowhere stationary. -/
theorem deriv_humpStrand_ne_zero (x t : ℝ) {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    deriv (humpStrand x b h) t ≠ 0 := by
  rw [deriv_humpStrand]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' (mul_ne_zero hb (by positivity))
    · exact h'
  rw [hc] at hz
  apply hh
  linarith

/-- A hump strand of non-zero amplitude and height is injective. -/
theorem humpStrand_injective (x : ℝ) {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    Function.Injective (humpStrand x b h) := by
  intro s t hst
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  simp only [humpStrand] at hx hz
  have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    have : b * Real.sin (2 * Real.pi * s) = b * Real.sin (2 * Real.pi * t) := by linarith
    exact mul_left_cancel₀ hb this
  rw [hsin] at hz
  have : h * (1 - s) = h * (1 - t) := by linarith
  have := mul_left_cancel₀ hh this
  linarith

/-- The initial point of a hump strand. -/
theorem humpStrand_zero (x b h : ℝ) : humpStrand x b h 0 = (x, 0, h) := by
  simp [humpStrand]

/-- The final point of a hump strand. -/
theorem humpStrand_one (x b h : ℝ) : humpStrand x b h 1 = (x, 0, 0) := by
  simp [humpStrand]

/-- Between its end points a hump strand stays in the open box `(0, w) × (-1, 1) × (0, h)`, when
its amplitude `|b|` is smaller than the distance of `x` to the sides of the box. -/
theorem humpStrand_mem_box {x b w h t : ℝ} (hh : 0 < h) (hl : |b| < x) (hr : x + |b| < w)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (humpStrand x b h t).1 ∧ (humpStrand x b h t).1 < w ∧
      -1 < (humpStrand x b h t).2.1 ∧ (humpStrand x b h t).2.1 < 1 ∧
      0 < (humpStrand x b h t).2.2 ∧ (humpStrand x b h t).2.2 < h := by
  obtain ⟨ht0, ht1⟩ := ht
  have hpi := Real.pi_pos
  have hs : |b * Real.sin (2 * Real.pi * t)| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one _)
  have hs' := abs_le.mp hs
  have hle := Real.sin_le_one (2 * Real.pi * t)
  have hge := Real.neg_one_le_sin (2 * Real.pi * t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [humpStrand]
  · linarith
  · linarith
  · norm_num
  · norm_num
  · rcases lt_or_ge t (1 / 2) with h2 | h2
    · nlinarith
    · have hneg : Real.sin (2 * Real.pi * t) ≤ 0 := by
        have : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t - 2 * Real.pi) := by
          rw [Real.sin_sub_two_pi]
        rw [this]
        apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith
      nlinarith
  · rcases lt_or_ge (1 / 2) t with h2 | h2
    · nlinarith
    · have hpos : 0 ≤ Real.sin (2 * Real.pi * t) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
      nlinarith

/-- The horizontal round circle of radius `r` around the point `(c, 0, z)`, run through once
counterclockwise, seen from above, by the parameter `t ∈ [0, 1]`. -/
noncomputable def ringCurve (c r z : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  fun t => (c + r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t), z)

/-- A round circle is smooth. -/
theorem ringCurve_contDiff (c r z : ℝ) : ContDiff ℝ ∞ (ringCurve c r z) := by
  unfold ringCurve
  fun_prop

/-- A round circle is `1`-periodic. -/
theorem ringCurve_periodic (c r z : ℝ) : Function.Periodic (ringCurve c r z) 1 := by
  intro t
  simp only [ringCurve, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a round circle. -/
theorem deriv_ringCurve (c r z t : ℝ) :
    deriv (ringCurve c r z) t =
      (-(r * (2 * Real.pi) * Real.sin (2 * Real.pi * t)),
        r * (2 * Real.pi) * Real.cos (2 * Real.pi * t), 0) := by
  have h1 : HasDerivAt (fun t : ℝ => c + r * Real.cos (2 * Real.pi * t))
      (-(r * (2 * Real.pi) * Real.sin (2 * Real.pi * t))) t :=
    ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos.const_mul r).const_add c).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun t : ℝ => r * Real.sin (2 * Real.pi * t))
      (r * (2 * Real.pi) * Real.cos (2 * Real.pi * t)) t :=
    (((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.const_mul r).congr_deriv (by ring)
  have h3 : HasDerivAt (fun _ : ℝ => z) 0 t := hasDerivAt_const t z
  exact (h1.prodMk (h2.prodMk h3)).deriv

/-- A round circle of non-zero radius is nowhere stationary. -/
theorem deriv_ringCurve_ne_zero (c z t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (ringCurve c r z) t ≠ 0 := by
  rw [deriv_ringCurve]
  intro h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  simp only [Prod.fst_zero, Prod.snd_zero] at hx hy
  have hk : r * (2 * Real.pi) ≠ 0 := mul_ne_zero hr (by positivity)
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    have : r * (2 * Real.pi) * Real.sin (2 * Real.pi * t) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hk
  have hc : Real.cos (2 * Real.pi * t) = 0 := (mul_eq_zero.mp hy).resolve_left hk
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hc, hs] at this
  norm_num at this

/-- A round circle of non-zero radius is injective on a period. -/
theorem ringCurve_injOn (c z : ℝ) {r : ℝ} (hr : r ≠ 0) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (hst : ringCurve c r z s = ringCurve c r z t) : s = t := by
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
  simp only [ringCurve] at hx hy
  have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
    have : r * Real.cos (2 * Real.pi * s) = r * Real.cos (2 * Real.pi * t) := by linarith
    exact mul_left_cancel₀ hr this
  have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := mul_left_cancel₀ hr hy
  have hang : ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa using hcos) (by simpa using hsin)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
  have hpi := Real.pi_pos
  have hk' : s - t = k := by
    have : 2 * Real.pi * (s - t) = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have h1 : (k : ℝ) < 1 := by rw [← hk']; linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by rw [← hk']; linarith [hs.1, ht.2]
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0] at hk'
  simp at hk'
  linarith

/-- A horizontal round circle stays in the open box `(0, w) × (-1, 1) × (0, h)`, when the disc
of radius `|r|` around its centre lies inside the box. -/
theorem ringCurve_mem_box {c r z w h : ℝ} (t : ℝ) (hl : |r| < c) (hr : c + |r| < w)
    (hr1 : |r| < 1) (hz : 0 < z) (hzh : z < h) :
    0 < (ringCurve c r z t).1 ∧ (ringCurve c r z t).1 < w ∧
      -1 < (ringCurve c r z t).2.1 ∧ (ringCurve c r z t).2.1 < 1 ∧
      0 < (ringCurve c r z t).2.2 ∧ (ringCurve c r z t).2.2 < h := by
  have hc : |r * Real.cos (2 * Real.pi * t)| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _)
  have hs : |r * Real.sin (2 * Real.pi * t)| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)
  have hc' := abs_le.mp hc
  have hs' := abs_le.mp hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ringCurve] <;> linarith

end TangleB
