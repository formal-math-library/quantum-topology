/-
Explicit smooth curves in `ℝ × ℝ × ℝ` from which example tangles are assembled: vertical straight
strands, round circles and half-circle arches in the plane `y = 0`, with their derivatives,
injectivity and coordinate bounds.  Nothing here depends on the definition of a tangle, so the
file can be used to build examples over any variant of that definition.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set
open scoped ContDiff

namespace TangleB.Curve

/-! ### Vertical strands -/

/-- The vertical straight segment in the plane `y = 0` over the point `x` of the bottom line,
between the heights `0` and `h`: it is run downwards, from height `h` at `t = 0` to height `0` at
`t = 1`, when `down` is true, and upwards otherwise. -/
def strand (x h : ℝ) (down : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x, 0, if down then h * (1 - t) else h * t)

/-- The first coordinate of a vertical strand is constant. -/
@[simp] theorem strand_fst (x h : ℝ) (down : Bool) (t : ℝ) : (strand x h down t).1 = x := rfl

/-- A vertical strand lies in the plane `y = 0`. -/
@[simp] theorem strand_snd_fst (x h : ℝ) (down : Bool) (t : ℝ) : (strand x h down t).2.1 = 0 := rfl

/-- The height of a downward strand. -/
@[simp] theorem strand_true_snd_snd (x h t : ℝ) : (strand x h true t).2.2 = h * (1 - t) := rfl

/-- The height of an upward strand. -/
@[simp] theorem strand_false_snd_snd (x h t : ℝ) : (strand x h false t).2.2 = h * t := rfl

/-- The initial point of a vertical strand. -/
theorem strand_zero (x h : ℝ) (down : Bool) :
    strand x h down 0 = (x, 0, if down then h else 0) := by
  cases down <;> simp [strand]

/-- The final point of a vertical strand. -/
theorem strand_one (x h : ℝ) (down : Bool) :
    strand x h down 1 = (x, 0, if down then 0 else h) := by
  cases down <;> simp [strand]

/-- A vertical strand is a smooth curve. -/
theorem contDiff_strand (x h : ℝ) (down : Bool) : ContDiff ℝ ∞ (strand x h down) := by
  cases down
  · show ContDiff ℝ ∞ fun t : ℝ => ((x, (0 : ℝ), h * t) : ℝ × ℝ × ℝ)
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => ((x, (0 : ℝ), h * (1 - t)) : ℝ × ℝ × ℝ)
    fun_prop

/-- The velocity of a vertical strand: vertical, of length `|h|`, pointing down or up. -/
theorem hasDerivAt_strand (x h : ℝ) (down : Bool) (t : ℝ) :
    HasDerivAt (strand x h down) (0, 0, if down then -h else h) t := by
  cases down
  · have h1 : HasDerivAt (fun t : ℝ => h * t) h t := by
      simpa using (hasDerivAt_id t).const_mul h
    exact (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h1)
  · have h1 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul h
    exact (hasDerivAt_const t x).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h1)

/-- The velocity of a vertical strand. -/
theorem deriv_strand (x h : ℝ) (down : Bool) (t : ℝ) :
    deriv (strand x h down) t = (0, 0, if down then -h else h) :=
  (hasDerivAt_strand x h down t).deriv

/-- The velocity of a vertical strand of nonzero height never vanishes. -/
theorem deriv_strand_ne_zero (x : ℝ) {h : ℝ} (hh : h ≠ 0) (down : Bool) (t : ℝ) :
    deriv (strand x h down) t ≠ 0 := by
  rw [deriv_strand]
  intro h0
  have h1 : (if down then -h else h) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  cases down <;> simp_all

/-- Two points of vertical strands of one nonzero height coincide only if the strands stand over
the same point; if moreover they run in the same direction, the parameters agree. -/
theorem strand_eq_iff {x x' h : ℝ} (hh : h ≠ 0) (down : Bool) {t t' : ℝ} :
    strand x h down t = strand x' h down t' ↔ x = x' ∧ t = t' := by
  constructor
  · intro e
    have e1 : x = x' := congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
    have e2 : (strand x h down t).2.2 = (strand x' h down t').2.2 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    refine ⟨e1, ?_⟩
    cases down
    · simpa [hh] using e2
    · have e3 : h * (1 - t) = h * (1 - t') := by simpa using e2
      have e4 : 1 - t = 1 - t' := mul_left_cancel₀ hh e3
      linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Points of two vertical strands over different points of the bottom line are different. -/
theorem strand_ne_of_ne {x x' : ℝ} (hx : x ≠ x') (h h' : ℝ) (d d' : Bool) (t t' : ℝ) :
    strand x h d t ≠ strand x' h' d' t' := fun e =>
  hx (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e)

/-- A family of vertical strands of one nonzero height over pairwise different points is jointly
injective. -/
theorem strand_family_injective {ι : Type*} {x : ι → ℝ} (hx : Function.Injective x) {h : ℝ}
    (hh : h ≠ 0) (d : ι → Bool) {i i' : ι} {t t' : ℝ}
    (e : strand (x i) h (d i) t = strand (x i') h (d i') t') : i = i' ∧ t = t' := by
  have e1 : x i = x i' := congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  have hi : i = i' := hx e1
  subst hi
  exact ⟨rfl, ((strand_eq_iff hh (d i)).1 e).2⟩

/-- The height of an interior point of a vertical strand lies strictly between `0` and `h`. -/
theorem strand_snd_snd_mem_Ioo (x : ℝ) {h : ℝ} (hh : 0 < h) (down : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (strand x h down t).2.2 ∈ Ioo (0 : ℝ) h := by
  obtain ⟨h0, h1⟩ := ht
  cases down
  · refine ⟨?_, ?_⟩
    · simpa using mul_pos hh h0
    · simpa using mul_lt_mul_of_pos_left h1 hh
  · refine ⟨?_, ?_⟩
    · simpa using mul_pos hh (by linarith : (0 : ℝ) < 1 - t)
    · have : h * (1 - t) < h * 1 := mul_lt_mul_of_pos_left (by linarith) hh
      simpa using this

/-! ### Round circles -/

/-- The round circle in the plane `y = 0` with centre `(cx, 0, cz)` and radius `|r|`, run once
as `t` runs over an interval of length `1`. -/
noncomputable def circle (cx cz r : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (cx + r * Real.cos (2 * Real.pi * t), 0, cz + r * Real.sin (2 * Real.pi * t))

/-- The first coordinate of a point of the round circle. -/
@[simp] theorem circle_fst (cx cz r t : ℝ) :
    (circle cx cz r t).1 = cx + r * Real.cos (2 * Real.pi * t) := rfl

/-- The round circle lies in the plane `y = 0`. -/
@[simp] theorem circle_snd_fst (cx cz r t : ℝ) : (circle cx cz r t).2.1 = 0 := rfl

/-- The height of a point of the round circle. -/
@[simp] theorem circle_snd_snd (cx cz r t : ℝ) :
    (circle cx cz r t).2.2 = cz + r * Real.sin (2 * Real.pi * t) := rfl

/-- The round circle is a smooth curve. -/
theorem contDiff_circle (cx cz r : ℝ) : ContDiff ℝ ∞ (circle cx cz r) := by
  unfold circle
  fun_prop

/-- The round circle has period `1`. -/
theorem circle_periodic (cx cz r : ℝ) : Function.Periodic (circle cx cz r) 1 := by
  intro t
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  simp [circle, h]

/-- The velocity of the round circle. -/
theorem hasDerivAt_circle (cx cz r t : ℝ) :
    HasDerivAt (circle cx cz r)
      (-(2 * Real.pi * r * Real.sin (2 * Real.pi * t)), 0,
        2 * Real.pi * r * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc : HasDerivAt (fun t : ℝ => cx + r * Real.cos (2 * Real.pi * t))
      (-(2 * Real.pi * r * Real.sin (2 * Real.pi * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin
    exact ((h1.const_mul r).const_add cx).congr_deriv (by ring)
  have hs : HasDerivAt (fun t : ℝ => cz + r * Real.sin (2 * Real.pi * t))
      (2 * Real.pi * r * Real.cos (2 * Real.pi * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
    exact ((h1.const_mul r).const_add cz).congr_deriv (by ring)
  exact hc.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hs)

/-- The velocity of the round circle. -/
theorem deriv_circle (cx cz r t : ℝ) :
    deriv (circle cx cz r) t =
      (-(2 * Real.pi * r * Real.sin (2 * Real.pi * t)), 0,
        2 * Real.pi * r * Real.cos (2 * Real.pi * t)) :=
  (hasDerivAt_circle cx cz r t).deriv

/-- The velocity of a round circle of nonzero radius never vanishes. -/
theorem deriv_circle_ne_zero (cx cz : ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (circle cx cz r) t ≠ 0 := by
  rw [deriv_circle]
  intro h0
  have h1 : -(2 * Real.pi * r * Real.sin (2 * Real.pi * t)) = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have h2 : 2 * Real.pi * r * Real.cos (2 * Real.pi * t) = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  have hpr : 2 * Real.pi * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hr
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · exact absurd h hpr
    · exact h
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpr
    · exact h
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- Two parameters give the same point of a round circle of nonzero radius exactly when they
differ by an integer. -/
theorem circle_eq_iff (cx cz : ℝ) {r : ℝ} (hr : r ≠ 0) {t t' : ℝ} :
    circle cx cz r t = circle cx cz r t' ↔ ∃ k : ℤ, t - t' = k := by
  constructor
  · intro e
    have e1 : cx + r * Real.cos (2 * Real.pi * t) = cx + r * Real.cos (2 * Real.pi * t') :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
    have e2 : cz + r * Real.sin (2 * Real.pi * t) = cz + r * Real.sin (2 * Real.pi * t') :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') :=
      mul_left_cancel₀ hr (add_left_cancel e1)
    have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') :=
      mul_left_cancel₀ hr (add_left_cancel e2)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    refine ⟨k, ?_⟩
    have h2pi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ h2pi this
  · rintro ⟨k, hk⟩
    have ht : t = t' + k := by linarith
    have h : 2 * Real.pi * (t' + k) = 2 * Real.pi * t' + k * (2 * Real.pi) := by ring
    simp [circle, ht, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A round circle of nonzero radius is injective on the half-open interval `[0, 1)`. -/
theorem circle_injOn (cx cz : ℝ) {r : ℝ} (hr : r ≠ 0) : InjOn (circle cx cz r) (Ico (0 : ℝ) 1) := by
  intro t ht t' ht' e
  obtain ⟨k, hk⟩ := (circle_eq_iff cx cz hr).1 e
  have h1 : ((k : ℤ) : ℝ) < 1 := by rw [← hk]; linarith [ht.2, ht'.1]
  have h2 : (-1 : ℝ) < ((k : ℤ) : ℝ) := by rw [← hk]; linarith [ht.1, ht'.2]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  have h5 : k = 0 := by omega
  rw [h5] at hk
  simp at hk
  linarith

/-- The first coordinate of a round circle stays within `|r|` of that of the centre. -/
theorem circle_fst_mem_Icc (cx cz r t : ℝ) :
    (circle cx cz r t).1 ∈ Icc (cx - |r|) (cx + |r|) := by
  have h := abs_mul r (Real.cos (2 * Real.pi * t))
  have h1 : |r * Real.cos (2 * Real.pi * t)| ≤ |r| := by
    rw [h]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _)
  have h2 := abs_le.1 h1
  constructor <;> simp only [circle_fst] <;> linarith [h2.1, h2.2]

/-- The height of a round circle stays within `|r|` of that of the centre. -/
theorem circle_snd_snd_mem_Icc (cx cz r t : ℝ) :
    (circle cx cz r t).2.2 ∈ Icc (cz - |r|) (cz + |r|) := by
  have h := abs_mul r (Real.sin (2 * Real.pi * t))
  have h1 : |r * Real.sin (2 * Real.pi * t)| ≤ |r| := by
    rw [h]
    exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)
  have h2 := abs_le.1 h1
  constructor <;> simp only [circle_snd_snd] <;> linarith [h2.1, h2.2]

/-- Two round circles whose centres are further apart horizontally than the sum of their radii
are disjoint. -/
theorem circle_ne_circle {cx cx' : ℝ} (cz cz' : ℝ) {r r' : ℝ} (h : |r| + |r'| < |cx - cx'|)
    (t t' : ℝ) : circle cx cz r t ≠ circle cx' cz' r' t' := by
  intro e
  have e1 : (circle cx cz r t).1 = (circle cx' cz' r' t').1 := congrArg Prod.fst e
  have a := circle_fst_mem_Icc cx cz r t
  have b := circle_fst_mem_Icc cx' cz' r' t'
  rw [e1] at a
  rcases abs_cases (cx - cx') with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h <;>
    linarith [a.1, a.2, b.1, b.2]

/-! ### Arches -/

/-- The half-ellipse in the plane `y = 0` from `(cx - r, 0, cz)` at `t = 0` to `(cx + r, 0, cz)`
at `t = 1` through `(cx, 0, cz + s)`: an arch standing on the level `cz` when `s > 0`, and one
hanging from that level when `s < 0`.  It is run from left to right when `r > 0`. -/
noncomputable def arch (cx cz r s : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (cx - r * Real.cos (Real.pi * t), 0, cz + s * Real.sin (Real.pi * t))

/-- The first coordinate of a point of an arch. -/
@[simp] theorem arch_fst (cx cz r s t : ℝ) :
    (arch cx cz r s t).1 = cx - r * Real.cos (Real.pi * t) := rfl

/-- An arch lies in the plane `y = 0`. -/
@[simp] theorem arch_snd_fst (cx cz r s t : ℝ) : (arch cx cz r s t).2.1 = 0 := rfl

/-- The height of a point of an arch. -/
@[simp] theorem arch_snd_snd (cx cz r s t : ℝ) :
    (arch cx cz r s t).2.2 = cz + s * Real.sin (Real.pi * t) := rfl

/-- The initial point of an arch. -/
theorem arch_zero (cx cz r s : ℝ) : arch cx cz r s 0 = (cx - r, 0, cz) := by
  simp [arch]

/-- The final point of an arch. -/
theorem arch_one (cx cz r s : ℝ) : arch cx cz r s 1 = (cx + r, 0, cz) := by
  simp [arch]

/-- An arch is a smooth curve. -/
theorem contDiff_arch (cx cz r s : ℝ) : ContDiff ℝ ∞ (arch cx cz r s) := by
  unfold arch
  fun_prop

/-- The velocity of an arch. -/
theorem hasDerivAt_arch (cx cz r s t : ℝ) :
    HasDerivAt (arch cx cz r s)
      (Real.pi * r * Real.sin (Real.pi * t), 0, Real.pi * s * Real.cos (Real.pi * t)) t := by
  have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hc : HasDerivAt (fun t : ℝ => cx - r * Real.cos (Real.pi * t))
      (Real.pi * r * Real.sin (Real.pi * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
    exact ((h1.const_mul r).const_sub cx).congr_deriv (by ring)
  have hs : HasDerivAt (fun t : ℝ => cz + s * Real.sin (Real.pi * t))
      (Real.pi * s * Real.cos (Real.pi * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin (Real.pi * t)).comp t hlin
    exact ((h1.const_mul s).const_add cz).congr_deriv (by ring)
  exact hc.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hs)

/-- The velocity of an arch. -/
theorem deriv_arch (cx cz r s t : ℝ) :
    deriv (arch cx cz r s) t =
      (Real.pi * r * Real.sin (Real.pi * t), 0, Real.pi * s * Real.cos (Real.pi * t)) :=
  (hasDerivAt_arch cx cz r s t).deriv

/-- The velocity of an arch with `r ≠ 0` and `s ≠ 0` never vanishes. -/
theorem deriv_arch_ne_zero (cx cz : ℝ) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (t : ℝ) :
    deriv (arch cx cz r s) t ≠ 0 := by
  rw [deriv_arch]
  intro h0
  have h1 : Real.pi * r * Real.sin (Real.pi * t) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have h2 : Real.pi * s * Real.cos (Real.pi * t) = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  have hsin : Real.sin (Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (mul_ne_zero Real.pi_ne_zero hr)
    · exact h
  have hcos : Real.cos (Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (mul_ne_zero Real.pi_ne_zero hs)
    · exact h
  have := Real.sin_sq_add_cos_sq (Real.pi * t)
  rw [hsin, hcos] at this
  norm_num at this

/-- The velocity at the initial point of an arch is vertical. -/
theorem deriv_arch_zero (cx cz r s : ℝ) : deriv (arch cx cz r s) 0 = (0, 0, Real.pi * s) := by
  simp [deriv_arch]

/-- The velocity at the final point of an arch is vertical. -/
theorem deriv_arch_one (cx cz r s : ℝ) : deriv (arch cx cz r s) 1 = (0, 0, -(Real.pi * s)) := by
  simp [deriv_arch]

/-- An arch with `r ≠ 0` is injective on `[0, 1]`. -/
theorem arch_injOn (cx cz : ℝ) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    InjOn (arch cx cz r s) (Icc (0 : ℝ) 1) := by
  intro t ht t' ht' e
  have e1 : cx - r * Real.cos (Real.pi * t) = cx - r * Real.cos (Real.pi * t') :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  have hc : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') :=
    mul_left_cancel₀ hr (by linarith)
  have m : ∀ u ∈ Icc (0 : ℝ) 1, Real.pi * u ∈ Icc (0 : ℝ) Real.pi := fun u hu =>
    ⟨mul_nonneg Real.pi_pos.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le⟩
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (m t ht) (m t' ht') hc)

/-- At interior parameters the sine in the height of an arch is positive and at most `1`. -/
theorem sin_pi_mul_mem_Ioc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.sin (Real.pi * t) ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) ?_, Real.sin_le_one _⟩
  simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos

/-- At interior parameters the cosine in the first coordinate of an arch is strictly between
`-1` and `1`. -/
theorem cos_pi_mul_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.cos (Real.pi * t) ∈ Ioo (-1 : ℝ) 1 := by
  have h0 : 0 < Real.pi * t := mul_pos Real.pi_pos ht.1
  have h1 : Real.pi * t < Real.pi := by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    simpa using this
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    simpa using this

/-- The first coordinate of an interior point of an arch with `r > 0` lies strictly between
those of its end points. -/
theorem arch_fst_mem_Ioo (cx cz : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (arch cx cz r s t).1 ∈ Ioo (cx - r) (cx + r) := by
  obtain ⟨h1, h2⟩ := cos_pi_mul_mem_Ioo ht
  constructor <;> simp only [arch_fst] <;> nlinarith

/-- The height of an interior point of an arch with `s > 0` is above the level `cz` and at most
`cz + s`. -/
theorem arch_snd_snd_mem_Ioc (cx cz r : ℝ) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (arch cx cz r s t).2.2 ∈ Ioc cz (cz + s) := by
  obtain ⟨h1, h2⟩ := sin_pi_mul_mem_Ioc ht
  constructor <;> simp only [arch_snd_snd] <;> nlinarith

/-- The height of an interior point of an arch with `s < 0` is below the level `cz` and at least
`cz + s`. -/
theorem arch_snd_snd_mem_Ico (cx cz r : ℝ) {s : ℝ} (hs : s < 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (arch cx cz r s t).2.2 ∈ Ico (cz + s) cz := by
  obtain ⟨h1, h2⟩ := sin_pi_mul_mem_Ioc ht
  constructor <;> simp only [arch_snd_snd] <;> nlinarith

end TangleB.Curve
