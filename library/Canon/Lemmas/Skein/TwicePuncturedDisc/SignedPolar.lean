/-
Closed plane curves in signed polar form about their multiple point.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneCurveFamily

/-!
# Curves in signed polar form

A closed plane curve is in *signed polar form* about the point `(x, y)` when its point of
parameter `t` is `(x + r t * cos (φ t), y + r t * sin (φ t))`, where the angle `φ` increases,
gains `2π` in one period, and the radius `r` is periodic and may change sign.  If `r` has only
simple zeros and `r t + r t' ≠ 0` whenever `φ t' = φ t + π`, the curve is immersed and its only
multiple point is `(x, y)`, reached at the zeros of `r`.  An outer loop with one kink, the kink
turned inwards, is of this form about its double point.

The conditions are stable under homotopies which are easy to write down, which makes the form a
tool to compare threadings along vertically framed knots over such curves in the twice-punctured
disc.

## Main results

* `Skein.TwicePuncturedDisc.signedPolar_eq_imp`: two parameters with the same point differ by an
  integer, or are both zeros of the radius.
* `Skein.TwicePuncturedDisc.signedPolar_velocity_ne_zero`: the velocity does not vanish.
* `Skein.TwicePuncturedDisc.thread_verticalKnot_eq_of_signedPolar_path`: threading along the
  vertically framed knots over the two ends of a smooth family of curves in signed polar form.
-/

open scoped Manifold ContDiff
open Real Set Polynomial TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### One curve -/

/-- An angle function which gains `2π` in each period gains `2πk` in `k` periods. -/
theorem angle_add_int {φ : ℝ → ℝ} (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) (t : ℝ) (k : ℤ) :
    φ (t + k) = φ t + 2 * π * k := by
  have hper : Function.Periodic (fun t => φ t - 2 * π * t) 1 := fun t => by
    simp only [hφp t]
    ring
  have h := hper.int_mul k t
  simp only [mul_one] at h
  linarith

/-- **Multiple points of a curve in signed polar form.**  Let the angle `φ` be increasing and
gain `2π` in each period, let the radius `r` have period `1`, and suppose that `r t + r t' ≠ 0`
whenever `φ t' = φ t + π`.  If two parameters give the same point
`(r cos φ, r sin φ)`, they differ by an integer or are both zeros of `r`. -/
theorem signedPolar_eq_imp {r φ φ' : ℝ → ℝ} (hrp : ∀ t, r (t + 1) = r t)
    (hφp : ∀ t, φ (t + 1) = φ t + 2 * π) (hφd : ∀ t, HasDerivAt φ (φ' t) t)
    (hφpos : ∀ t, 0 < φ' t) (hanti : ∀ t t', φ t' = φ t + π → r t + r t' ≠ 0) {t t' : ℝ}
    (h1 : r t * cos (φ t) = r t' * cos (φ t')) (h2 : r t * sin (φ t) = r t' * sin (φ t')) :
    (∃ k : ℤ, t' = t + k) ∨ (r t = 0 ∧ r t' = 0) := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hφd t).deriv]
    exact hφpos t
  have hrper : ∀ (t : ℝ) (k : ℤ), r (t + k) = r t := fun t k => by
    have h := (show Function.Periodic r 1 from hrp).int_mul k t
    simpa using h
  have hsq : r t ^ 2 = r t' ^ 2 := by
    have e1 := sin_sq_add_cos_sq (φ t)
    have e2 := sin_sq_add_cos_sq (φ t')
    calc r t ^ 2 = (r t * cos (φ t)) ^ 2 + (r t * sin (φ t)) ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, add_comm, e1, mul_one]
      _ = (r t' * cos (φ t')) ^ 2 + (r t' * sin (φ t')) ^ 2 := by rw [h1, h2]
      _ = r t' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, add_comm, e2, mul_one]
  by_cases h0 : r t = 0
  · refine Or.inr ⟨h0, ?_⟩
    have h0' : r t' ^ 2 = 0 := by rw [← hsq, h0]; norm_num
    exact (pow_eq_zero_iff (by norm_num)).1 h0'
  · left
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
    · -- equal radii: equal angles modulo `2π`
      rw [← he] at h1 h2
      have hc : cos (φ t) = cos (φ t') := mul_left_cancel₀ h0 h1
      have hs : sin (φ t) = sin (φ t') := mul_left_cancel₀ h0 h2
      have hang : ((φ t' : ℝ) : Real.Angle) = (φ t : ℝ) := Real.Angle.cos_sin_inj hc.symm hs.symm
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
      refine ⟨k, hmono.injective ?_⟩
      rw [angle_add_int hφp]
      linarith
    · -- opposite radii: angles differing by `π` modulo `2π`, which is excluded
      exfalso
      have hc : cos (φ t) = cos (φ t' + π) := by
        rw [cos_add_pi]
        have : r t * cos (φ t) = r t * (-cos (φ t')) := by rw [h1, he]; ring
        exact mul_left_cancel₀ h0 this
      have hs : sin (φ t) = sin (φ t' + π) := by
        rw [sin_add_pi]
        have : r t * sin (φ t) = r t * (-sin (φ t')) := by rw [h2, he]; ring
        exact mul_left_cancel₀ h0 this
      have hang : ((φ t' + π : ℝ) : Real.Angle) = (φ t : ℝ) :=
        Real.Angle.cos_sin_inj hc.symm hs.symm
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
      have hφ' : φ (t' + ((1 - k : ℤ) : ℝ)) = φ t + π := by
        rw [angle_add_int hφp]
        push_cast
        linarith
      refine hanti t (t' + ((1 - k : ℤ) : ℝ)) hφ' ?_
      rw [hrper, he]
      ring

/-- **The velocity of a curve in signed polar form** does not vanish where the angle increases
and the radius does not vanish together with its derivative. -/
theorem signedPolar_velocity_ne_zero {r r' φ φ' : ℝ} (hφ : 0 < φ') (h : r = 0 → r' ≠ 0) :
    (!₂[r' * cos φ - r * (sin φ * φ'), r' * sin φ + r * (cos φ * φ')] :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  have hsc := sin_sq_add_cos_sq φ
  have hr' : r' = 0 := by
    have : r' = (r' * cos φ - r * (sin φ * φ')) * cos φ +
        (r' * sin φ + r * (cos φ * φ')) * sin φ := by
      linear_combination (-r') * hsc
    rw [this, e1, e2]
    ring
  have hr : r * φ' = 0 := by
    have : r * φ' = (r' * sin φ + r * (cos φ * φ')) * cos φ -
        (r' * cos φ - r * (sin φ * φ')) * sin φ := by
      linear_combination (-(r * φ')) * hsc
    rw [this, e1, e2]
    ring
  exact h ((mul_eq_zero.1 hr).resolve_right hφ.ne') hr'

/-! ### Families -/

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a moving curve in signed polar form.**  Let `(x u, y u)` be points of the
plane and let `r (u, ·)`, `φ (u, ·)`, `h (u, ·)` be radii, angles and heights, all depending
smoothly on `u`, the radii and heights of period `1` and the angles gaining `2π` in each period.
Suppose that for every `u ∈ [0, 1]` the angle increases, the radius has only simple zeros,
`r (u, t) + r (u, t') ≠ 0` whenever `φ (u, t') = φ (u, t) + π`, two zeros of the radius differ
by an integer or have heights more than `1 / 2` apart, and the curve
`t ↦ (x u + r (u, t) cos φ (u, t), y u + r (u, t) sin φ (u, t))` lies in the interior of the
twice-punctured disc.  Then threading a polynomial along the vertically framed knot over the
curve at `u = 0` or at `u = 1` gives the same element of the skein module. -/
theorem thread_verticalKnot_eq_of_signedPolar_path {x y : ℝ → ℝ} {r r' φ φ' h : ℝ × ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hr : ContDiff ℝ ∞ r) (hφ : ContDiff ℝ ∞ φ)
    (hh : ContDiff ℝ ∞ h) (hrp : ∀ u t, r (u, t + 1) = r (u, t))
    (hφp : ∀ u t, φ (u, t + 1) = φ (u, t) + 2 * π) (hhp : ∀ u t, h (u, t + 1) = h (u, t))
    (hrd : ∀ u t, HasDerivAt (fun t => r (u, t)) (r' (u, t)) t)
    (hφd : ∀ u t, HasDerivAt (fun t => φ (u, t)) (φ' (u, t)) t)
    (hφpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < φ' (u, t))
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, r (u, t) = 0 → r' (u, t) ≠ 0)
    (hanti : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', φ (u, t') = φ (u, t) + π → r (u, t) + r (u, t') ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t', r (u, t) = 0 → r (u, t') = 0 →
      (∃ k : ℤ, t' = t + k) ∨ 1 / 2 < |h (u, t) - h (u, t')|)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      !₂[x u + r (u, t) * cos (φ (u, t)), y u + r (u, t) * sin (φ (u, t))] ∈
        Opens.interior twicePuncturedDisc) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun t => toDisc !₂[x 0 + r (0, t) * cos (φ (0, t)), y 0 + r (0, t) * sin (φ (0, t))])
          (fun t => h (0, t)) (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        fun _ => verticalBand
          (fun t => toDisc !₂[x 1 + r (1, t) * cos (φ (1, t)), y 1 + r (1, t) * sin (φ (1, t))])
          (fun t => h (1, t)) (1 / 4) := by
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[x q.1 + r q * cos (φ q), y q.1 + r q * sin (φ q)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa using (hx.comp contDiff_fst).add (hr.mul (contDiff_cos.comp hφ))
    · simpa using (hy.comp contDiff_fst).add (hr.mul (contDiff_sin.comp hφ))
  refine thread_verticalKnot_eq_of_path A
    (c := fun q : ℝ × ℝ => !₂[x q.1 + r q * cos (φ q), y q.1 + r q * sin (φ q)])
    (c' := fun q : ℝ × ℝ => !₂[r' q * cos (φ q) - r q * (sin (φ q) * φ' q),
      r' q * sin (φ q) + r q * (cos (φ q) * φ' q)])
    hc hh (fun u t => ?_) hhp (fun u t => ?_) hmem (fun u hu t => ?_) (fun u hu t t' heq => ?_) p
  · simp only [hrp u t, hφp u t, cos_add_two_pi, sin_add_two_pi]
  · have h1 : HasDerivAt (fun t => x u + r (u, t) * cos (φ (u, t)))
        (r' (u, t) * cos (φ (u, t)) + r (u, t) * (-sin (φ (u, t)) * φ' (u, t))) t :=
      ((hrd u t).mul (hφd u t).cos).const_add (x u)
    have h2 : HasDerivAt (fun t => y u + r (u, t) * sin (φ (u, t)))
        (r' (u, t) * sin (φ (u, t)) + r (u, t) * (cos (φ (u, t)) * φ' (u, t))) t :=
      ((hrd u t).mul (hφd u t).sin).const_add (y u)
    have h1' : r' (u, t) * cos (φ (u, t)) + r (u, t) * (-sin (φ (u, t)) * φ' (u, t)) =
        r' (u, t) * cos (φ (u, t)) - r (u, t) * (sin (φ (u, t)) * φ' (u, t)) := by ring
    rw [h1'] at h1
    exact hasDerivAt_euclidean_two h1 h2
  · exact signedPolar_velocity_ne_zero (hφpos u hu t) (hzero u hu t)
  · obtain ⟨e1, e2⟩ := euclidean_two_eq_iff.1 heq
    rcases signedPolar_eq_imp (r := fun t => r (u, t)) (φ := fun t => φ (u, t))
        (φ' := fun t => φ' (u, t)) (hrp u) (hφp u) (hφd u) (hφpos u hu) (hanti u hu)
        (t := t) (t' := t') (by linarith) (by linarith) with hk | ⟨h0, h0'⟩
    · exact Or.inl hk
    · exact hsep u hu t t' h0 h0'

end Skein.TwicePuncturedDisc
