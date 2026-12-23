/-
A differentiable logarithm of the horizontal position along a segment of space.
-/
import Canon.Lemmas.Tangle.ComplementWinding
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithm of the horizontal position along a segment

Along a segment of space the horizontal position relative to a vertical line is an affine
function of the parameter.  If it does not vanish on the segment, it has a logarithm there which
is differentiable, with derivative the quotient of the constant velocity by the position, and
whose total change is the change of the logarithm `Complex.logChange` of the position along the
segment.  This turns the sum of the changes along the segments of a polygonal loop into
integrals of `dz / (z - b)` along its sides.

## Main results

* `Complex.one_add_mul_mem_slitPlane`: a segment from `1` that misses `0` misses the negative
  real axis.
* `TangleB.exists_segmentLog`: the differentiable logarithm along a segment.
-/

open Set unitInterval

namespace Complex

/-- A segment that starts at `1` and does not pass through `0` does not meet the negative real
axis. -/
theorem one_add_mul_mem_slitPlane {c : ℂ} (h : ∀ r ∈ Icc (0 : ℝ) 1, 1 + (r : ℂ) * c ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 1 + (s : ℂ) * c ∈ slitPlane := by
  by_contra hcon
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hre
  simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add] at him
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0] at hre
      linarith
    · exact h0
  have hcim : c.im = 0 := by
    rcases mul_eq_zero.1 him with h0 | h0
    · exact absurd h0 hs0.ne'
    · exact h0
  have hcre : c.re < 0 := by
    by_contra hnn
    nlinarith [mul_nonneg hs0.le (not_lt.1 hnn)]
  have hr0 : 0 < -c.re := by linarith
  have hr1 : (-c.re)⁻¹ ≤ s := by
    rw [inv_le_iff_one_le_mul₀ hr0]
    nlinarith
  refine h (-c.re)⁻¹ ⟨(inv_pos.2 hr0).le, hr1.trans hs.2⟩ ?_
  apply Complex.ext
  · simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re]
    rw [inv_neg, neg_mul, inv_mul_cancel₀ hcre.ne]
    ring
  · simp [hcim]

end Complex

namespace TangleB

/-- **The logarithm along a segment.**  If the horizontal position relative to the vertical line
over `(b, 0)` does not vanish on the segment from `x` to `y`, there is a function `ℓ` of the
parameter of the segment, continuous on `[0, 1]`, whose derivative at a parameter `s` is the
horizontal velocity of the segment divided by the horizontal position of its point at `s`, and
whose change from `0` to `1` is the change of the logarithm of the horizontal position along the
segment. -/
theorem exists_segmentLog {x y : ℝ × ℝ × ℝ} {b : ℝ}
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, planePhase b (segPoint x y s) ≠ 0) :
    ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ℓ
        ((planePhase 0 y - planePhase 0 x) / planePhase b (segPoint x y s)) s) ∧
      ℓ 1 - ℓ 0 = Complex.logChange (fun s : I => planePhase b (segPoint x y s)) := by
  set A : ℂ := planePhase b x with hA
  set B : ℂ := planePhase b y with hB
  have hA0 : A ≠ 0 := by
    have h := hne 0 ⟨le_refl _, zero_le_one⟩
    rw [planePhase_segPoint] at h
    simpa using h
  have hvel : planePhase 0 y - planePhase 0 x = B - A := by
    simp only [hA, hB, planePhase]
    push_cast
    ring
  set c : ℂ := (B - A) / A with hc
  have hphase : ∀ s : ℝ, planePhase b (segPoint x y s) = A * (1 + (s : ℂ) * c) := by
    intro s
    rw [planePhase_segPoint, hc]
    field_simp
    ring
  have hc0 : ∀ r ∈ Icc (0 : ℝ) 1, 1 + (r : ℂ) * c ≠ 0 := by
    intro r hr h0
    apply hne r hr
    rw [hphase, h0, mul_zero]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * c))
      ((planePhase 0 y - planePhase 0 x) / planePhase b (segPoint x y s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * c) c s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c).const_add 1
    have h2 := h1.clog_real (Complex.one_add_mul_mem_slitPlane hc0 hs)
    have e : (planePhase 0 y - planePhase 0 x) / planePhase b (segPoint x y s) =
        c / (1 + (s : ℂ) * c) := by
      rw [hvel, hphase, hc]
      have := hc0 s hs
      field_simp
    rw [e]
    exact h2
  refine ⟨fun s : ℝ => Complex.log (1 + (s : ℂ) * c),
    fun s hs => (hder s hs).continuousAt.continuousWithinAt,
    fun s hs => hder s ⟨hs.1.le, hs.2.le⟩, ?_⟩
  have hcont : Continuous fun s : I => Complex.log (1 + ((s : ℝ) : ℂ) * c) + Complex.log A := by
    refine Continuous.add ?_ continuous_const
    refine Continuous.clog (by fun_prop) fun s => Complex.one_add_mul_mem_slitPlane hc0 s.2
  have hexp : ∀ s : I, Complex.exp (Complex.log (1 + ((s : ℝ) : ℂ) * c) + Complex.log A) =
      planePhase b (segPoint x y s) := by
    intro s
    rw [Complex.exp_add, Complex.exp_log (hc0 s s.2), Complex.exp_log hA0, hphase]
    ring
  rw [Complex.logChange_eq hcont hexp]
  simp

end TangleB
