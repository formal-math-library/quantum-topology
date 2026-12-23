/-
The dip in the coordinates of a chart of space: the pointwise maps that push a point of a strand
down to the dip and turn its framing vector to the blackboard direction.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.Dip
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The dip in chart coordinates: pointwise maps

A strand that crosses a tube of a chart of space along the first coordinate `x` is pushed down
the tube to the dip `FramedTangleB.dipCurve x₀ r ϱ c₀ σ`, and its framing is turned to the
direction `(0, -1, 0)` of the chart. Both moves are given by maps of points and vectors that do
not see the parametrisation of the strand:

* `RibbonGraphB.ChartDip.sink x₀ r ϱ c₀ σ k p`: the point at the fraction `k` of the segment
  from `p` to the point of the dip with the same first coordinate.
* `RibbonGraphB.ChartDip.dipPoint x₀ r ϱ c₀ σ u p`: the point `p` pushed by the fraction `u`
  where `|p.1 - x₀| ≤ 3 r / 4`, and not moved where `7 r / 8 ≤ |p.1 - x₀|`.
* `RibbonGraphB.ChartDip.flat τ w`: the part in the plane `x = 0` of the vector `w` modulo the
  vector `τ`, multiplied by the square of the first coordinate of `τ`.
* `RibbonGraphB.ChartDip.turn v₀ ψ₀ k f`: the vector `f` of the plane moved towards `v₀` and
  rotated by the angle `k ψ₀`.
* `RibbonGraphB.ChartDip.frame v₀ ψ₀ m k τ w`: the vector at the fraction `m` of the segment
  from `w` to the turned flat part of `w`.
* `RibbonGraphB.ChartDip.dipFrame x₀ r v₀ ψ₀ u_m u_k p τ w`: the frame at the point `p`, with
  the fractions `u_m` where `|p.1 - x₀| ≤ 9 r / 10` and `u_k` where `|p.1 - x₀| ≤ 7 r / 8`, and
  the vector `w` itself where `15 r / 16 ≤ |p.1 - x₀|`.

The first coordinate of a point is not changed by `sink`, so a curve whose first coordinate is
strictly monotone stays embedded, and a vector of the plane `x = 0` that does not vanish is
independent of its velocity.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

namespace ChartDip

open FramedTangleB TangleB

/-! ### Pushing a point down to the dip -/

/-- The point at the fraction `k` of the segment from `p` to the point of the dip with the same
first coordinate. -/
def sink (x₀ r ϱ c₀ σ k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + k • (dipCurve x₀ r ϱ c₀ σ p.1 - p)

section Sink

variable {x₀ r ϱ c₀ σ k : ℝ} {p : ℝ × ℝ × ℝ}

theorem sink_fst (x₀ r ϱ c₀ σ k : ℝ) (p : ℝ × ℝ × ℝ) : (sink x₀ r ϱ c₀ σ k p).1 = p.1 := by
  simp [sink, dipCurve, graphCurve]

theorem sink_zero (x₀ r ϱ c₀ σ : ℝ) (p : ℝ × ℝ × ℝ) : sink x₀ r ϱ c₀ σ 0 p = p := by
  simp [sink]

theorem sink_one (x₀ r ϱ c₀ σ : ℝ) (p : ℝ × ℝ × ℝ) :
    sink x₀ r ϱ c₀ σ 1 p = dipCurve x₀ r ϱ c₀ σ p.1 := by
  simp [sink]

theorem sink_snd_fst (x₀ r ϱ c₀ σ k : ℝ) (p : ℝ × ℝ × ℝ) :
    (sink x₀ r ϱ c₀ σ k p).2.1 = (1 - k) * p.2.1 + k * dipDepth x₀ r ϱ σ p.1 := by
  simp only [sink, dipCurve, graphCurve, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
    Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul]
  ring

theorem sink_snd_snd (x₀ r ϱ c₀ σ k : ℝ) (p : ℝ × ℝ × ℝ) :
    (sink x₀ r ϱ c₀ σ k p).2.2 =
      (1 - k) * p.2.2 + k * dipHeight c₀ r (p.1 - (x₀ - r / 4)) := by
  simp only [sink, dipCurve, graphCurve, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
    smul_eq_mul]
  ring

/-- The pushed point depends smoothly on the fraction and on the point. -/
theorem contDiff_sink (hr : 0 < r) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => sink x₀ r ϱ c₀ σ x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => dipCurve x₀ r ϱ c₀ σ x.2.1 :=
    (contDiff_dipCurve hr).comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_snd.add (contDiff_fst.smul (h1.sub contDiff_snd))

/-- The height of the dip over the tube is at most `7 c₀ / 8`. -/
theorem dipHeight_le_of_abs_le (hc : 0 < c₀) (hr : 0 < r) {x : ℝ} (hx : |x - x₀| ≤ r) :
    dipHeight c₀ r (x - (x₀ - r / 4)) ≤ 7 * c₀ / 8 := by
  have h1 := dipHeight_le hc hr (x - (x₀ - r / 4))
  have h2 : |x - (x₀ - r / 4)| ≤ 5 * r / 4 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have h3 : c₀ / (2 * r) * |x - (x₀ - r / 4)| ≤ c₀ / (2 * r) * (5 * r / 4) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : c₀ / (2 * r) * (5 * r / 4) = 5 * c₀ / 8 := by
    field_simp
    ring
  linarith

/-- Near the cable the dip lies below the height `dipHeight c₀ r (13 r / 32)`. -/
theorem dipHeight_lt_of_abs_le (hc : 0 < c₀) (hr : 0 < r) {x : ℝ} (hx : |x - x₀| ≤ r / 8) :
    dipHeight c₀ r (x - (x₀ - r / 4)) < dipHeight c₀ r (13 * r / 32) := by
  rw [dipHeight_lt_iff hc hr, abs_of_pos (by positivity : (0 : ℝ) < 13 * r / 32)]
  rw [abs_le] at hx
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- A point of the tube above the collar, pushed towards the dip, stays in the tube, at a
positive height. -/
theorem sink_mem_tube (hr : 0 < r) (hϱ : 0 < ϱ) (hc : 0 < c₀) (hσ : σ = 1 ∨ σ = -1)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) {h₁ : ℝ} (h1 : |p.1 - x₀| ≤ r) (h2 : |p.2.1| ≤ ϱ / 2)
    (h3 : c₀ < p.2.2) (h4 : p.2.2 ≤ h₁) :
    |(sink x₀ r ϱ c₀ σ k p).2.1| ≤ ϱ / 2 ∧
      0 < (sink x₀ r ϱ c₀ σ k p).2.2 ∧ (sink x₀ r ϱ c₀ σ k p).2.2 ≤ h₁ := by
  have hd := abs_le.1 (abs_dipDepth_le (x₀ := x₀) (r := r) hϱ hσ p.1)
  have hh := le_dipHeight hc hr (p.1 - (x₀ - r / 4))
  have hh' := dipHeight_le_of_abs_le hc hr h1
  have hy := abs_le.1 h2
  have hk' : 0 ≤ 1 - k := by linarith
  rw [sink_snd_fst, sink_snd_snd]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Over the cable the pushed point stays on its side of the cable: either the point has been
pushed all the way, or it started on that side. -/
theorem sink_depth_pos (hr : 0 < r) (hϱ : 0 < ϱ) (hσ : σ = 1 ∨ σ = -1) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (h1 : |p.1 - x₀| ≤ r / 16) (h : k = 1 ∨ 0 < σ * p.2.1) :
    0 < σ * (sink x₀ r ϱ c₀ σ k p).2.1 := by
  have hd : dipDepth x₀ r ϱ σ p.1 = σ * (ϱ / 4) := dipDepth_of_abs_le hr h1
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : σ * (sink x₀ r ϱ c₀ σ k p).2.1 = (1 - k) * (σ * p.2.1) + k * (ϱ / 4) := by
    rw [sink_snd_fst, hd]
    linear_combination k * (ϱ / 4) * hσσ
  rw [e]
  rcases h with rfl | h
  · linarith
  · have hk' : 0 ≤ 1 - k := by linarith
    rcases eq_or_lt_of_le hk0 with hk | hk
    · rw [← hk]
      linarith
    · have h2 := mul_nonneg hk' h.le
      have h3 := mul_pos hk (by linarith : 0 < ϱ / 4)
      linarith

/-- Away from the middle of the tube a point above the collar, pushed towards the dip, stays
above the height `dipHeight c₀ r (15 r / 32)`. -/
theorem lt_sink_height (hr : 0 < r) (hc : 0 < c₀) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (h1 : 3 * r / 4 ≤ |p.1 - x₀|) (h3 : c₀ < p.2.2) :
    dipHeight c₀ r (15 * r / 32) < (sink x₀ r ϱ c₀ σ k p).2.2 := by
  have ha : |15 * r / 32| < |p.1 - (x₀ - r / 4)| := by
    rw [abs_of_pos (by positivity)]
    rcases le_abs'.1 h1 with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have h4 := (dipHeight_lt_iff hc hr).2 ha
  have h5 := dipHeight_le hc hr (15 * r / 32)
  rw [abs_of_pos (by positivity)] at h5
  have h6 : c₀ / (2 * r) * (15 * r / 32) = 15 * c₀ / 64 := by
    field_simp
    ring
  rw [sink_snd_snd]
  have hk' : 0 ≤ 1 - k := by linarith
  have hZ : dipHeight c₀ r (15 * r / 32) < p.2.2 := by linarith
  rcases eq_or_lt_of_le hk0 with hk | hk
  · rw [← hk]
    linarith
  · have h7 := mul_nonneg hk' (sub_pos.2 hZ).le
    have h8 := mul_pos hk (sub_pos.2 h4)
    linarith

end Sink

/-- The point `p` pushed towards the dip by the fraction `u` where `|p.1 - x₀| ≤ 3 r / 4`, by a
smaller fraction where `|p.1 - x₀| ≤ 7 r / 8`, and not moved beyond. -/
def dipPoint (x₀ r ϱ c₀ σ u : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  sink x₀ r ϱ c₀ σ (u * plateau (3 * r / 4) (7 * r / 8) (p.1 - x₀)) p

section DipPoint

variable {x₀ r ϱ c₀ σ u : ℝ} {p : ℝ × ℝ × ℝ}

theorem dipPoint_fst (x₀ r ϱ c₀ σ u : ℝ) (p : ℝ × ℝ × ℝ) :
    (dipPoint x₀ r ϱ c₀ σ u p).1 = p.1 :=
  sink_fst _ _ _ _ _ _ _

theorem dipPoint_zero (x₀ r ϱ c₀ σ : ℝ) (p : ℝ × ℝ × ℝ) : dipPoint x₀ r ϱ c₀ σ 0 p = p := by
  rw [dipPoint, zero_mul, sink_zero]

/-- Away from the middle of the tube the point is not moved. -/
theorem dipPoint_of_le (hr : 0 < r) (h : 7 * r / 8 ≤ |p.1 - x₀|) :
    dipPoint x₀ r ϱ c₀ σ u p = p := by
  rw [dipPoint, plateau_eq_zero (by positivity) (by linarith) h, mul_zero, sink_zero]

/-- In the middle of the tube the point pushed all the way is a point of the dip. -/
theorem dipPoint_one (hr : 0 < r) (h : |p.1 - x₀| ≤ 3 * r / 4) :
    dipPoint x₀ r ϱ c₀ σ 1 p = dipCurve x₀ r ϱ c₀ σ p.1 := by
  rw [dipPoint, plateau_eq_one (by positivity) (by linarith) h, mul_one, sink_one]

theorem dipPoint_fraction_mem (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (a b ξ : ℝ) :
    0 ≤ u * plateau a b ξ ∧ u * plateau a b ξ ≤ 1 :=
  ⟨mul_nonneg hu0 (plateau_nonneg _ _ _),
    mul_le_one₀ hu1 (plateau_nonneg _ _ _) (plateau_le_one _ _ _)⟩

/-- A point of the tube above the collar stays in the tube, at a positive height. -/
theorem dipPoint_mem_tube (hr : 0 < r) (hϱ : 0 < ϱ) (hc : 0 < c₀) (hσ : σ = 1 ∨ σ = -1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {h₁ : ℝ} (h1 : |p.1 - x₀| ≤ r) (h2 : |p.2.1| ≤ ϱ / 2)
    (h3 : c₀ < p.2.2) (h4 : p.2.2 ≤ h₁) :
    |(dipPoint x₀ r ϱ c₀ σ u p).2.1| ≤ ϱ / 2 ∧
      0 < (dipPoint x₀ r ϱ c₀ σ u p).2.2 ∧ (dipPoint x₀ r ϱ c₀ σ u p).2.2 ≤ h₁ :=
  sink_mem_tube hr hϱ hc hσ (dipPoint_fraction_mem hu0 hu1 _ _ _).1
    (dipPoint_fraction_mem hu0 hu1 _ _ _).2 h1 h2 h3 h4

/-- Over the cable the point stays on its side of the cable: either it has been pushed all the
way, or it started on that side. -/
theorem dipPoint_depth_pos (hr : 0 < r) (hϱ : 0 < ϱ) (hσ : σ = 1 ∨ σ = -1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (h1 : |p.1 - x₀| ≤ r / 16) (h : u = 1 ∨ 0 < σ * p.2.1) :
    0 < σ * (dipPoint x₀ r ϱ c₀ σ u p).2.1 := by
  have hp : plateau (3 * r / 4) (7 * r / 8) (p.1 - x₀) = 1 :=
    plateau_eq_one (by positivity) (by linarith) (by linarith)
  refine sink_depth_pos hr hϱ hσ (dipPoint_fraction_mem hu0 hu1 _ _ _).1
    (dipPoint_fraction_mem hu0 hu1 _ _ _).2 h1 ?_
  rw [hp, mul_one]
  exact h

/-- Away from the middle of the tube a point above the collar stays above the height
`dipHeight c₀ r (15 r / 32)`. -/
theorem lt_dipPoint_height (hr : 0 < r) (hc : 0 < c₀) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h1 : 3 * r / 4 ≤ |p.1 - x₀|) (h3 : c₀ < p.2.2) :
    dipHeight c₀ r (15 * r / 32) < (dipPoint x₀ r ϱ c₀ σ u p).2.2 :=
  lt_sink_height hr hc (dipPoint_fraction_mem hu0 hu1 _ _ _).1
    (dipPoint_fraction_mem hu0 hu1 _ _ _).2 h1 h3

/-- Away from the cable the pushed point does not depend on the side `σ`. -/
theorem dipPoint_congr_sign (hr : 0 < r) (σ σ' : ℝ) (h : r / 8 ≤ |p.1 - x₀|) :
    dipPoint x₀ r ϱ c₀ σ u p = dipPoint x₀ r ϱ c₀ σ' u p := by
  unfold dipPoint sink dipCurve graphCurve
  rw [dipDepth_of_le hr h, dipDepth_of_le hr h]

/-- The pushed point depends smoothly on the fraction and on the point. -/
theorem contDiff_dipPoint (hr : 0 < r) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => dipPoint x₀ r ϱ c₀ σ x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ =>
      (x.1 * plateau (3 * r / 4) (7 * r / 8) (x.2.1 - x₀), x.2) :=
    (contDiff_fst.mul ((contDiff_plateau _ _).comp
      ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).prodMk contDiff_snd
  exact (contDiff_sink (x₀ := x₀) (ϱ := ϱ) (c₀ := c₀) (σ := σ) hr).comp h1

end DipPoint

/-! ### Turning a framing vector -/

/-- The part in the plane `x = 0` of the vector `w` modulo the vector `τ`, multiplied by the
square of the first coordinate of `τ`: the last two coordinates of `τ.1 ^ 2 • w - (w.1 τ.1) • τ`. -/
def flat (τ w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (τ.1 ^ 2 * w.2.1 - w.1 * τ.1 * τ.2.1, τ.1 ^ 2 * w.2.2 - w.1 * τ.1 * τ.2.2)

/-- The rotation of the plane by the angle `ψ`. -/
def rot (ψ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos ψ * v.1 - Real.sin ψ * v.2, Real.sin ψ * v.1 + Real.cos ψ * v.2)

/-- The vector `f` of the plane moved by the fraction `k` towards `v₀` and rotated by the angle
`k ψ₀`. -/
def turn (v₀ : ℝ × ℝ) (ψ₀ k : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  rot (k * ψ₀) ((1 - k) • f + k • v₀)

/-- The vector at the fraction `m` of the segment from `w` to the vector of the plane `x = 0`
whose last two coordinates are the flat part of `w` modulo `τ`, turned by the fraction `k`. -/
def frame (v₀ : ℝ × ℝ) (ψ₀ m k : ℝ) (τ w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - m) • w + m • ((0 : ℝ), turn v₀ ψ₀ k (flat τ w))

section Frame

variable {v₀ : ℝ × ℝ} {ψ₀ m k : ℝ} {τ w : ℝ × ℝ × ℝ}

theorem rot_zero (v : ℝ × ℝ) : rot 0 v = v := by
  simp [rot]

theorem rot_eq_zero_iff {ψ : ℝ} {v : ℝ × ℝ} : rot ψ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [rot, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hcs := Real.cos_sq_add_sin_sq ψ
    have e1 : v.1 = 0 := by
      have : v.1 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) = 0 := by
        linear_combination Real.cos ψ * h1 + Real.sin ψ * h2
      rwa [hcs, mul_one] at this
    have e2 : v.2 = 0 := by
      have : v.2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) = 0 := by
        linear_combination Real.cos ψ * h2 - Real.sin ψ * h1
      rwa [hcs, mul_one] at this
    exact Prod.ext e1 e2
  · rintro rfl
    simp [rot]

/-- A unit vector of the plane is rotated to `(-1, 0)` by some angle. -/
theorem exists_rot_eq (hv : v₀.1 ^ 2 + v₀.2 ^ 2 = 1) : ∃ ψ₀ : ℝ, rot ψ₀ v₀ = (-1, 0) := by
  obtain ⟨ψ, h1, h2⟩ : ∃ ψ : ℝ, Real.cos ψ = -v₀.1 ∧ Real.sin ψ = v₀.2 := by
    have hz : ‖(⟨-v₀.1, v₀.2⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show -v₀.1 * -v₀.1 + v₀.2 * v₀.2 = v₀.1 ^ 2 + v₀.2 ^ 2 by ring, hv, Real.sqrt_one]
    refine ⟨Complex.arg ⟨-v₀.1, v₀.2⟩, ?_, ?_⟩
    · rw [Complex.cos_arg (by intro h; rw [h] at hz; simp at hz), hz, div_one]
    · rw [Complex.sin_arg, hz, div_one]
  refine ⟨ψ, ?_⟩
  simp only [rot, h1, h2]
  refine Prod.ext ?_ ?_
  · show -v₀.1 * v₀.1 - v₀.2 * v₀.2 = -1
    linarith
  · show v₀.2 * v₀.1 + -v₀.1 * v₀.2 = 0
    ring

theorem turn_zero (v₀ : ℝ × ℝ) (ψ₀ : ℝ) (f : ℝ × ℝ) : turn v₀ ψ₀ 0 f = f := by
  simp [turn, rot_zero]

theorem turn_one (v₀ : ℝ × ℝ) (ψ₀ : ℝ) (f : ℝ × ℝ) : turn v₀ ψ₀ 1 f = rot ψ₀ v₀ := by
  simp [turn]

/-- A vector on the side of `v₀`, moved towards the unit vector `v₀` and rotated, does not
vanish. -/
theorem turn_ne_zero (hv : v₀.1 ^ 2 + v₀.2 ^ 2 = 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) {f : ℝ × ℝ}
    (hf : 0 < f.1 * v₀.1 + f.2 * v₀.2) : turn v₀ ψ₀ k f ≠ 0 := by
  unfold turn
  rw [Ne, rot_eq_zero_iff]
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  have h3 : (1 - k) * (f.1 * v₀.1 + f.2 * v₀.2) + k * (v₀.1 ^ 2 + v₀.2 ^ 2) = 0 := by
    linear_combination v₀.1 * h1 + v₀.2 * h2
  rw [hv, mul_one] at h3
  have hk' : 0 ≤ 1 - k := by linarith
  rcases eq_or_lt_of_le hk0 with hk | hk
  · rw [← hk] at h3
    linarith
  · nlinarith

theorem frame_zero (v₀ : ℝ × ℝ) (ψ₀ k : ℝ) (τ w : ℝ × ℝ × ℝ) : frame v₀ ψ₀ 0 k τ w = w := by
  simp [frame]

theorem frame_one (v₀ : ℝ × ℝ) (ψ₀ k : ℝ) (τ w : ℝ × ℝ × ℝ) :
    frame v₀ ψ₀ 1 k τ w = ((0 : ℝ), turn v₀ ψ₀ k (flat τ w)) := by
  simp [frame]

/-- The frame depends smoothly on all its arguments. -/
theorem contDiff_frame (v₀ : ℝ × ℝ) (ψ₀ : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      frame v₀ ψ₀ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold frame turn rot flat
  fun_prop

/-- Two vectors of space, the first with a non-zero first coordinate and the second a non-zero
vector of the plane `x = 0`, are linearly independent. -/
theorem linearIndependent_of_fst {τ' : ℝ × ℝ × ℝ} (hτ : τ'.1 ≠ 0) {f : ℝ × ℝ} (hf : f ≠ 0) :
    LinearIndependent ℝ ![τ', ((0 : ℝ), f)] := by
  rw [LinearIndependent.pair_iff]
  intro x y h
  have h1 := congrArg Prod.fst h
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, Prod.fst_zero] at h1
  have hx : x = 0 := by
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h'
    · exact absurd h' hτ
  refine ⟨hx, ?_⟩
  rw [hx, zero_smul, zero_add] at h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_snd, Prod.snd_zero] at h2
  rcases smul_eq_zero.1 h2 with h' | h'
  · exact h'
  · exact absurd h' hf

/-- Where the frame has reached the plane `x = 0`, it is independent of every vector with a
non-zero first coordinate. -/
theorem linearIndependent_frame_one (hv : v₀.1 ^ 2 + v₀.2 ^ 2 = 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hf : 0 < (flat τ w).1 * v₀.1 + (flat τ w).2 * v₀.2) {τ' : ℝ × ℝ × ℝ} (hτ : τ'.1 ≠ 0) :
    LinearIndependent ℝ ![τ', frame v₀ ψ₀ 1 k τ w] := by
  rw [frame_one]
  exact linearIndependent_of_fst hτ (turn_ne_zero hv hk0 hk1 hf)

/-- While the flat part is not turned, the frame is a positive multiple of `w` modulo `τ`, so
it is independent of `τ`. -/
theorem linearIndependent_frame_zero (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hτ : τ.1 ≠ 0)
    (h : LinearIndependent ℝ ![τ, w]) : LinearIndependent ℝ ![τ, frame v₀ ψ₀ m 0 τ w] := by
  have e : frame v₀ ψ₀ m 0 τ w = ((1 - m) + m * τ.1 ^ 2) • w - (m * (w.1 * τ.1)) • τ := by
    rw [frame, turn_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [flat, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
      ring
    · simp only [flat, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        Prod.snd_sub, Prod.fst_sub]
      ring
    · simp only [flat, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
      ring
  have hpos : 0 < (1 - m) + m * τ.1 ^ 2 := by
    have h1 : 0 < τ.1 ^ 2 := by positivity
    rcases eq_or_lt_of_le hm1 with hm | hm
    · rw [hm]
      linarith
    · nlinarith
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  rw [e, smul_sub, smul_smul, smul_smul, ← add_sub_assoc, add_sub_right_comm, ← sub_smul] at hxy
  obtain ⟨h1, h2⟩ := h _ _ hxy
  have hy : y = 0 := by
    rcases mul_eq_zero.1 h2 with h' | h'
    · exact h'
    · exact absurd h' hpos.ne'
  rw [hy, zero_mul, sub_zero] at h1
  exact ⟨h1, hy⟩

end Frame

/-- The frame of `w` modulo `τ` at the point `p`: the vector `w` flattened by the fraction `u_m`
where `|p.1 - x₀| ≤ 9 r / 10` and turned by the fraction `u_k` where `|p.1 - x₀| ≤ 7 r / 8`; the
vector `w` itself where `15 r / 16 ≤ |p.1 - x₀|`. -/
def dipFrame (x₀ r : ℝ) (v₀ : ℝ × ℝ) (ψ₀ um uk : ℝ) (p τ w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  frame v₀ ψ₀ (um * plateau (9 * r / 10) (15 * r / 16) (p.1 - x₀))
    (uk * plateau (7 * r / 8) (9 * r / 10) (p.1 - x₀)) τ w

section DipFrame

variable {x₀ r : ℝ} {v₀ : ℝ × ℝ} {ψ₀ um uk : ℝ} {p τ w : ℝ × ℝ × ℝ}

/-- Near the ends of the tube the vector is not changed. -/
theorem dipFrame_of_le (hr : 0 < r) (h : 15 * r / 16 ≤ |p.1 - x₀|) :
    dipFrame x₀ r v₀ ψ₀ um uk p τ w = w := by
  rw [dipFrame, plateau_eq_zero (by positivity) (by linarith) h, mul_zero, frame_zero]

theorem dipFrame_zero (x₀ r : ℝ) (v₀ : ℝ × ℝ) (ψ₀ uk : ℝ) (p τ w : ℝ × ℝ × ℝ) :
    dipFrame x₀ r v₀ ψ₀ 0 uk p τ w = w := by
  rw [dipFrame, zero_mul, frame_zero]

/-- In the middle of the tube the vector flattened and turned all the way is the rotated vector
`v₀` of the plane `x = 0`. -/
theorem dipFrame_one (hr : 0 < r) (h : |p.1 - x₀| ≤ 7 * r / 8) :
    dipFrame x₀ r v₀ ψ₀ 1 1 p τ w = ((0 : ℝ), rot ψ₀ v₀) := by
  rw [dipFrame, plateau_eq_one (by positivity) (by linarith) (by linarith),
    plateau_eq_one (by positivity) (by linarith) h, mul_one, frame_one, turn_one]

/-- The frame is independent of the velocity `τ'` of the pushed strand. Here `τ` is the velocity
of the strand before the push, with a non-zero first coordinate as `τ'`; the two agree where the
strand is not pushed, and the frame has been flattened all the way before it is turned or the
strand is pushed. -/
theorem linearIndependent_dipFrame (hr : 0 < r) (hv : v₀.1 ^ 2 + v₀.2 ^ 2 = 1) (hm0 : 0 ≤ um)
    (hm1 : um ≤ 1) (hk0 : 0 ≤ uk) (hk1 : uk ≤ 1) (hmk : 0 < uk → um = 1) (hτ : τ.1 ≠ 0)
    (h : LinearIndependent ℝ ![τ, w]) (hf : 0 < (flat τ w).1 * v₀.1 + (flat τ w).2 * v₀.2)
    {τ' : ℝ × ℝ × ℝ} (hτ' : τ'.1 ≠ 0) (h' : um < 1 ∨ 7 * r / 8 < |p.1 - x₀| → τ' = τ) :
    LinearIndependent ℝ ![τ', dipFrame x₀ r v₀ ψ₀ um uk p τ w] := by
  unfold dipFrame
  have hm := dipPoint_fraction_mem hm0 hm1 (9 * r / 10) (15 * r / 16) (p.1 - x₀)
  have hk := dipPoint_fraction_mem hk0 hk1 (7 * r / 8) (9 * r / 10) (p.1 - x₀)
  by_cases hone : um * plateau (9 * r / 10) (15 * r / 16) (p.1 - x₀) = 1
  · rw [hone]
    exact linearIndependent_frame_one hv hk.1 hk.2 hf hτ'
  · have key : uk * plateau (7 * r / 8) (9 * r / 10) (p.1 - x₀) = 0 ∧ τ' = τ := by
      by_cases hum : um = 1
      · have hp : 9 * r / 10 ≤ |p.1 - x₀| := by
          by_contra hc
          exact hone (by
            rw [hum, one_mul, plateau_eq_one (by positivity) (by linarith) (not_le.1 hc).le])
        exact ⟨by rw [plateau_eq_zero (by positivity) (by linarith) hp, mul_zero],
          h' (Or.inr (by linarith))⟩
      · have huk : uk = 0 := by
          by_contra hc
          exact hum (hmk (lt_of_le_of_ne hk0 (Ne.symm hc)))
        exact ⟨by rw [huk, zero_mul], h' (Or.inl (lt_of_le_of_ne hm1 hum))⟩
    rw [key.1, key.2]
    exact linearIndependent_frame_zero hm.1 hm.2 hτ h

/-- The frame depends smoothly on the two fractions, the point and the two vectors. -/
theorem contDiff_dipFrame (x₀ r : ℝ) (v₀ : ℝ × ℝ) (ψ₀ : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      dipFrame x₀ r v₀ ψ₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hP : ∀ a b : ℝ, ContDiff ℝ ∞
      fun x : ℝ × ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => plateau a b (x.2.2.1.1 - x₀) :=
    fun a b => (contDiff_plateau a b).comp (by fun_prop)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (x.1 * plateau (9 * r / 10) (15 * r / 16) (x.2.2.1.1 - x₀),
        x.2.1 * plateau (7 * r / 8) (9 * r / 10) (x.2.2.1.1 - x₀), x.2.2.2.1, x.2.2.2.2) :=
    (contDiff_fst.mul (hP _ _)).prodMk
      (((contDiff_fst.comp contDiff_snd).mul (hP _ _)).prodMk (by fun_prop))
  exact (contDiff_frame v₀ ψ₀).comp h1

end DipFrame

end ChartDip

end RibbonGraphB

end
