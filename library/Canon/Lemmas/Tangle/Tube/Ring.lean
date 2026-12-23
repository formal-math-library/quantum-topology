/-
Rings around a point of space: the curve swept by a point turning about an axis.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rings around a point of space

Space is `ℝ × ℝ × ℝ`, with the coordinates of the box of a tangle.  For a centre `c`, a point
`q` and a vector `n`, the curve

`θ ↦ c + cos (2πθ) (q - c) + sin (2πθ) (n × (q - c))`

is a closed curve through `q`; when `q - c` is perpendicular to `n` it lies in the plane through
`c` perpendicular to `n`, it turns once around `c` (in the positive sense about `n`), and it
does not pass through `c` unless `q = c`.  For a unit vector `n` it is a circle.  These rings
are the meridian loops around the strings of a tangle.

## Main definitions

* `TangleB.Tube.dot`, `TangleB.Tube.cross`: the scalar and the vector product of space.
* `TangleB.Tube.ringPoint c q n θ`: the point of the ring at the time `θ`.

## Main statements

* `TangleB.Tube.dot_ringPoint_sub`: the ring stays in the plane through `q` perpendicular to
  `n` when `q - c` is perpendicular to `n`.
* `TangleB.Tube.eq_of_ringPoint_eq`: the ring does not pass through its centre.
* `TangleB.Tube.ringPoint_down`: the ring about the downward vertical axis is a horizontal
  circle, run clockwise when seen from above.
-/

open scoped Real

noncomputable section

namespace TangleB

namespace Tube

/-- The scalar product of two vectors of space. -/
def dot (a b : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The vector product of two vectors of space. -/
def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The point at the time `θ` of the ring through `q` around the centre `c` about the axis `n`:
the point `c + cos (2πθ) (q - c) + sin (2πθ) (n × (q - c))`. -/
def ringPoint (c q n : ℝ × ℝ × ℝ) (θ : ℝ) : ℝ × ℝ × ℝ :=
  c + Real.cos (2 * π * θ) • (q - c) + Real.sin (2 * π * θ) • cross n (q - c)

/-- The scalar product is additive in its first vector: `(a - b) · n = a · n - b · n`. -/
theorem dot_sub_left (a b n : ℝ × ℝ × ℝ) : dot (a - b) n = dot a n - dot b n := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The scalar product is linear in its second vector: `a · (x u + y w) = x (a · u) + y (a · w)`. -/
theorem dot_add_smul_right (a u w : ℝ × ℝ × ℝ) (x y : ℝ) :
    dot a (x • u + y • w) = x * dot a u + y * dot a w := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The scalar product with the downward vertical unit vector is minus the height. -/
theorem dot_down (a : ℝ × ℝ × ℝ) : dot a (0, 0, -1) = -a.2.2 := by
  simp [dot]

/-- The scalar square of a nonzero vector is positive. -/
theorem dot_self_pos {a : ℝ × ℝ × ℝ} (ha : a ≠ 0) : 0 < dot a a := by
  obtain ⟨a1, a2, a3⟩ := a
  have h : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha (by rw [hcon.1, hcon.2.1, hcon.2.2]; rfl)
  change 0 < a1 * a1 + a2 * a2 + a3 * a3
  rcases h with h | h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg a2, mul_self_nonneg a3]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg a1, mul_self_nonneg a3]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg a1, mul_self_nonneg a2]

/-- The scalar product is continuous. -/
theorem continuous_dot {X : Type*} [TopologicalSpace X] {f g : X → ℝ × ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => dot (f x) (g x) := by
  unfold dot
  fun_prop

/-- The vector product is continuous. -/
theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → ℝ × ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => cross (f x) (g x) := by
  unfold cross
  fun_prop

/-- The ring depends continuously on its centre, its point, its axis and the time. -/
theorem continuous_ringPoint {X : Type*} [TopologicalSpace X] {c q n : X → ℝ × ℝ × ℝ}
    {θ : X → ℝ} (hc : Continuous c) (hq : Continuous q) (hn : Continuous n)
    (hθ : Continuous θ) : Continuous fun x => ringPoint (c x) (q x) (n x) (θ x) := by
  have h1 : Continuous fun x => cross (n x) (q x - c x) := continuous_cross hn (hq.sub hc)
  unfold ringPoint
  fun_prop

/-- The derivative of the scalar product of a curve with a fixed vector. -/
theorem hasDerivAt_dot {γ : ℝ → ℝ × ℝ × ℝ} {γ' : ℝ × ℝ × ℝ} {τ : ℝ} (h : HasDerivAt γ γ' τ)
    (v : ℝ × ℝ × ℝ) : HasDerivAt (fun s => dot (γ s) v) (dot γ' v) τ := by
  have h1 : HasDerivAt (fun s => (γ s).1) γ'.1 τ := h.fst
  have h2 : HasDerivAt (fun s => (γ s).2.1) γ'.2.1 τ := h.snd.fst
  have h3 : HasDerivAt (fun s => (γ s).2.2) γ'.2.2 τ := h.snd.snd
  exact ((h1.mul_const v.1).add (h2.mul_const v.2.1)).add (h3.mul_const v.2.2)

/-- The ring starts at its point. -/
@[simp]
theorem ringPoint_zero (c q n : ℝ × ℝ × ℝ) : ringPoint c q n 0 = q := by
  simp [ringPoint]

/-- The ring ends at its point. -/
@[simp]
theorem ringPoint_one (c q n : ℝ × ℝ × ℝ) : ringPoint c q n 1 = q := by
  simp [ringPoint]

/-- The ring through the centre itself is constant. -/
@[simp]
theorem ringPoint_self (c n : ℝ × ℝ × ℝ) (θ : ℝ) : ringPoint c c n θ = c := by
  simp [ringPoint, cross]

/-- If `q - c` is perpendicular to the axis `n`, the ring through `q` around `c` stays in the
plane through `q` perpendicular to `n`. -/
theorem dot_ringPoint_sub {c q n : ℝ × ℝ × ℝ} (h : dot (q - c) n = 0) (θ : ℝ) :
    dot (ringPoint c q n θ - q) n = 0 := by
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨n1, n2, n3⟩ := n
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h
  simp only [dot, ringPoint, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (Real.cos (2 * π * θ) - 1) * h

/-- **A ring does not pass through its centre.**  If `q - c` is perpendicular to the nonzero
axis `n` and the ring through `q` around `c` passes through `c`, then `q = c`. -/
theorem eq_of_ringPoint_eq {c q n : ℝ × ℝ × ℝ} (hn : n ≠ 0) (h0 : dot (q - c) n = 0) {θ : ℝ}
    (h : ringPoint c q n θ = c) : q = c := by
  have hn2 := dot_self_pos hn
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h
  have e3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨n1, n2, n3⟩ := n
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at h0 hn2
  simp only [ringPoint, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3
  have hCS : Real.cos (2 * π * θ) ^ 2 + Real.sin (2 * π * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  generalize Real.cos (2 * π * θ) = C at e1 e2 e3 hCS
  generalize Real.sin (2 * π * θ) = S at e1 e2 e3 hCS
  -- the scalar products of the equation with `v = q - c` and with `n × v`
  have hc : C * ((q1 - c1) ^ 2 + (q2 - c2) ^ 2 + (q3 - c3) ^ 2) = 0 := by
    linear_combination (q1 - c1) * e1 + (q2 - c2) * e2 + (q3 - c3) * e3
  have hs : S * ((n1 * n1 + n2 * n2 + n3 * n3) *
      ((q1 - c1) ^ 2 + (q2 - c2) ^ 2 + (q3 - c3) ^ 2)) = 0 := by
    linear_combination (n2 * (q3 - c3) - n3 * (q2 - c2)) * e1 +
      (n3 * (q1 - c1) - n1 * (q3 - c3)) * e2 + (n1 * (q2 - c2) - n2 * (q1 - c1)) * e3 +
      S * ((q1 - c1) * n1 + (q2 - c2) * n2 + (q3 - c3) * n3) * h0
  have hv : (q1 - c1) ^ 2 + (q2 - c2) ^ 2 + (q3 - c3) ^ 2 = 0 := by
    by_contra hne
    have hC0 : C = 0 := by
      rcases mul_eq_zero.1 hc with h | h
      · exact h
      · exact absurd h hne
    have hS0 : S = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · exact h
      · exact absurd h (mul_ne_zero hn2.ne' hne)
    rw [hC0, hS0] at hCS
    norm_num at hCS
  have s1 := sq_nonneg (q1 - c1)
  have s2 := sq_nonneg (q2 - c2)
  have s3 := sq_nonneg (q3 - c3)
  have h1 : q1 - c1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have h2 : q2 - c2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  have h3 : q3 - c3 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The ring about the downward vertical axis through a point at the height of its centre stays
at this height. -/
theorem ringPoint_down_snd_snd {c q : ℝ × ℝ × ℝ} (h : q.2.2 = c.2.2) (θ : ℝ) :
    (ringPoint c q (0, 0, -1) θ).2.2 = q.2.2 := by
  simp only [ringPoint, cross, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
  rw [h]
  ring

/-- **The horizontal ring.**  The ring about the downward vertical axis through the point in
front of its centre at the distance `r` is the horizontal circle of radius `r`, run clockwise
when seen from above. -/
theorem ringPoint_down (a z r θ : ℝ) :
    ringPoint (a, 0, z) (a, -r, z) (0, 0, -1) θ =
      (a - r * Real.sin (2 * π * θ), -(r * Real.cos (2 * π * θ)), z) := by
  simp only [ringPoint, cross, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

end Tube

end TangleB
