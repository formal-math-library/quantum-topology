/-
Chords and caps of the unit disc of the plane.
-/
import Canon.Lemmas.Surface.ArcChain
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeNormalForm
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Chords and caps of the unit disc

A chord of the unit circle of the plane cuts the closed unit disc into two caps.  This file
collects the plane geometry that is needed to attach discs and bands to a round hole of a
surface: the affine function of a chord, its signs on the circle, the comparison of two caps with
a common end point, and the fact that a compact convex subset of the plane with non-empty
interior is a disc.

* `Surface.isClosedChain_four`: a closed chain of four arcs from the meetings of its arcs;
* `Surface.anglePoint`: the point of the unit circle at a given angle;
* `Surface.capFun`: the affine function that vanishes on the chord from the angle `a` to the
  angle `b` and is positive on the cap over the arc from `a` to `b`;
* `Surface.capFun_anglePoint`: its values on the unit circle;
* `Surface.sin_mul_capFun`: two caps with a common end point;
* `Surface.planeArc`, `Surface.chordArc`: arcs of the unit circle and chords as parametrised arcs;
* `Surface.openCap`, `Surface.mem_closure_openCap`, `Surface.mem_frontier_openCap`: the open cap
  over an arc, its closure and its frontier;
* `Surface.isOfType_of_convex`: a compact convex set with non-empty interior is a disc.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

/-! ### Closed chains of four arcs -/

section Chain

variable {X : Type*} [TopologicalSpace X]

/-- An arc is injective exactly when the reversed arc is. -/
theorem injective_reverseArc_iff {c : C(unitInterval, X)} :
    Injective (reverseArc c) ↔ Injective c := by
  constructor
  · intro h s t hst
    have := h (a₁ := unitInterval.symm s) (a₂ := unitInterval.symm t)
      (by simpa [reverseArc_apply] using hst)
    exact unitInterval.symm_bijective.injective this
  · intro h s t hst
    exact unitInterval.symm_bijective.injective (h hst)

/-- Four injective arcs, each ending where the next begins and the last ending where the first
begins, form a closed chain if consecutive arcs meet only at the common end point and opposite
arcs are disjoint. -/
theorem isClosedChain_four {a b c d : C(unitInterval, X)} (ha : Injective a) (hb : Injective b)
    (hc : Injective c) (hd : Injective d) (hab : a 1 = b 0) (hbc : b 1 = c 0) (hcd : c 1 = d 0)
    (hda : d 1 = a 0) (h01 : ∀ s t, a s = b t → s = 1 ∧ t = 0)
    (h12 : ∀ s t, b s = c t → s = 1 ∧ t = 0) (h23 : ∀ s t, c s = d t → s = 1 ∧ t = 0)
    (h03 : ∀ s t, a s = d t → s = 0 ∧ t = 1) (h02 : ∀ s t, a s ≠ c t)
    (h13 : ∀ s t, b s ≠ d t) : IsClosedChain [a, b, c, d] := by
  refine isClosedChain_iff.2 ⟨by simp, ?_, ?_, hda, ?_⟩
  · intro i hi
    have hi' : i < 4 := by simpa using hi
    interval_cases i <;> assumption
  · intro i hi
    have hi' : i < 3 := by
      have : i + 1 < 4 := by simpa using hi
      exact Nat.lt_of_succ_lt_succ this
    interval_cases i
    · exact hab
    · exact hbc
    · exact hcd
  · intro i j hij hj s t hst
    have hj' : j < 4 := by simpa using hj
    have hi' : i < 4 := hij.trans_le hj'.le
    interval_cases j <;> interval_cases i <;> first
      | omega
      | exact Or.inl ⟨(h01 s t hst).1, (h01 s t hst).2, rfl⟩
      | exact absurd hst (h02 s t)
      | exact Or.inl ⟨(h12 s t hst).1, (h12 s t hst).2, rfl⟩
      | exact Or.inr ⟨(h03 s t hst).1, (h03 s t hst).2, rfl, rfl⟩
      | exact absurd hst (h13 s t)
      | exact Or.inl ⟨(h23 s t hst).1, (h23 s t hst).2, rfl⟩

end Chain

/-! ### Points of the unit circle -/

/-- The point `(cos θ, sin θ)` of the unit circle of the plane. -/
def anglePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := circlePlane (Circle.exp θ)

/-- The first coordinate of the point of the unit circle at the angle `θ`. -/
@[simp]
theorem anglePoint_apply_zero (θ : ℝ) : anglePoint θ 0 = Real.cos θ := by
  simp [anglePoint, circlePlane]

/-- The second coordinate of the point of the unit circle at the angle `θ`. -/
@[simp]
theorem anglePoint_apply_one (θ : ℝ) : anglePoint θ 1 = Real.sin θ := by
  simp [anglePoint, circlePlane]

/-- The points of the unit circle have norm one. -/
@[simp]
theorem norm_anglePoint (θ : ℝ) : ‖anglePoint θ‖ = 1 := norm_circlePlane _

/-- The point of the unit circle does not change when the angle grows by `2π`. -/
@[simp]
theorem anglePoint_add_two_pi (θ : ℝ) : anglePoint (θ + 2 * Real.pi) = anglePoint θ := by
  rw [anglePoint, anglePoint, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The square of the norm of a vector of the plane in coordinates. -/
theorem norm_sq_eq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Two angles less than `2π` apart that give the same point of the unit circle are equal. -/
theorem anglePoint_injective_of_abs_lt {θ θ' : ℝ} (h : |θ - θ'| < 2 * Real.pi)
    (he : anglePoint θ = anglePoint θ') : θ = θ' := by
  have h1 : Circle.exp θ = Circle.exp θ' := injective_circlePlane he
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi := Real.pi_pos
  rw [abs_lt] at h
  have h2 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [h.2]
  have h3 : (-1 : ℝ) * (2 * Real.pi) < m * (2 * Real.pi) := by linarith [h.1]
  have h4 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right h3 (by positivity)
  have h6 : m = 0 := by
    have h4' : m < 1 := by exact_mod_cast h4
    have h5' : -1 < m := by exact_mod_cast h5
    omega
  rw [hm, h6]
  simp

/-- Every unit vector of the plane is the point of the unit circle at an angle in `[0, 2π)`. -/
theorem exists_anglePoint_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), anglePoint θ = v := by
  have hv' : v ∈ range circlePlane := by
    rw [range_circlePlane, mem_sphere_zero_iff_norm]
    exact hv
  obtain ⟨z, rfl⟩ := hv'
  have hpi := Real.pi_pos
  rcases le_or_gt 0 (Complex.arg (z : ℂ)) with h0 | h0
  · refine ⟨Complex.arg (z : ℂ), ⟨h0, ?_⟩, ?_⟩
    · linarith [Complex.arg_le_pi (z : ℂ)]
    · rw [anglePoint, Circle.exp_arg]
  · refine ⟨Complex.arg (z : ℂ) + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg (z : ℂ)]
    · rw [anglePoint_add_two_pi, anglePoint, Circle.exp_arg]

/-- The scalar product of a vector of the closed unit disc with a unit vector is at most one. -/
theorem mul_cos_add_mul_sin_le_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) (θ : ℝ) :
    v 0 * Real.cos θ + v 1 * Real.sin θ ≤ 1 := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_eq_plane]
    exact pow_le_one₀ (norm_nonneg v) hv
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (v 0 * Real.sin θ - v 1 * Real.cos θ),
    sq_nonneg (v 0 * Real.cos θ + v 1 * Real.sin θ - 1)]

/-- A vector of the closed unit disc whose scalar product with a unit vector is one is that
unit vector. -/
theorem eq_anglePoint_of_mul_cos_add_mul_sin_eq_one {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1)
    {θ : ℝ} (h : v 0 * Real.cos θ + v 1 * Real.sin θ = 1) : v = anglePoint θ := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_eq_plane]
    exact pow_le_one₀ (norm_nonneg v) hv
  have h2 : (v 0 - Real.cos θ) ^ 2 + (v 1 - Real.sin θ) ^ 2 ≤ 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h3 : v 0 - Real.cos θ = 0 := by
    nlinarith [sq_nonneg (v 0 - Real.cos θ), sq_nonneg (v 1 - Real.sin θ)]
  have h4 : v 1 - Real.sin θ = 0 := by
    nlinarith [sq_nonneg (v 0 - Real.cos θ), sq_nonneg (v 1 - Real.sin θ)]
  ext i
  fin_cases i
  · simpa using sub_eq_zero.1 h3
  · simpa using sub_eq_zero.1 h4

/-! ### The affine function of a chord -/

/-- The affine function on the plane that vanishes on the chord of the unit circle from the
angle `a` to the angle `b` and is positive on the side of the arc from `a` to `b`:
`v ↦ ⟨v, (cos m, sin m)⟩ - cos w` with `m = (a + b) / 2` and `w = (b - a) / 2`. -/
def capFun (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v 0 * Real.cos ((a + b) / 2) + v 1 * Real.sin ((a + b) / 2) - Real.cos ((b - a) / 2)

/-- The function of a chord is continuous. -/
theorem continuous_capFun (a b : ℝ) : Continuous (capFun a b) := by
  unfold capFun
  fun_prop

/-- The function of a chord is affine along segments. -/
theorem capFun_segment (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    capFun a b ((1 - t) • u + t • v) = (1 - t) * capFun a b u + t * capFun a b v := by
  simp only [capFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The value of the function of the chord from `a` to `b` at the point of the unit circle at
the angle `θ`. -/
theorem capFun_anglePoint (a b θ : ℝ) :
    capFun a b (anglePoint θ) = 2 * Real.sin ((θ - a) / 2) * Real.sin ((b - θ) / 2) := by
  have h1 : θ = (θ - a) / 2 - (b - θ) / 2 + (a + b) / 2 := by ring
  have h2 : (b - a) / 2 = (θ - a) / 2 + (b - θ) / 2 := by ring
  simp only [capFun, anglePoint_apply_zero, anglePoint_apply_one]
  rw [h2]
  set p := (θ - a) / 2
  set q := (b - θ) / 2
  set m := (a + b) / 2
  rw [h1, Real.cos_add (p - q) m, Real.sin_add (p - q) m, Real.cos_add p q, Real.cos_sub p q,
    Real.sin_sub p q]
  linear_combination (Real.cos p * Real.cos q + Real.sin p * Real.sin q) *
    Real.sin_sq_add_cos_sq m

/-- The function of the chord from `a` to `b` vanishes at its end point at the angle `a`. -/
theorem capFun_anglePoint_left (a b : ℝ) : capFun a b (anglePoint a) = 0 := by
  rw [capFun_anglePoint]
  simp

/-- The function of the chord from `a` to `b` vanishes at its end point at the angle `b`. -/
theorem capFun_anglePoint_right (a b : ℝ) : capFun a b (anglePoint b) = 0 := by
  rw [capFun_anglePoint]
  simp

/-- The function of the chord from `a` to `b` is positive on the open arc from `a` to `b`. -/
theorem capFun_anglePoint_pos {a b θ : ℝ} (hab : b - a ≤ 2 * Real.pi) (h1 : a < θ) (h2 : θ < b) :
    0 < capFun a b (anglePoint θ) := by
  rw [capFun_anglePoint]
  have h3 : 0 < Real.sin ((θ - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 : 0 < Real.sin ((b - θ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-- The function of the chord from `a` to `b` is negative on the open arc from `b` to
`a + 2π`. -/
theorem capFun_anglePoint_neg {a b θ : ℝ} (hab : a ≤ b) (h1 : b < θ) (h2 : θ < a + 2 * Real.pi) :
    capFun a b (anglePoint θ) < 0 := by
  rw [capFun_anglePoint]
  have h3 : 0 < Real.sin ((θ - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 : Real.sin ((b - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  nlinarith

/-- The function of the chord from `a` to `b` is not negative on the arc from `a` to `b`. -/
theorem capFun_anglePoint_nonneg {a b θ : ℝ} (hab : b - a ≤ 2 * Real.pi) (h1 : a ≤ θ) (h2 : θ ≤ b) :
    0 ≤ capFun a b (anglePoint θ) := by
  rw [capFun_anglePoint]
  have h3 : 0 ≤ Real.sin ((θ - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h4 : 0 ≤ Real.sin ((b - θ) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  positivity

/-- The function of the chord from `a` to `b` is not positive on the arc from `b` to
`a + 2π`. -/
theorem capFun_anglePoint_nonpos {a b θ : ℝ} (hab : a ≤ b) (h1 : b ≤ θ)
    (h2 : θ ≤ a + 2 * Real.pi) : capFun a b (anglePoint θ) ≤ 0 := by
  rw [capFun_anglePoint]
  have h3 : 0 ≤ Real.sin ((θ - a) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h4 : Real.sin ((b - θ) / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  nlinarith

/-- The functions of the two chords with the same end points, seen from the two sides, are
opposite. -/
theorem capFun_add_two_pi (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    capFun b (a + 2 * Real.pi) v = -capFun a b v := by
  have h1 : (b + (a + 2 * Real.pi)) / 2 = (a + b) / 2 + Real.pi := by ring
  have h2 : (a + 2 * Real.pi - b) / 2 = Real.pi - (b - a) / 2 := by ring
  simp only [capFun]
  rw [h1, h2, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub]
  ring

/-- **Two caps with a common end point.**  The functions of the chords from `a'` to `b` and
from `a` to `b` differ by a multiple of the function of the tangent at the common end point. -/
theorem sin_mul_capFun (a' a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin ((b - a) / 2) * capFun a' b v =
      Real.sin ((b - a') / 2) * capFun a b v +
        Real.sin ((a - a') / 2) * (1 - (v 0 * Real.cos b + v 1 * Real.sin b)) := by
  have h1 : (a' + b) / 2 = a' / 2 + b / 2 := by ring
  have h2 : (b - a') / 2 = b / 2 - a' / 2 := by ring
  have h3 : (a + b) / 2 = a / 2 + b / 2 := by ring
  have h4 : (b - a) / 2 = b / 2 - a / 2 := by ring
  have h5 : (a - a') / 2 = a / 2 - a' / 2 := by ring
  have h6 : b = b / 2 + b / 2 := by ring
  simp only [capFun]
  rw [h1, h2, h3, h4, h5]
  set x := a' / 2
  set y := a / 2
  set z := b / 2
  rw [h6, Real.cos_add z z, Real.sin_add z z, Real.cos_add x z, Real.sin_add x z,
    Real.cos_add y z, Real.sin_add y z, Real.cos_sub z x, Real.sin_sub z x, Real.cos_sub z y,
    Real.sin_sub z y, Real.sin_sub y x]
  linear_combination (Real.sin y * Real.cos x - Real.cos y * Real.sin x) *
    Real.sin_sq_add_cos_sq z

/-! ### Arcs and chords -/

/-- The arc of the unit circle of the plane from the angle `θ₀` to the angle `θ₁`. -/
def planeArc (θ₀ θ₁ : ℝ) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) :=
  (⟨circlePlane, continuous_circlePlane⟩ : C(Circle, EuclideanSpace ℝ (Fin 2))).comp
    (angleArc θ₀ θ₁)

/-- The arc of the unit circle at the parameter `s`. -/
theorem planeArc_apply (θ₀ θ₁ : ℝ) (s : unitInterval) :
    planeArc θ₀ θ₁ s = anglePoint ((1 - (s : ℝ)) * θ₀ + s * θ₁) := rfl

/-- The arc of the unit circle begins at the angle `θ₀`. -/
@[simp]
theorem planeArc_zero (θ₀ θ₁ : ℝ) : planeArc θ₀ θ₁ 0 = anglePoint θ₀ := by
  simp [planeArc_apply]

/-- The arc of the unit circle ends at the angle `θ₁`. -/
@[simp]
theorem planeArc_one (θ₀ θ₁ : ℝ) : planeArc θ₀ θ₁ 1 = anglePoint θ₁ := by
  simp [planeArc_apply]

/-- An arc of the unit circle between two different angles less than `2π` apart is
injective. -/
theorem injective_planeArc {θ₀ θ₁ : ℝ} (hne : θ₀ ≠ θ₁) (h : |θ₁ - θ₀| < 2 * Real.pi) :
    Injective (planeArc θ₀ θ₁) := by
  intro s t hst
  rw [planeArc_apply, planeArc_apply] at hst
  have h1 : (1 - (s : ℝ)) * θ₀ + s * θ₁ - ((1 - (t : ℝ)) * θ₀ + t * θ₁) =
      ((s : ℝ) - t) * (θ₁ - θ₀) := by ring
  have h2 : |(s : ℝ) - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have h3 := anglePoint_injective_of_abs_lt (by
    rw [h1, abs_mul]
    calc |(s : ℝ) - t| * |θ₁ - θ₀| ≤ 1 * |θ₁ - θ₀| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ < 2 * Real.pi := by rwa [one_mul]) hst
  have h4 : ((s : ℝ) - t) * (θ₁ - θ₀) = 0 := by rw [← h1]; linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact Subtype.ext (by linarith)
  · exact absurd (by linarith) hne

/-- Every point of the unit circle at an angle between `θ₀` and `θ₁` lies on the arc from `θ₀`
to `θ₁`. -/
theorem anglePoint_mem_range_planeArc {θ₀ θ₁ θ : ℝ} (h01 : θ₀ < θ₁) (h0 : θ₀ ≤ θ) (h1 : θ ≤ θ₁) :
    anglePoint θ ∈ range (planeArc θ₀ θ₁) := by
  have h2 : 0 < θ₁ - θ₀ := by linarith
  refine ⟨⟨(θ - θ₀) / (θ₁ - θ₀), div_nonneg (by linarith) h2.le,
    (div_le_one h2).2 (by linarith)⟩, ?_⟩
  rw [planeArc_apply]
  congr 1
  simp only
  field_simp
  ring

/-- The chord from the point `u` to the point `v` of the plane. -/
def chordArc (u v : EuclideanSpace ℝ (Fin 2)) : C(unitInterval, EuclideanSpace ℝ (Fin 2)) where
  toFun s := (1 - (s : ℝ)) • u + (s : ℝ) • v
  continuous_toFun := by fun_prop

/-- The chord at the parameter `s`. -/
theorem chordArc_apply (u v : EuclideanSpace ℝ (Fin 2)) (s : unitInterval) :
    chordArc u v s = (1 - (s : ℝ)) • u + (s : ℝ) • v := rfl

/-- The chord from `u` to `v` begins at `u`. -/
@[simp]
theorem chordArc_zero (u v : EuclideanSpace ℝ (Fin 2)) : chordArc u v 0 = u := by
  simp [chordArc_apply]

/-- The chord from `u` to `v` ends at `v`. -/
@[simp]
theorem chordArc_one (u v : EuclideanSpace ℝ (Fin 2)) : chordArc u v 1 = v := by
  simp [chordArc_apply]

/-- A chord between two different points is injective. -/
theorem injective_chordArc {u v : EuclideanSpace ℝ (Fin 2)} (hne : u ≠ v) :
    Injective (chordArc u v) := by
  intro s t hst
  rw [chordArc_apply, chordArc_apply] at hst
  have h1 : ((s : ℝ) - t) • (v - u) = 0 := by
    have h2 : ((s : ℝ) - t) • (v - u) =
        ((1 - (s : ℝ)) • u + (s : ℝ) • v) - ((1 - (t : ℝ)) • u + (t : ℝ) • v) := by module
    rw [h2, hst, sub_self]
  rcases smul_eq_zero.1 h1 with h3 | h3
  · exact Subtype.ext (by linarith)
  · exact absurd (sub_eq_zero.1 h3).symm hne

/-- The function of a chord along another chord. -/
theorem capFun_chordArc (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) (s : unitInterval) :
    capFun a b (chordArc u v s) = (1 - (s : ℝ)) * capFun a b u + s * capFun a b v := by
  rw [chordArc_apply, capFun_segment]

/-- A chord between two points of the closed unit disc lies in the closed unit disc. -/
theorem norm_chordArc_le {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (s : unitInterval) : ‖chordArc u v s‖ ≤ 1 := by
  rw [chordArc_apply]
  calc ‖(1 - (s : ℝ)) • u + (s : ℝ) • v‖ ≤ ‖(1 - (s : ℝ)) • u‖ + ‖(s : ℝ) • v‖ := norm_add_le _ _
    _ = (1 - (s : ℝ)) * ‖u‖ + s * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]),
        Real.norm_of_nonneg s.2.1]
    _ ≤ 1 := by nlinarith [s.2.1, s.2.2, norm_nonneg u, norm_nonneg v]

/-! ### Caps -/

/-- The open half-plane on which the function of a chord is positive is convex. -/
theorem convex_setOf_capFun_pos (a b : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 < capFun a b v} := by
  intro u hu v hv s t hs ht hst
  have h1 : s • u + t • v = (1 - t) • u + t • v := by rw [← hst]; simp
  rw [mem_ofPred_eq] at hu hv ⊢
  rw [h1, capFun_segment, ← hst]
  simp only [add_sub_cancel_right]
  rcases hs.eq_or_lt with rfl | hs'
  · have ht1 : t = 1 := by linarith
    rw [ht1]
    simpa using hv
  · have := mul_pos hs' hu
    have := mul_nonneg ht hv.le
    linarith

/-- The closed half-plane on which the function of a chord is not positive is convex. -/
theorem convex_setOf_capFun_nonpos (a b : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | capFun a b v ≤ 0} := by
  intro u hu v hv s t hs ht hst
  have h1 : s • u + t • v = (1 - t) • u + t • v := by rw [← hst]; simp
  rw [mem_ofPred_eq] at hu hv ⊢
  rw [h1, capFun_segment, ← hst]
  simp only [add_sub_cancel_right]
  have := mul_nonneg hs (neg_nonneg.2 hu)
  have := mul_nonneg ht (neg_nonneg.2 hv)
  linarith

/-- A point at which the function of a chord is not negative lies in the closure of the open
half-plane on which the function is positive. -/
theorem mem_closure_setOf_capFun_pos {a b : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hF : 0 ≤ capFun a b v) : v ∈ closure {u : EuclideanSpace ℝ (Fin 2) | 0 < capFun a b u} := by
  have hcont : Continuous fun t : ℝ => v + t • anglePoint ((a + b) / 2) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ => v + t • anglePoint ((a + b) / 2)) (𝓝[>] 0) (𝓝 v) := by
    have := hcont.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_Ioi] at ht
  show 0 < capFun a b (v + t • anglePoint ((a + b) / 2))
  simp only [capFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, anglePoint_apply_zero,
    anglePoint_apply_one] at hF ⊢
  nlinarith [Real.sin_sq_add_cos_sq ((a + b) / 2)]

/-- A unit vector lies in the closure of the complement of the closed unit disc. -/
theorem mem_closure_compl_closedBall {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    v ∈ closure (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
  have h1 : v ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    exact hv
  rw [frontier_eq_closure_inter_closure] at h1
  exact h1.2

/-- For `0 < b - a < 2π` there is a point of the open unit disc at which the function of the
chord from `a` to `b` is positive. -/
theorem exists_norm_lt_one_capFun_pos {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < 1 ∧ 0 < capFun a b u := by
  have hpi := Real.pi_pos
  have hc1 : Real.cos ((b - a) / 2) < 1 := by
    have := Real.strictAntiOn_cos (by constructor <;> linarith : (0 : ℝ) ∈ Icc 0 Real.pi)
      (by constructor <;> linarith : (b - a) / 2 ∈ Icc 0 Real.pi) (by linarith)
    simpa using this
  have hc2 : -1 ≤ Real.cos ((b - a) / 2) := Real.neg_one_le_cos _
  set t : ℝ := (1 + Real.cos ((b - a) / 2)) / 2 with ht
  refine ⟨t • anglePoint ((a + b) / 2), ?_, ?_⟩
  · rw [norm_smul, norm_anglePoint, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · simp only [capFun, PiLp.smul_apply, smul_eq_mul, anglePoint_apply_zero, anglePoint_apply_one]
    nlinarith [Real.sin_sq_add_cos_sq ((a + b) / 2)]

/-- The open cap over the arc from the angle `a` to the angle `b`: the points of the open unit
disc at which the function of the chord from `a` to `b` is positive. -/
def openCap (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball 0 1 ∩ {u | 0 < capFun a b u}

/-- The open cap is open. -/
theorem isOpen_openCap (a b : ℝ) : IsOpen (openCap a b) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_capFun a b))

/-- The open cap is convex. -/
theorem convex_openCap (a b : ℝ) : Convex ℝ (openCap a b) :=
  (convex_ball 0 1).inter (convex_setOf_capFun_pos a b)

/-- The open cap over the arc from `a` to `b`, with `0 < b - a < 2π`, is not empty. -/
theorem openCap_nonempty {a b : ℝ} (h1 : a < b) (h2 : b - a < 2 * Real.pi) :
    (openCap a b).Nonempty := by
  obtain ⟨u, hu1, hu2⟩ := exists_norm_lt_one_capFun_pos h1 h2
  exact ⟨u, mem_ball_zero_iff.2 hu1, hu2⟩

/-- The closure of the open cap lies in the closed cap. -/
theorem closure_openCap_subset (a b : ℝ) :
    closure (openCap a b) ⊆ {v | ‖v‖ ≤ 1 ∧ 0 ≤ capFun a b v} := by
  have hcl : IsClosed {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ≤ 1 ∧ 0 ≤ capFun a b v} :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_capFun a b))
  refine closure_minimal ?_ hcl
  rintro v ⟨hv1, hv2⟩
  exact ⟨(mem_ball_zero_iff.1 hv1).le, le_of_lt hv2⟩

/-- The closure of the open cap lies in the closed unit disc. -/
theorem closure_openCap_subset_closedBall (a b : ℝ) :
    closure (openCap a b) ⊆ closedBall 0 1 := fun _ hv =>
  mem_closedBall_zero_iff.2 (closure_openCap_subset a b hv).1

/-- The closed cap lies in the closure of the open cap, if the open cap is not empty. -/
theorem mem_closure_openCap {a b : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hU : (openCap a b).Nonempty) (hv : ‖v‖ ≤ 1) (hF : 0 ≤ capFun a b v) :
    v ∈ closure (openCap a b) := by
  obtain ⟨u, hu1, hu2⟩ := hU
  rw [mem_ball_zero_iff] at hu1
  have hu2 : 0 < capFun a b u := hu2
  have hcont : Continuous fun t : ℝ => (1 - t) • v + t • u := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ => (1 - t) • v + t • u) (𝓝[>] 0) (𝓝 v) := by
    have := hcont.tendsto 0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    calc ‖(1 - t) • v + t • u‖ ≤ ‖(1 - t) • v‖ + ‖t • u‖ := norm_add_le _ _
      _ = (1 - t) * ‖v‖ + t * ‖u‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
          Real.norm_of_nonneg ht.1.le]
      _ < 1 := by nlinarith [ht.1, ht.2, norm_nonneg v, norm_nonneg u]
  · show 0 < capFun a b ((1 - t) • v + t • u)
    rw [capFun_segment]
    have := mul_pos ht.1 hu2
    have := mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) hF
    linarith

/-- A point of the closed cap on the unit circle or on the chord lies on the frontier of the
open cap, if the open cap is not empty. -/
theorem mem_frontier_openCap {a b : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hU : (openCap a b).Nonempty) (hv : ‖v‖ ≤ 1) (hF : 0 ≤ capFun a b v)
    (h : ‖v‖ = 1 ∨ capFun a b v = 0) : v ∈ frontier (openCap a b) := by
  rw [(isOpen_openCap a b).frontier_eq]
  refine ⟨mem_closure_openCap hU hv hF, ?_⟩
  rintro ⟨h1, h2⟩
  rw [mem_ball_zero_iff] at h1
  have h2 : 0 < capFun a b v := h2
  rcases h with h | h <;> linarith

/-! ### Convex discs -/

/-- **A compact convex subset of the plane with non-empty interior is a disc**: it has type
`(0, 1, 0)`. -/
theorem isOfType_of_convex {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    (hc : IsCompact K) (hi : (interior K).Nonempty) : IsOfType ↥K 0 1 0 := by
  obtain ⟨h, -, h2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hi hc.isBounded
  rw [hc.isClosed.closure_eq] at h2
  exact isOfType_closedBall_euclidean.of_homeomorph
    ((h.image K).trans (Homeomorph.setCongr h2)).symm

end Surface
