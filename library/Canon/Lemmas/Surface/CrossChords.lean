/-
Chords of the unit circle: a homeomorphism of the circle keeps two chords crossing.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Crossing chords of the unit circle

Two chords of the unit circle of the Euclidean plane cross at an interior point exactly when the
end points of each lie on different sides of the other.  This is a property of the cyclic order of
the four end points on the circle, and so it is kept by every homeomorphism of the circle.

* `Surface.exists_chord_crossing`: in coordinates, two chords cross at interior points when the
  end points of the second lie strictly on different sides of the line of the first;
* `Surface.exists_lineMap_eq_lineMap_of_image_sphere`: a continuous bijection of the unit circle
  carries the two points of the horizontal axis, a point of the upper half circle and a point of
  the lower half circle to four points whose chords cross;
* `Surface.exists_crossing_chords_of_image_sphere`: the same for a map between the boundary
  circles of two discs in charts of two spaces.

The proof uses that the two open half circles are connected, so that their images lie each on
one side of the chord through the images of the two axis points, and that the circle has points
on both sides of every chord.
-/

open Metric Set

namespace Surface

/-! ### Plane geometry in coordinates -/

/-- The value at `(x₀, x₁)` of the affine function that vanishes on the line through the points
`(a₀, a₁)` and `(c₀, c₁)` of the plane: positive on one side of the line, negative on the
other. -/
def chordSide (a₀ a₁ c₀ c₁ x₀ x₁ : ℝ) : ℝ :=
  -(c₁ - a₁) * (x₀ - a₀) + (c₀ - a₀) * (x₁ - a₁)

/-- The function `Surface.chordSide` is affine in the point. -/
theorem chordSide_lineMap (a₀ a₁ c₀ c₁ p₀ p₁ q₀ q₁ t : ℝ) :
    chordSide a₀ a₁ c₀ c₁ (p₀ + t * (q₀ - p₀)) (p₁ + t * (q₁ - p₁)) =
      (1 - t) * chordSide a₀ a₁ c₀ c₁ p₀ p₁ + t * chordSide a₀ a₁ c₀ c₁ q₀ q₁ := by
  unfold chordSide
  ring

/-- Two different points of the plane have positive squared distance. -/
theorem sq_sub_add_sq_sub_pos {a₀ a₁ c₀ c₁ : ℝ} (hac : ¬ (a₀ = c₀ ∧ a₁ = c₁)) :
    0 < (c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2 := by
  by_contra hD
  have h0 : (c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2 = 0 := le_antisymm (not_lt.1 hD) (by positivity)
  have h1 : (c₀ - a₀) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (c₁ - a₁)]) (sq_nonneg _)
  have h2 : (c₁ - a₁) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (c₀ - a₀)]) (sq_nonneg _)
  have h3 : c₀ - a₀ = 0 := by simpa using h1
  have h4 : c₁ - a₁ = 0 := by simpa using h2
  exact hac ⟨by linarith, by linarith⟩

/-- A point on the line through two different points `a`, `c` of the unit circle is
`a + s (c - a)` for a real number `s`, and the square of its distance to the origin is
`1 + s (s - 1) |c - a|²`. -/
theorem exists_eq_add_mul_of_chordSide_eq_zero {a₀ a₁ c₀ c₁ x₀ x₁ : ℝ}
    (ha : a₀ ^ 2 + a₁ ^ 2 = 1) (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (hac : ¬ (a₀ = c₀ ∧ a₁ = c₁))
    (h : chordSide a₀ a₁ c₀ c₁ x₀ x₁ = 0) :
    ∃ s : ℝ, x₀ = a₀ + s * (c₀ - a₀) ∧ x₁ = a₁ + s * (c₁ - a₁) ∧
      x₀ ^ 2 + x₁ ^ 2 = 1 + s * (s - 1) * ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) := by
  have hD := sq_sub_add_sq_sub_pos hac
  unfold chordSide at h
  have hv₀ : x₀ - a₀ = ((x₀ - a₀) * (c₀ - a₀) + (x₁ - a₁) * (c₁ - a₁)) /
      ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) * (c₀ - a₀) := by
    field_simp
    linear_combination (-(c₁ - a₁)) * h
  have hv₁ : x₁ - a₁ = ((x₀ - a₀) * (c₀ - a₀) + (x₁ - a₁) * (c₁ - a₁)) /
      ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) * (c₁ - a₁) := by
    field_simp
    linear_combination (c₀ - a₀) * h
  generalize ((x₀ - a₀) * (c₀ - a₀) + (x₁ - a₁) * (c₁ - a₁)) /
      ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) = s at hv₀ hv₁
  have e₀ : x₀ = a₀ + s * (c₀ - a₀) := by linarith
  have e₁ : x₁ = a₁ + s * (c₁ - a₁) := by linarith
  refine ⟨s, e₀, e₁, ?_⟩
  rw [e₀, e₁]
  linear_combination (1 - s) * ha + s * hc

/-- A line through two different points of the unit circle meets the circle in these two points
only. -/
theorem eq_or_eq_of_chordSide_eq_zero {a₀ a₁ c₀ c₁ x₀ x₁ : ℝ} (ha : a₀ ^ 2 + a₁ ^ 2 = 1)
    (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (hx : x₀ ^ 2 + x₁ ^ 2 = 1) (hac : ¬ (a₀ = c₀ ∧ a₁ = c₁))
    (h : chordSide a₀ a₁ c₀ c₁ x₀ x₁ = 0) :
    (x₀ = a₀ ∧ x₁ = a₁) ∨ (x₀ = c₀ ∧ x₁ = c₁) := by
  have hD := sq_sub_add_sq_sub_pos hac
  obtain ⟨s, e₀, e₁, e⟩ := exists_eq_add_mul_of_chordSide_eq_zero ha hc hac h
  have hquad : s * (s - 1) * ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 hquad with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      rw [h4] at e₀ e₁
      exact ⟨by linarith, by linarith⟩
    · right
      have h5 : s = 1 := by linarith
      rw [h5] at e₀ e₁
      exact ⟨by linarith, by linarith⟩
  · exact absurd h3 hD.ne'

/-- The two unit vectors orthogonal to a chord of the unit circle lie strictly on the two sides
of the chord. -/
theorem exists_chordSide_pos_neg {a₀ a₁ c₀ c₁ : ℝ} (ha : a₀ ^ 2 + a₁ ^ 2 = 1)
    (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (hac : ¬ (a₀ = c₀ ∧ a₁ = c₁)) :
    ∃ x₀ x₁ : ℝ, x₀ ^ 2 + x₁ ^ 2 = 1 ∧ 0 < chordSide a₀ a₁ c₀ c₁ x₀ x₁ ∧
      chordSide a₀ a₁ c₀ c₁ (-x₀) (-x₁) < 0 := by
  have hD := sq_sub_add_sq_sub_pos hac
  have had : 2 * (a₀ * (c₀ - a₀) + a₁ * (c₁ - a₁)) + ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) = 0 := by
    linear_combination hc - ha
  unfold chordSide
  generalize c₀ - a₀ = d₀ at hD had ⊢
  generalize c₁ - a₁ = d₁ at hD had ⊢
  set r := Real.sqrt (d₀ ^ 2 + d₁ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hr2 : r ^ 2 = d₀ ^ 2 + d₁ ^ 2 := Real.sq_sqrt hD.le
  -- `κ` is the inner product of the base point with the normal vector
  set κ := -d₁ * a₀ + d₀ * a₁ with hκ
  have hκ2 : κ ^ 2 < r ^ 2 := by
    have hlag : κ ^ 2 + (a₀ * d₀ + a₁ * d₁) ^ 2 = (d₀ ^ 2 + d₁ ^ 2) * (a₀ ^ 2 + a₁ ^ 2) := by
      rw [hκ]
      ring
    have hne : a₀ * d₀ + a₁ * d₁ ≠ 0 := by
      intro h0
      rw [h0] at had
      linarith
    have hpos : 0 < (a₀ * d₀ + a₁ * d₁) ^ 2 := by positivity
    rw [ha, mul_one] at hlag
    rw [hr2]
    linarith
  have hκr : |κ| < r := abs_lt_of_sq_lt_sq hκ2 hr0.le
  have hrr : r ^ 2 / r = r := by field_simp
  refine ⟨-d₁ / r, d₀ / r, ?_, ?_, ?_⟩
  · field_simp
    rw [hr2]
    ring
  · have e : -d₁ * (-d₁ / r - a₀) + d₀ * (d₀ / r - a₁) = r ^ 2 / r - κ := by
      rw [hκ, hr2]
      field_simp
      ring
    rw [e, hrr]
    linarith [(abs_lt.1 hκr).2]
  · have e : -d₁ * (-(-d₁ / r) - a₀) + d₀ * (-(d₀ / r) - a₁) = -(r ^ 2 / r) - κ := by
      rw [hκ, hr2]
      field_simp
      ring
    rw [e, hrr]
    linarith [(abs_lt.1 hκr).1]

/-- Two chords of the unit circle cross at interior points when the end points of the second
lie strictly on different sides of the first. -/
theorem exists_chord_crossing {a₀ a₁ c₀ c₁ p₀ p₁ q₀ q₁ : ℝ} (ha : a₀ ^ 2 + a₁ ^ 2 = 1)
    (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (hp : p₀ ^ 2 + p₁ ^ 2 = 1) (hq : q₀ ^ 2 + q₁ ^ 2 = 1)
    (hac : ¬ (a₀ = c₀ ∧ a₁ = c₁))
    (hside : chordSide a₀ a₁ c₀ c₁ p₀ p₁ * chordSide a₀ a₁ c₀ c₁ q₀ q₁ < 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      a₀ + s * (c₀ - a₀) = p₀ + t * (q₀ - p₀) ∧ a₁ + s * (c₁ - a₁) = p₁ + t * (q₁ - p₁) := by
  have hD := sq_sub_add_sq_sub_pos hac
  have hpq : ¬ (p₀ = q₀ ∧ p₁ = q₁) := by
    rintro ⟨h0, h1⟩
    rw [h0, h1] at hside
    exact absurd hside (not_lt.2 (mul_self_nonneg _))
  have hpqpos : 0 < (q₀ - p₀) ^ 2 + (q₁ - p₁) ^ 2 := sq_sub_add_sq_sub_pos hpq
  -- the parameter on the second chord
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1 - t) * chordSide a₀ a₁ c₀ c₁ p₀ p₁ + t * chordSide a₀ a₁ c₀ c₁ q₀ q₁ = 0 := by
    generalize chordSide a₀ a₁ c₀ c₁ p₀ p₁ = u at hside
    generalize chordSide a₀ a₁ c₀ c₁ q₀ q₁ = w at hside
    rcases lt_trichotomy u 0 with hu | hu | hu
    · have hw : 0 < w := pos_of_mul_neg_right hside hu.le
      refine ⟨u / (u - w), div_pos_of_neg_of_neg hu (by linarith), ?_, ?_⟩
      · rw [div_lt_one_of_neg (by linarith)]
        linarith
      · have : u - w ≠ 0 := by linarith
        field_simp
        ring
    · rw [hu, zero_mul] at hside
      exact absurd hside (lt_irrefl 0)
    · have hw : w < 0 := neg_of_mul_neg_right hside hu.le
      refine ⟨u / (u - w), div_pos hu (by linarith), ?_, ?_⟩
      · rw [div_lt_one (by linarith)]
        linarith
      · have : u - w ≠ 0 := by linarith
        field_simp
        ring
  rw [← chordSide_lineMap] at ht
  obtain ⟨s, e₀, e₁, e⟩ := exists_eq_add_mul_of_chordSide_eq_zero ha hc hac ht
  -- the point lies strictly inside the unit circle
  have hin : (p₀ + t * (q₀ - p₀)) ^ 2 + (p₁ + t * (q₁ - p₁)) ^ 2 =
      1 - t * (1 - t) * ((q₀ - p₀) ^ 2 + (q₁ - p₁) ^ 2) := by
    linear_combination (1 - t) * hp + t * hq
  have hpos : 0 < t * (1 - t) * ((q₀ - p₀) ^ 2 + (q₁ - p₁) ^ 2) :=
    mul_pos (mul_pos ht0 (by linarith)) hpqpos
  have hquad : s * (s - 1) * ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) < 0 := by linarith
  have hss : s * (s - 1) < 0 := by
    by_contra h
    have : 0 ≤ s * (s - 1) * ((c₀ - a₀) ^ 2 + (c₁ - a₁) ^ 2) := mul_nonneg (not_lt.1 h) hD.le
    linarith
  refine ⟨s, ⟨?_, ?_⟩, t, ⟨ht0, ht1⟩, e₀.symm, e₁.symm⟩
  · by_contra h
    have h1 : s ≤ 0 := not_lt.1 h
    have : 0 ≤ s * (s - 1) := mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
    linarith
  · by_contra h
    have h1 : 1 ≤ s := not_lt.1 h
    have : 0 ≤ s * (s - 1) := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### The unit circle of the Euclidean plane -/

/-- The coordinates of a point of the unit circle of the Euclidean plane. -/
theorem sq_add_sq_eq_one_of_mem_sphere {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have h : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← h2, h]
  norm_num

/-- A point of the Euclidean plane whose coordinates have squares adding up to one lies on the
unit circle. -/
theorem mem_sphere_of_sq_add_sq_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (h : x 0 ^ 2 + x 1 ^ 2 = 1) : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h, Real.sqrt_one]

/-- An open half of the unit circle, cut off by the horizontal axis, is connected: the upper
half for `c = 1`, the lower half for `c = -1`. -/
theorem isPreconnected_halfCircle (c : ℝ) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < c * x 1} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hz : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < c * ((1 - τ) • x + τ • y) 1 := by
    intro τ hτ
    have e : c * ((1 - τ) • x + τ • y) 1 = (1 - τ) * (c * x 1) + τ * (c * y 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    rcases eq_or_lt_of_le hτ.2 with h1 | h1
    · rw [h1]
      simpa using hy.2
    · have h3 : 0 < (1 - τ) * (c * x 1) := mul_pos (by linarith) hx.2
      have h4 : 0 ≤ τ * (c * y 1) := mul_nonneg hτ.1 hy.2.le
      linarith
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ‖(1 - τ) • x + τ • y‖ ≠ 0 := by
    intro τ hτ h0
    have h1 := hz τ hτ
    rw [norm_eq_zero.1 h0] at h1
    simp at h1
  refine ⟨(fun τ : ℝ => ‖(1 - τ) • x + τ • y‖⁻¹ • ((1 - τ) • x + τ • y)) '' Icc 0 1, ?_, ?_, ?_,
    ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne τ hτ)]
    · have h1 := hz τ hτ
      have h2 : 0 < ‖(1 - τ) • x + τ • y‖⁻¹ :=
        inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne τ hτ)))
      have e : c * (‖(1 - τ) • x + τ • y‖⁻¹ • ((1 - τ) • x + τ • y)) 1 =
          ‖(1 - τ) • x + τ • y‖⁻¹ * (c * ((1 - τ) • x + τ • y) 1) := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact mul_pos h2 h1
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    simp [mem_sphere_zero_iff_norm.1 hx.1]
  · refine ⟨1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
    simp [mem_sphere_zero_iff_norm.1 hy.1]
  · refine isPreconnected_Icc.image _ ?_
    have hc : Continuous fun τ : ℝ => (1 - τ) • x + τ • y := by fun_prop
    exact (hc.norm.continuousOn.inv₀ hne).smul hc.continuousOn

/-- A continuous real function without zeros on a connected set that is positive at one point is
positive at every point. -/
theorem pos_of_isPreconnected {α : Type*} [TopologicalSpace α] {A : Set α}
    (hA : IsPreconnected A) {g : α → ℝ} (hg : ContinuousOn g A) (hne : ∀ x ∈ A, g x ≠ 0)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hpos : 0 < g x) : 0 < g y := by
  by_contra h
  have hy0 : g y < 0 := lt_of_le_of_ne (not_lt.1 h) (hne y hy)
  obtain ⟨z, hz, hz0⟩ := hA.intermediate_value hy hx hg ⟨hy0.le, hpos.le⟩
  exact hne z hz hz0

/-- A point of the Euclidean plane with prescribed coordinates on the unit circle. -/
theorem exists_mem_sphere_of_sq_add_sq_eq_one {y₀ y₁ : ℝ} (h : y₀ ^ 2 + y₁ ^ 2 = 1) :
    ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x 0 = y₀ ∧ x 1 = y₁ :=
  ⟨!₂[y₀, y₁], mem_sphere_of_sq_add_sq_eq_one (by simpa using h), by simp, by simp⟩

/-- **Crossing chords.**  Let `f` map the unit circle of the Euclidean plane continuously and
bijectively onto itself, and let `Q 0`, `Q 2` be the two points of the circle on the horizontal
axis, `Q 1` a point of the upper half circle and `Q 3` a point of the lower half circle.  Then the
chord from `f (Q 0)` to `f (Q 2)` and the chord from `f (Q 1)` to `f (Q 3)` cross at an interior
point of both: the pair `f (Q 0)`, `f (Q 2)` separates `f (Q 1)` from `f (Q 3)` on the circle. -/
theorem exists_lineMap_eq_lineMap_of_image_sphere
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContinuousOn f (sphere 0 1)) (hinj : InjOn f (sphere 0 1))
    (himg : f '' sphere 0 1 = sphere 0 1) {Q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hQ : ∀ i, Q i ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h0 : Q 0 1 = 0) (h2 : Q 2 1 = 0) (h02 : Q 0 ≠ Q 2) (h1 : 0 < Q 1 1) (h3 : Q 3 1 < 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap (f (Q 0)) (f (Q 2)) s = AffineMap.lineMap (f (Q 1)) (f (Q 3)) t := by
  have hfS : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx => himg ▸ mem_image_of_mem f hx
  have hsq : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x 0 ^ 2 + x 1 ^ 2 = 1 :=
    fun x hx => sq_add_sq_eq_one_of_mem_sphere hx
  have hext : ∀ x y : EuclideanSpace ℝ (Fin 2), x 0 = y 0 → x 1 = y 1 → x = y := by
    intro x y e0 e1
    ext i
    fin_cases i
    · exact e0
    · exact e1
  have ha := hsq _ (hfS _ (hQ 0))
  have hc := hsq _ (hfS _ (hQ 2))
  have hac : ¬ (f (Q 0) 0 = f (Q 2) 0 ∧ f (Q 0) 1 = f (Q 2) 1) := by
    rintro ⟨e0, e1⟩
    exact h02 (hinj (hQ 0) (hQ 2) (hext _ _ e0 e1))
  -- the side of the image chord on which the image of a point lies
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    chordSide (f (Q 0) 0) (f (Q 0) 1) (f (Q 2) 0) (f (Q 2) 1) (f x 0) (f x 1) with hg
  have hgc : ContinuousOn g (sphere 0 1) := by
    have c0 : ContinuousOn (fun x => f x 0) (sphere 0 1) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hf
    have c1 : ContinuousOn (fun x => f x 1) (sphere 0 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hf
    exact (continuousOn_const.mul (c0.sub continuousOn_const)).add
      (continuousOn_const.mul (c1.sub continuousOn_const))
  have hg0 : g (Q 0) = 0 := by
    simp only [hg, chordSide]
    ring
  have hg2 : g (Q 2) = 0 := by
    simp only [hg, chordSide]
    ring
  have hzero : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, g x = 0 → x = Q 0 ∨ x = Q 2 := by
    intro x hx h
    rcases eq_or_eq_of_chordSide_eq_zero ha hc (hsq _ (hfS x hx)) hac h with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact Or.inl (hinj hx (hQ 0) (hext _ _ e0 e1))
    · exact Or.inr (hinj hx (hQ 2) (hext _ _ e0 e1))
  -- the points of the circle on the horizontal axis
  have haxis : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, x 1 = 0 → x = Q 0 ∨ x = Q 2 := by
    intro x hx hx1
    have e := hsq x hx
    have e0 := hsq _ (hQ 0)
    have e2 := hsq _ (hQ 2)
    rw [hx1] at e
    rw [h0] at e0
    rw [h2] at e2
    have hne : Q 0 0 ≠ Q 2 0 := fun h => h02 (hext _ _ h (by rw [h0, h2]))
    have k1 : (x 0 - Q 0 0) * (x 0 + Q 0 0) = 0 := by linear_combination e - e0
    have k2 : (Q 2 0 - Q 0 0) * (Q 2 0 + Q 0 0) = 0 := by linear_combination e2 - e0
    have k3 : Q 2 0 = -Q 0 0 := by
      rcases mul_eq_zero.1 k2 with h | h
      · exact absurd (by linarith) hne
      · linarith
    rcases mul_eq_zero.1 k1 with h | h
    · exact Or.inl (hext _ _ (by linarith) (by rw [hx1, h0]))
    · exact Or.inr (hext _ _ (by linarith) (by rw [hx1, h2]))
  -- the two open half circles
  have hU := isPreconnected_halfCircle 1
  have hL := isPreconnected_halfCircle (-1)
  have hcase : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x ∈ {x : EuclideanSpace ℝ (Fin 2) | x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        0 < 1 * x 1} ∨
      x ∈ {x : EuclideanSpace ℝ (Fin 2) | x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        0 < -1 * x 1} ∨ x = Q 0 ∨ x = Q 2 := by
    intro x hx
    rcases lt_trichotomy (x 1) 0 with h | h | h
    · exact Or.inr (Or.inl ⟨hx, by linarith⟩)
    · exact Or.inr (Or.inr (haxis x hx h))
    · exact Or.inl ⟨hx, by linarith⟩
  have hneU : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < 1 * x 1}, g x ≠ 0 := by
    rintro x ⟨hx, hpos⟩ h
    rcases hzero x hx h with rfl | rfl
    · rw [h0] at hpos
      simp at hpos
    · rw [h2] at hpos
      simp at hpos
  have hneL : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < -1 * x 1}, g x ≠ 0 := by
    rintro x ⟨hx, hpos⟩ h
    rcases hzero x hx h with rfl | rfl
    · rw [h0] at hpos
      simp at hpos
    · rw [h2] at hpos
      simp at hpos
  have hQ1 : Q 1 ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < 1 * x 1} := ⟨hQ 1, by linarith⟩
  have hQ3 : Q 3 ∈ {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < -1 * x 1} := ⟨hQ 3, by linarith⟩
  have hgU : ContinuousOn g {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < 1 * x 1} := hgc.mono fun x hx => hx.1
  have hgL : ContinuousOn g {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < -1 * x 1} := hgc.mono fun x hx => hx.1
  -- points of the circle whose images lie on the two sides of the image chord
  obtain ⟨y₀, y₁, hy, hypos, hyneg⟩ := exists_chordSide_pos_neg ha hc hac
  obtain ⟨yp, hypS, hyp0, hyp1⟩ := exists_mem_sphere_of_sq_add_sq_eq_one hy
  obtain ⟨yn, hynS, hyn0, hyn1⟩ := exists_mem_sphere_of_sq_add_sq_eq_one
    (show (-y₀) ^ 2 + (-y₁) ^ 2 = 1 by rw [neg_sq, neg_sq]; exact hy)
  obtain ⟨xp, hxpS, hxp⟩ : yp ∈ f '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [himg]
    exact hypS
  obtain ⟨xn, hxnS, hxn⟩ : yn ∈ f '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [himg]
    exact hynS
  have hgp : 0 < g xp := by
    simp only [hg, hxp, hyp0, hyp1]
    exact hypos
  have hgn : g xn < 0 := by
    simp only [hg, hxn, hyn0, hyn1]
    exact hyneg
  -- the images of the two half circles lie on different sides
  have hside : g (Q 1) * g (Q 3) < 0 := by
    have h1ne := hneU _ hQ1
    have h3ne := hneL _ hQ3
    by_contra hcon
    have hnn : 0 ≤ g (Q 1) * g (Q 3) := not_lt.1 hcon
    rcases lt_or_gt_of_ne h1ne with hneg | hpos
    · -- both negative: the function is negative on both half circles
      have h3neg : g (Q 3) < 0 := by
        by_contra h
        have : 0 < g (Q 3) := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h3ne)
        nlinarith
      have hUneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < 1 * x 1}, g x < 0 := by
        intro x hx
        have := pos_of_isPreconnected hU (g := fun x => -g x) hgU.neg
          (fun x hx => neg_ne_zero.2 (hneU x hx)) hQ1 hx (by simpa using hneg)
        simpa using this
      have hLneg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < -1 * x 1}, g x < 0 := by
        intro x hx
        have := pos_of_isPreconnected hL (g := fun x => -g x) hgL.neg
          (fun x hx => neg_ne_zero.2 (hneL x hx)) hQ3 hx (by simpa using h3neg)
        simpa using this
      rcases hcase xp hxpS with h | h | h | h
      · exact absurd hgp (not_lt.2 (hUneg xp h).le)
      · exact absurd hgp (not_lt.2 (hLneg xp h).le)
      · rw [h, hg0] at hgp
        exact lt_irrefl 0 hgp
      · rw [h, hg2] at hgp
        exact lt_irrefl 0 hgp
    · have h3pos : 0 < g (Q 3) := by
        by_contra h
        have : g (Q 3) < 0 := lt_of_le_of_ne (not_lt.1 h) h3ne
        nlinarith
      have hUpos : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < 1 * x 1}, 0 < g x :=
        fun x hx => pos_of_isPreconnected hU hgU hneU hQ1 hx hpos
      have hLpos : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) |
          x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < -1 * x 1}, 0 < g x :=
        fun x hx => pos_of_isPreconnected hL hgL hneL hQ3 hx h3pos
      rcases hcase xn hxnS with h | h | h | h
      · exact absurd hgn (not_lt.2 (hUpos xn h).le)
      · exact absurd hgn (not_lt.2 (hLpos xn h).le)
      · rw [h, hg0] at hgn
        exact lt_irrefl 0 hgn
      · rw [h, hg2] at hgn
        exact lt_irrefl 0 hgn
  obtain ⟨s, hs, t, ht, e0, e1⟩ := exists_chord_crossing ha hc (hsq _ (hfS _ (hQ 1)))
    (hsq _ (hfS _ (hQ 3))) hac hside
  refine ⟨s, hs, t, ht, hext _ _ ?_ ?_⟩
  · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith

/-- **Crossing chords in a second chart.**  Let `W₀` and `W` be embeddings of the Euclidean plane
into spaces `X` and `Y`, and let `Θ` map the image under `W₀` of the unit circle continuously and
bijectively onto its image under `W`.  Let `Q 0`, `Q 2` be the two points of the unit circle on
the horizontal axis, `Q 1` a point of the upper half circle and `Q 3` a point of the lower half
circle.  Then the four points `Θ (W₀ (Q i))` are the images under `W` of four different points
`P i` of the unit circle such that the chord from `P 0` to `P 2` and the chord from `P 1` to
`P 3` cross at an interior point of both. -/
theorem exists_crossing_chords_of_image_sphere {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {W₀ : EuclideanSpace ℝ (Fin 2) → X} {W : EuclideanSpace ℝ (Fin 2) → Y}
    (hW₀ : Continuous W₀) (hW₀inj : Function.Injective W₀) (hW : Topology.IsEmbedding W)
    {Θ : X → Y} (hΘ : ContinuousOn Θ (W₀ '' sphere 0 1)) (hΘinj : InjOn Θ (W₀ '' sphere 0 1))
    (hsph : Θ '' (W₀ '' sphere 0 1) = W '' sphere 0 1)
    {Q : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hQ : ∀ i, Q i ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (h0 : Q 0 1 = 0) (h2 : Q 2 1 = 0) (h02 : Q 0 ≠ Q 2) (h1 : 0 < Q 1 1) (h3 : Q 3 1 < 0) :
    ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖P i‖ = 1) ∧ Function.Injective P ∧
      (∀ i, W (P i) = Θ (W₀ (Q i))) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P 0) (P 2) s = AffineMap.lineMap (P 1) (P 3) t := by
  -- the map of the unit circle to itself induced by `Θ`
  have hex : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, W y = Θ (W₀ x) := by
    intro x hx
    have : Θ (W₀ x) ∈ W '' sphere 0 1 := hsph ▸ mem_image_of_mem Θ (mem_image_of_mem W₀ hx)
    obtain ⟨y, hy, e⟩ := this
    exact ⟨y, hy, e⟩
  classical
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x =>
    if h : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 then (hex x h).choose else x
  have hfS : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ W (f x) = Θ (W₀ x) := by
    intro x hx
    have e : f x = (hex x hx).choose := dif_pos hx
    rw [e]
    exact (hex x hx).choose_spec
  have hf : ContinuousOn f (sphere 0 1) := by
    rw [hW.continuousOn_iff]
    have hc : ContinuousOn (fun x => Θ (W₀ x)) (sphere 0 1) :=
      hΘ.comp hW₀.continuousOn fun x hx => mem_image_of_mem W₀ hx
    exact hc.congr fun x hx => (hfS x hx).2
  have hinj : InjOn f (sphere 0 1) := by
    intro x hx y hy h
    have e : Θ (W₀ x) = Θ (W₀ y) := by rw [← (hfS x hx).2, ← (hfS y hy).2, h]
    exact hW₀inj (hΘinj (mem_image_of_mem W₀ hx) (mem_image_of_mem W₀ hy) e)
  have himg : f '' sphere 0 1 = sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hfS x hx).1
    · intro hy
      have : W y ∈ Θ '' (W₀ '' sphere 0 1) := hsph ▸ mem_image_of_mem W hy
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := this
      exact ⟨x, hx, hW.injective ((hfS x hx).2.trans e)⟩
  have hQinj : Function.Injective Q := by
    have hne : ∀ i j : Fin 4, Q i 1 ≠ Q j 1 → Q i ≠ Q j := fun i j h e => h (by rw [e])
    intro i j hij
    by_contra hne'
    fin_cases i <;> fin_cases j <;> first
      | exact hne' rfl
      | exact h02 hij
      | exact h02 hij.symm
      | (refine hne _ _ ?_ hij; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
  refine ⟨fun i => f (Q i), fun i => mem_sphere_zero_iff_norm.1 (hfS _ (hQ i)).1,
    fun i j hij => hQinj (hinj (hQ i) (hQ j) hij), fun i => (hfS _ (hQ i)).2,
    exists_lineMap_eq_lineMap_of_image_sphere hf hinj himg hQ h0 h2 h02 h1 h3⟩

end Surface
