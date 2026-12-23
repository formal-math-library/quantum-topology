/-
The shadow of a band over a curve of barycentric coordinates which turns against the vertical:
it stays in the ideal triangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBand

/-!
# The shadow of an angle band

The shadow of the band over a curve `y` of barycentric coordinates whose transversal makes the
angle `φ` with the vertical (`Skein.angleShadow`) is the point `y τ` moved along the quarter
turn of the velocity by a multiple of the product of the coordinates of `y τ`.  Every coordinate
moves by at most a quarter of itself (`Skein.abs_angleShadow_sub_le`), the sum of the
coordinates does not change (`Skein.angleShadow_sum`); hence over a point of the ideal triangle
the shadow is a point of the ideal triangle (`Skein.angleShadow_mem_idealTriangle`) with the same
vanishing coordinates (`Skein.angleShadow_eq_zero_iff`).  On the core the band is the curve at
its height (`Skein.angleBand_core`).
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

open KRel

/-- The coordinates of a quarter turn add up to zero. -/
theorem baryTurn_sum (v : Fin 3 → ℝ) : baryTurn v 0 + baryTurn v 1 + baryTurn v 2 = 0 := by
  simp only [baryTurn]
  have h1 : (0 : Fin 3) + 2 = 2 := rfl
  have h2 : (0 : Fin 3) + 1 = 1 := rfl
  have h3 : (1 : Fin 3) + 2 = 0 := rfl
  have h4 : (1 : Fin 3) + 1 = 2 := rfl
  have h5 : (2 : Fin 3) + 2 = 1 := rfl
  have h6 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- A coordinate of the quarter turn of a vector is bounded by one plus the sum of the squares
of its coordinates. -/
theorem abs_baryTurn_le (v : Fin 3 → ℝ) (i : Fin 3) : |baryTurn v i| ≤ 1 + ∑ j, v j ^ 2 := by
  have h : ∀ a b : ℝ, |a - b| ≤ 1 + a ^ 2 + b ^ 2 := fun a b => by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1), sq_nonneg (b - 1),
      sq_nonneg (b + 1), sq_nonneg a, sq_nonneg b]
  rw [Fin.sum_univ_three]
  simp only [baryTurn]
  fin_cases i
  · have := h (v 2) (v 1)
    have h1 : ((⟨0, by decide⟩ : Fin 3) + 2) = 2 := rfl
    have h2 : ((⟨0, by decide⟩ : Fin 3) + 1) = 1 := rfl
    simp only [h1, h2]
    nlinarith [sq_nonneg (v 0)]
  · have := h (v 0) (v 2)
    have h1 : ((⟨1, by decide⟩ : Fin 3) + 2) = 0 := rfl
    have h2 : ((⟨1, by decide⟩ : Fin 3) + 1) = 2 := rfl
    simp only [h1, h2]
    nlinarith [sq_nonneg (v 1)]
  · have := h (v 1) (v 0)
    have h1 : ((⟨2, by decide⟩ : Fin 3) + 2) = 1 := rfl
    have h2 : ((⟨2, by decide⟩ : Fin 3) + 1) = 0 := rfl
    simp only [h1, h2]
    nlinarith [sq_nonneg (v 2)]

variable {y : ℝ → Fin 3 → ℝ} {φ : ℝ → ℝ} {p : ℝ × ℝ}

/-- On the core the shadow of an angle band is the curve. -/
theorem angleShadow_zero (y : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) (τ : ℝ) :
    angleShadow y φ (τ, 0) = y τ := by
  simp [angleShadow]

/-- Where the sine of the angle vanishes the shadow of an angle band is the curve. -/
theorem angleShadow_of_sin_eq_zero (h : Real.sin (φ p.1) = 0) : angleShadow y φ p = y p.1 := by
  simp [angleShadow, h]

/-- A coordinate of the shadow of an angle band over a point of the ideal triangle differs from
the coordinate of the point by at most a quarter of it. -/
theorem abs_angleShadow_sub_le (φ : ℝ → ℝ) (hy : y p.1 ∈ idealTriangle) (i : Fin 3) :
    |angleShadow y φ p i - y p.1 i| ≤ y p.1 i / 4 := by
  obtain ⟨⟨hnn, hsum⟩, -⟩ := hy
  rw [Fin.sum_univ_three] at hsum
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  set Q : ℝ := 1 + ∑ j, deriv y p.1 j ^ 2 with hQ
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ ∑ j, deriv y p.1 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hQpos : 0 < Q := by linarith
  have hb := abs_baryTurn_le (deriv y p.1) i
  have hσ : |bandClamp p.2 * Real.sin (φ p.1)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_bandClamp_le _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have hprod : y p.1 0 * y p.1 1 * y p.1 2 ≤ y p.1 i := by
    fin_cases i
    · show y p.1 0 * y p.1 1 * y p.1 2 ≤ y p.1 0
      nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg (mul_nonneg h0 h1) h2]
    · show y p.1 0 * y p.1 1 * y p.1 2 ≤ y p.1 1
      nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg (mul_nonneg h0 h1) h2]
    · show y p.1 0 * y p.1 1 * y p.1 2 ≤ y p.1 2
      nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg (mul_nonneg h0 h1) h2]
  have hprod0 : 0 ≤ y p.1 0 * y p.1 1 * y p.1 2 := mul_nonneg (mul_nonneg h0 h1) h2
  have e : angleShadow y φ p i - y p.1 i =
      bandClamp p.2 * Real.sin (φ p.1) * (y p.1 0 * y p.1 1 * y p.1 2) / (4 * Q) *
        baryTurn (deriv y p.1) i := by
    simp [angleShadow, hQ]
  rw [e, abs_mul, abs_div, abs_mul, abs_of_nonneg hprod0, abs_of_pos (by positivity : 0 < 4 * Q)]
  calc |bandClamp p.2 * Real.sin (φ p.1)| * (y p.1 0 * y p.1 1 * y p.1 2) / (4 * Q) *
        |baryTurn (deriv y p.1) i|
      ≤ 1 * (y p.1 0 * y p.1 1 * y p.1 2) / (4 * Q) * Q := by
        refine mul_le_mul ?_ hb (abs_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσ hprod0) (by positivity)
    _ = y p.1 0 * y p.1 1 * y p.1 2 / 4 := by
        field_simp
    _ ≤ y p.1 i / 4 := by linarith

/-- The coordinates of the shadow of an angle band add up to those of the curve. -/
theorem angleShadow_sum (φ : ℝ → ℝ) (y : ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) :
    angleShadow y φ p 0 + angleShadow y φ p 1 + angleShadow y φ p 2 =
      y p.1 0 + y p.1 1 + y p.1 2 := by
  have h := baryTurn_sum (deriv y p.1)
  simp only [angleShadow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (bandClamp p.2 * Real.sin (φ p.1) * (y p.1 0 * y p.1 1 * y p.1 2) /
    (4 * (1 + ∑ i, deriv y p.1 i ^ 2))) * h

/-- A coordinate of the shadow of an angle band over a point of the ideal triangle vanishes
exactly when the coordinate of the point does. -/
theorem angleShadow_eq_zero_iff (φ : ℝ → ℝ) (hy : y p.1 ∈ idealTriangle) (i : Fin 3) :
    angleShadow y φ p i = 0 ↔ y p.1 i = 0 := by
  have h := abs_le.1 (abs_angleShadow_sub_le φ hy i)
  have hnn := hy.1.1 i
  constructor
  · intro h0
    rw [h0] at h
    linarith [h.1]
  · intro h0
    rw [h0] at h
    linarith [h.1, h.2]

/-- The shadow of an angle band over a point of the ideal triangle is a point of the ideal
triangle. -/
theorem angleShadow_mem_idealTriangle (φ : ℝ → ℝ) (hy : y p.1 ∈ idealTriangle) :
    angleShadow y φ p ∈ idealTriangle := by
  have hb : ∀ i, 3 / 4 * y p.1 i ≤ angleShadow y φ p i := fun i => by
    have h := abs_le.1 (abs_angleShadow_sub_le φ hy i)
    linarith [h.1]
  have hnn : ∀ i, 0 ≤ angleShadow y φ p i := fun i =>
    (mul_nonneg (by norm_num) (hy.1.1 i)).trans (hb i)
  have hsum : angleShadow y φ p 0 + angleShadow y φ p 1 + angleShadow y φ p 2 = 1 := by
    rw [angleShadow_sum]
    have := hy.1.2
    rwa [Fin.sum_univ_three] at this
  refine ⟨⟨hnn, by rw [Fin.sum_univ_three]; exact hsum⟩, fun i hi => ?_⟩
  -- a coordinate `1` makes the two other coordinates of the curve vanish
  have hsumy := hy.1.2
  rw [Fin.sum_univ_three] at hsumy
  have key : ∀ j, j ≠ i → y p.1 j = 0 := by
    intro j hj
    have hj0 : angleShadow y φ p j = 0 := by
      have h0 := hnn 0
      have h1 := hnn 1
      have h2 := hnn 2
      fin_cases i <;> fin_cases j <;> simp at hj <;> simp at hi ⊢ <;> linarith
    exact (angleShadow_eq_zero_iff φ hy j).1 hj0
  apply hy.2 i
  fin_cases i
  · have h1 := key 1 (by decide)
    have h2 := key 2 (by decide)
    show y p.1 0 = 1
    linarith
  · have h1 := key 0 (by decide)
    have h2 := key 2 (by decide)
    show y p.1 1 = 1
    linarith
  · have h1 := key 0 (by decide)
    have h2 := key 1 (by decide)
    show y p.1 2 = 1
    linarith

/-- On its core an angle band is at the point of the curve, at the height of the core. -/
theorem angleBand_core {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : Surface.IdealTriangulation S F E) (f : F) (y : ℝ → Fin 3 → ℝ) (η φ : ℝ → ℝ)
    (τ : ℝ) : angleBand lam f y η φ (τ, 0) = (lam.arcCurve f y τ, η τ) := by
  unfold angleBand
  rw [angleShadow_zero]
  simp only [zero_mul, add_zero]
  rfl

end Skein
