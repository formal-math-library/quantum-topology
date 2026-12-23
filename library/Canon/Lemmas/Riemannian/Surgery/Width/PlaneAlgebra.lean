/-
The Ricci tensor on the two derivatives of a map of the plane into a three-dimensional metric.
-/
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.ThreeDim.Curvature
import Mathlib.Analysis.Complex.Norm

/-!
# The Ricci tensor on two vectors in dimension three

Let `X`, `Y` be vectors in a three-dimensional metric `g` whose Ricci tensor is bounded by `Λ g`,
let `m = (g(X, X) + g(Y, Y)) / 2`, let `Φ = (g(X, X) - g(Y, Y)) / 2 + i g(X, Y)` and let `K` be the
curvature on `X`, `Y` times their Gram determinant.  Then `Ric(X, X) + Ric(Y, Y)` is
`K / m + (R / 2) m` up to a multiple of `|Φ|`, with `R` the scalar curvature; for conformal `X`,
`Y` it is the trace of the Ricci tensor on their plane times `m`.

## Main results

* `Riemannian.ThreeDim.neg_ricci_add_ricci_le`: the bound for `-(Ric(X, X) + Ric(Y, Y))`.
* `Riemannian.ThreeDim.abs_curvature_le`: `|K| ≤ (11 / 2) Λ m²`.
-/

open Module Complex

set_option maxSynthPendingDepth 3

namespace Riemannian.ThreeDim

/-- The scalar inequality behind the bound for the Ricci tensor on two vectors. -/
theorem neg_add_le_of_plane {p s r A B C R K Λ : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hr : r ^ 2 ≤ p * s)
    (hA : |A| ≤ Λ * p) (hB : |B| ≤ Λ * s) (hC : |2 * C| ≤ Λ * (p + s)) (hΛ : 0 ≤ Λ)
    (hR : |R| ≤ 3 * Λ) (hK : K = A * s + B * p - 2 * C * r - R / 2 * (p * s - r ^ 2)) :
    -(A + B) ≤ -(K / ((p + s) / 2)) - R / 2 * ((p + s) / 2) +
        11 / 2 * Λ * ‖(⟨(p - s) / 2, r⟩ : ℂ)‖ ∧
      |K| ≤ 11 / 2 * Λ * ((p + s) / 2) ^ 2 := by
  set Φ : ℂ := ⟨(p - s) / 2, r⟩
  set q := ‖Φ‖ with hq
  set m := (p + s) / 2 with hm
  have hq0 : 0 ≤ q := norm_nonneg Φ
  have hq1 : |(p - s) / 2| ≤ q := abs_re_le_norm Φ
  have hq2 : |r| ≤ q := abs_im_le_norm Φ
  have hq3 : q ^ 2 = ((p - s) / 2) ^ 2 + r ^ 2 := by
    rw [hq, ← normSq_eq_norm_sq, normSq_apply]
    ring
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hqm : q ≤ m := (pow_le_pow_iff_left₀ hq0 hm0 two_ne_zero).1 (by rw [hq3, hm]; nlinarith)
  have hrm : |r| ≤ m := hq2.trans hqm
  refine ⟨?_, ?_⟩
  · rcases hm0.eq_or_lt with h0 | h0
    · obtain rfl : p = 0 := by linarith
      obtain rfl : s = 0 := by linarith
      have hA' : A = 0 := abs_eq_zero.1 (le_antisymm (by simpa using hA) (abs_nonneg A))
      have hB' : B = 0 := abs_eq_zero.1 (le_antisymm (by simpa using hB) (abs_nonneg B))
      rw [← h0, hA', hB']
      simp only [add_zero, neg_zero, div_zero, mul_zero, sub_zero, zero_add]
      positivity
    · have h1 : |(A - B) * ((p - s) / 2)| ≤ 2 * Λ * m * q := by
        rw [abs_mul]
        exact mul_le_mul ((abs_sub A B).trans (by rw [hm]; linarith)) hq1 (abs_nonneg _)
          (by positivity)
      have h2 : |2 * C * r| ≤ 2 * Λ * m * q := by
        rw [abs_mul]
        exact mul_le_mul (hC.trans_eq (by rw [hm]; ring)) hq2 (abs_nonneg _) (by positivity)
      have h3 : R / 2 * q ^ 2 ≤ 3 / 2 * Λ * (m * q) :=
        mul_le_mul (by linarith [le_abs_self R]) (by nlinarith) (sq_nonneg q) (by positivity)
      have hid : -(A + B) * m + K + R / 2 * m ^ 2 =
          -((A - B) * ((p - s) / 2)) - 2 * C * r + R / 2 * q ^ 2 := by
        rw [hK, hm, hq3]
        ring
      rw [show -(K / m) - R / 2 * m + 11 / 2 * Λ * q =
          (-K - R / 2 * m ^ 2 + 11 / 2 * Λ * (m * q)) / m by field_simp, le_div_iff₀ h0]
      linarith [abs_le.1 h1, abs_le.1 h2]
  · have hps : p * s ≤ m ^ 2 := by rw [hm]; nlinarith [sq_nonneg (p - s)]
    have h1 : |A * s| ≤ Λ * (p * s) := by
      rw [abs_mul, abs_of_nonneg hs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hA hs
    have h2 : |B * p| ≤ Λ * (p * s) := by
      rw [abs_mul, abs_of_nonneg hp, mul_comm p s, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB hp
    have h3 : |2 * C * r| ≤ 2 * Λ * m ^ 2 := by
      rw [abs_mul, sq, ← mul_assoc]
      exact mul_le_mul (hC.trans_eq (by rw [hm]; ring)) hrm (abs_nonneg _) (by positivity)
    have h4 : |R / 2 * (p * s - r ^ 2)| ≤ 3 / 2 * Λ * m ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr), abs_div, abs_two]
      exact mul_le_mul (by linarith) (by nlinarith [sq_nonneg r]) (sub_nonneg.2 hr) (by positivity)
    have h5 : Λ * (p * s) ≤ Λ * m ^ 2 := mul_le_mul_of_nonneg_left hps hΛ
    rw [hK, abs_le]
    constructor <;>
      linarith [abs_le.1 h1, abs_le.1 h2, abs_le.1 h3, abs_le.1 h4]

variable {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)} {Λ : ℝ}

/-- The data of the scalar inequality on two vectors of a metric. -/
theorem plane_data (h : IsMetricOn g U) (hy : y ∈ U)
    (hΛ : ∀ v, |ricci g y v v| ≤ Λ * g y v v) (X Y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ Λ ∧ |Coord.scal g y| ≤ 3 * Λ ∧ g y X Y ^ 2 ≤ g y X X * g y Y Y ∧
      |2 * ricci g y X Y| ≤ Λ * (g y X X + g y Y Y) ∧
      g y (curvature g y X Y Y) X = ricci g y X X * g y Y Y + ricci g y Y Y * g y X X -
        2 * ricci g y X Y * g y X Y -
        Coord.scal g y / 2 * (g y X X * g y Y Y - g y X Y ^ 2) := by
  have hs := h.symm y
  obtain ⟨b, hb⟩ := h.exists_orthogonal_basis y
  have hbp := fun i => h.pos y hy _ (b.ne_zero i)
  have hΛ0 : 0 ≤ Λ := by
    have := (abs_nonneg _).trans (hΛ (b 0))
    exact nonneg_of_mul_nonneg_left this (hbp 0)
  have hR : ∀ v w, ricci g y v w = Plane.ricciLM h hy v w := fun v w =>
    (Plane.ricciLM_apply h hy v w).symm
  refine ⟨hΛ0, ?_, ?_, ?_, ?_⟩
  · rw [h.scal_eq_sum hy b hb, Fin.sum_univ_three]
    have h1 : ∀ i, |ricci g y (b i) (b i) / g y (b i) (b i)| ≤ Λ := fun i => by
      rw [abs_div, abs_of_pos (hbp i), div_le_iff₀ (hbp i)]
      exact hΛ _
    refine (abs_add_three _ _ _).trans ?_
    linarith [h1 0, h1 1, h1 2]
  · rcases eq_or_ne X 0 with rfl | hX
    · simp
    · have h0 := h.pos y hy X hX
      rcases eq_or_ne (g y X X • Y - g y X Y • X) 0 with hz | hz
      · have := congrArg (g y Y) hz
        simp [hs Y X] at this
        nlinarith
      · have := h.pos y hy _ hz
        simp [hs Y X] at this
        nlinarith
  · have h1 := hΛ (X + Y)
    have h2 := hΛ (X - Y)
    simp only [hR, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, add_apply,
      sub_apply, hs Y X] at h1 h2 ⊢
    rw [← hR Y X, ← hR X Y, h.ricci_comm hy Y X, hR X Y] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · rw [curvature_eq_ricci h hy b hb, ← h.scal_eq_sum hy b hb, h.ricci_comm hy Y X, hs Y X]
    ring

/-- **The Ricci tensor on two vectors in dimension three.** -/
theorem neg_ricci_add_ricci_le (h : IsMetricOn g U) (hy : y ∈ U)
    (hΛ : ∀ v, |ricci g y v v| ≤ Λ * g y v v) (X Y : EuclideanSpace ℝ (Fin 3)) :
    -(ricci g y X X + ricci g y Y Y) ≤
      -(g y (curvature g y X Y Y) X / ((g y X X + g y Y Y) / 2)) -
        Coord.scal g y / 2 * ((g y X X + g y Y Y) / 2) +
        11 / 2 * Λ * ‖(⟨(g y X X - g y Y Y) / 2, g y X Y⟩ : ℂ)‖ := by
  obtain ⟨h0, hR, hr, hC, hK⟩ := plane_data h hy hΛ X Y
  have hnn : ∀ v, 0 ≤ g y v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (h.pos y hy v hv).le
  exact (neg_add_le_of_plane (hnn X) (hnn Y) hr (hΛ X) (hΛ Y) hC h0 hR hK).1

/-- The curvature on two vectors is bounded by the square of their mean squared length. -/
theorem abs_curvature_le (h : IsMetricOn g U) (hy : y ∈ U)
    (hΛ : ∀ v, |ricci g y v v| ≤ Λ * g y v v) (X Y : EuclideanSpace ℝ (Fin 3)) :
    |g y (curvature g y X Y Y) X| ≤ 11 / 2 * Λ * ((g y X X + g y Y Y) / 2) ^ 2 := by
  obtain ⟨h0, hR, hr, hC, hK⟩ := plane_data h hy hΛ X Y
  have hnn : ∀ v, 0 ≤ g y v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (h.pos y hy v hv).le
  exact (neg_add_le_of_plane (hnn X) (hnn Y) hr (hΛ X) (hΛ Y) hC h0 hR hK).2

end Riemannian.ThreeDim
