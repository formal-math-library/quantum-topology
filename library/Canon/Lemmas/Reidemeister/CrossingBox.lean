/-
Two plane curves near a transversal crossing: uniqueness, existence and sign of the double point.
-/
import Canon.Lemmas.Reidemeister.PlaneLines
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The box around a transversal crossing

Let `P` and `Q` be two plane curves which, on short parameter windows, stay close to straight
lines with directions `u` and `v`: the chord `P x - P y` differs from `(x - y) • u` by at most
`κ * |x - y|`, and likewise for `Q` and `v`.  If `u` and `v` are independent and `κ` is small
compared with their determinant, the map `(s, t) ↦ P s - Q t` behaves on the product of the two
windows like the linear isomorphism `(a, b) ↦ a • u - b • v`.

## Main results

* `Reidemeister.abs_planeDet_le`: the determinant of two plane vectors is at most the product of
  their norms.
* `Reidemeister.crossingBox_lower`: the distance between two parameter pairs is controlled by the
  difference of the values of `(s, t) ↦ P s - Q t`.
* `Reidemeister.crossingBox_exists`: if `P s₀` and `Q t₀` are close enough, the two curves meet
  inside the box around `(s₀, t₀)`.
* `Reidemeister.planeDet_chord_mul_pos`: the determinant of two chords, one of each curve, has the
  sign of the determinant of the directions.
-/

open Diagram Set Metric

open scoped NNReal

namespace Reidemeister

/-- The square of the norm of a plane vector is the sum of the squares of its coordinates. -/
theorem norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The determinant of two plane vectors is bounded by the product of their norms. -/
theorem abs_planeDet_le (x y : EuclideanSpace ℝ (Fin 2)) : |planeDet x y| ≤ ‖x‖ * ‖y‖ := by
  have h : planeDet x y ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, norm_sq_plane, norm_sq_plane, planeDet]
    nlinarith [sq_nonneg (x 0 * y 0 + x 1 * y 1)]
  exact abs_le_of_sq_le_sq h (by positivity)

/-- Near a transversal crossing the parameters are controlled by the values.  Suppose that the
chord of `P` between the parameters `s₁` and `s` differs from `(s - s₁) • u` by at most
`κ * |s - s₁|`, and the chord of `Q` between `t₁` and `t` from `(t - t₁) • v` by at most
`κ * |t - t₁|`, where `u` and `v` have norm at most `M`.  Then the larger of `|s - s₁|` and
`|t - t₁|`, multiplied by `|det (u, v)| / M - 2 κ`, is at most the norm of the difference of
`P s - Q t` and `P s₁ - Q t₁`. -/
theorem crossingBox_lower {P Q : ℝ → EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin 2)}
    {κ M s s₁ t t₁ : ℝ} (hP : ‖P s - P s₁ - (s - s₁) • u‖ ≤ κ * |s - s₁|)
    (hQ : ‖Q t - Q t₁ - (t - t₁) • v‖ ≤ κ * |t - t₁|) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hM : 0 < M) :
    (|planeDet u v| / M - 2 * κ) * max |s - s₁| |t - t₁| ≤ ‖(P s - Q t) - (P s₁ - Q t₁)‖ := by
  set a := s - s₁ with ha
  set b := t - t₁ with hb
  set e₁ := P s - P s₁ - a • u with he₁
  set e₂ := Q t - Q t₁ - b • v with he₂
  set Δ := (P s - Q t) - (P s₁ - Q t₁) with hΔ
  set m := max |a| |b| with hm
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg a)
  rcases lt_or_ge κ 0 with hκ | hκ
  · -- a negative constant forces both parameter differences to vanish
    have h1 : |a| = 0 := by
      have := (norm_nonneg e₁).trans hP
      nlinarith [abs_nonneg a]
    have h2 : |b| = 0 := by
      have := (norm_nonneg e₂).trans hQ
      nlinarith [abs_nonneg b]
    have : m = 0 := by rw [hm, h1, h2, max_self]
    rw [this, mul_zero]
    exact norm_nonneg _
  have hΔeq : Δ = a • u - b • v + (e₁ - e₂) := by
    rw [hΔ, he₁, he₂]
    abel
  have he : ‖e₁ - e₂‖ ≤ 2 * κ * m := by
    have h1 : κ * |a| ≤ κ * m := mul_le_mul_of_nonneg_left (le_max_left _ _) hκ
    have h2 : κ * |b| ≤ κ * m := mul_le_mul_of_nonneg_left (le_max_right _ _) hκ
    calc ‖e₁ - e₂‖ ≤ ‖e₁‖ + ‖e₂‖ := norm_sub_le _ _
      _ ≤ 2 * κ * m := by linarith
  have hmain : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ M →
      |planeDet (a • u - b • v) w| ≤ (‖Δ‖ + 2 * κ * m) * M := by
    intro w hw
    have h1 : planeDet (a • u - b • v) w = planeDet Δ w - planeDet (e₁ - e₂) w := by
      rw [hΔeq, planeDet_add_left]
      ring
    rw [h1]
    have h2 : |planeDet Δ w| ≤ ‖Δ‖ * M :=
      (abs_planeDet_le _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have h3 : |planeDet (e₁ - e₂) w| ≤ 2 * κ * m * M :=
      (abs_planeDet_le _ _).trans (mul_le_mul he hw (norm_nonneg _) (by positivity))
    calc |planeDet Δ w - planeDet (e₁ - e₂) w| ≤ |planeDet Δ w| + |planeDet (e₁ - e₂) w| :=
          abs_sub _ _
      _ ≤ (‖Δ‖ + 2 * κ * m) * M := by linarith
  have hA : |a| * |planeDet u v| ≤ (‖Δ‖ + 2 * κ * m) * M := by
    have h1 : planeDet (a • u - b • v) v = a * planeDet u v := by
      rw [planeDet_sub_left, planeDet_smul_left, planeDet_smul_left, planeDet_self]
      ring
    have := hmain v hv
    rwa [h1, abs_mul] at this
  have hB : |b| * |planeDet u v| ≤ (‖Δ‖ + 2 * κ * m) * M := by
    have h1 : planeDet (a • u - b • v) u = b * planeDet u v := by
      rw [planeDet_sub_left, planeDet_smul_left, planeDet_smul_left, planeDet_self,
        planeDet_swap u v]
      ring
    have := hmain u hu
    rwa [h1, abs_mul] at this
  have hmax : m * |planeDet u v| ≤ (‖Δ‖ + 2 * κ * m) * M := by
    have e : m * |planeDet u v| = max (|a| * |planeDet u v|) (|b| * |planeDet u v|) :=
      max_mul_of_nonneg _ _ (abs_nonneg _)
    rw [e]
    exact max_le hA hB
  have hfin : (|planeDet u v| / M - 2 * κ) * m = (m * |planeDet u v| - 2 * κ * m * M) / M := by
    field_simp
  rw [hfin, div_le_iff₀ hM]
  linarith

/-- The linear map `(a, b) ↦ a • u - b • v` from the parameter plane to the plane. -/
noncomputable def crossingMap (u v : EuclideanSpace ℝ (Fin 2)) :
    ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

theorem crossingMap_apply (u v : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) :
    crossingMap u v x = x.1 • u - x.2 • v := rfl

/-- A right inverse of `crossingMap u v` for independent `u`, `v`, given by Cramer's rule, with
the bound `M / |det (u, v)|` on its norm when `u` and `v` have norm at most `M`. -/
noncomputable def crossingMapInverse {u v : EuclideanSpace ℝ (Fin 2)} (hdet : planeDet u v ≠ 0)
    {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) : (crossingMap u v).NonlinearRightInverse where
  toFun w := (planeDet w v / planeDet u v, planeDet w u / planeDet u v)
  nnnorm := Real.toNNReal (M / |planeDet u v|)
  bound' w := by
    have hD : 0 < |planeDet u v| := abs_pos.2 hdet
    have hM : 0 ≤ M := (norm_nonneg u).trans hu
    rw [Real.coe_toNNReal _ (div_nonneg hM hD.le), Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_div]
    have h1 : |planeDet w v| / |planeDet u v| ≤ M / |planeDet u v| * ‖w‖ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD, mul_comm]
      exact (abs_planeDet_le w v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg w))
    have h2 : |planeDet w u| / |planeDet u v| ≤ M / |planeDet u v| * ‖w‖ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hD, mul_comm]
      exact (abs_planeDet_le w u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg w))
    exact max_le h1 h2
  right_inv' w := by
    rw [crossingMap_apply]
    have key := planeDet_smul_eq u v w
    have h1 : w = (planeDet u v)⁻¹ • (planeDet w v • u + planeDet u w • v) := by
      rw [← key, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub]
    conv_rhs => rw [h1]
    congr 1
    rw [planeDet_swap u w, neg_smul, sub_eq_add_neg, neg_neg]

/-- Existence of a double point in the box around a near miss.  Suppose that on the windows of
radius `r` around `s₀` and around `t₀` the chords of `P` and of `Q` differ from the corresponding
multiples of `u` and of `v` by at most `κ` times the parameter difference, where `u` and `v` are
independent and of norm at most `M`.  If the distance from `P s₀` to `Q t₀` is at most
`(|det (u, v)| / M - 2 κ) * r`, then `P s = Q t` for some `s` and `t` in the two windows. -/
theorem crossingBox_exists {P Q : ℝ → EuclideanSpace ℝ (Fin 2)} {u v : EuclideanSpace ℝ (Fin 2)}
    {κ M r s₀ t₀ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hP : ∀ x ∈ Icc (s₀ - r) (s₀ + r), ∀ y ∈ Icc (s₀ - r) (s₀ + r),
      ‖P x - P y - (x - y) • u‖ ≤ κ * |x - y|)
    (hQ : ∀ x ∈ Icc (t₀ - r) (t₀ + r), ∀ y ∈ Icc (t₀ - r) (t₀ + r),
      ‖Q x - Q y - (x - y) • v‖ ≤ κ * |x - y|)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hdet : planeDet u v ≠ 0)
    (h0 : ‖P s₀ - Q t₀‖ ≤ (|planeDet u v| / M - 2 * κ) * r) :
    ∃ s ∈ Icc (s₀ - r) (s₀ + r), ∃ t ∈ Icc (t₀ - r) (t₀ + r), P s = Q t := by
  have hD : 0 < |planeDet u v| := abs_pos.2 hdet
  have hM : 0 < M := by
    refine lt_of_lt_of_le (norm_pos_iff.2 ?_) hu
    rintro rfl
    exact hdet (planeDet_zero_left v)
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun x => P x.1 - Q x.2 with hf
  set c : ℝ≥0 := Real.toNNReal (2 * κ) with hc
  have hcval : (c : ℝ) = 2 * κ := Real.coe_toNNReal _ (by positivity)
  have hball : closedBall ((s₀, t₀) : ℝ × ℝ) r =
      Icc (s₀ - r) (s₀ + r) ×ˢ Icc (t₀ - r) (t₀ + r) := by
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  have happ : ApproximatesLinearOn f (crossingMap u v) (closedBall ((s₀, t₀) : ℝ × ℝ) r) c := by
    intro x hx y hy
    rw [hball] at hx hy
    have h1 := hP x.1 hx.1 y.1 hy.1
    have h2 := hQ x.2 hx.2 y.2 hy.2
    have e : f x - f y - crossingMap u v (x - y) =
        (P x.1 - P y.1 - (x.1 - y.1) • u) - (Q x.2 - Q y.2 - (x.2 - y.2) • v) := by
      rw [crossingMap_apply, hf]
      simp only [Prod.fst_sub, Prod.snd_sub]
      abel
    rw [e, hcval]
    have h3 : |x.1 - y.1| ≤ ‖x - y‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have h4 : |x.2 - y.2| ≤ ‖x - y‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    calc ‖(P x.1 - P y.1 - (x.1 - y.1) • u) - (Q x.2 - Q y.2 - (x.2 - y.2) • v)‖
        ≤ ‖P x.1 - P y.1 - (x.1 - y.1) • u‖ + ‖Q x.2 - Q y.2 - (x.2 - y.2) • v‖ :=
          norm_sub_le _ _
      _ ≤ κ * |x.1 - y.1| + κ * |x.2 - y.2| := add_le_add h1 h2
      _ ≤ κ * ‖x - y‖ + κ * ‖x - y‖ := by gcongr
      _ = 2 * κ * ‖x - y‖ := by ring
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse (crossingMapInverse hdet hu hv)
    hr subset_rfl
  have hnn : (((crossingMapInverse hdet hu hv).nnnorm : ℝ))⁻¹ = |planeDet u v| / M := by
    change ((Real.toNNReal (M / |planeDet u v|) : ℝ))⁻¹ = _
    rw [Real.coe_toNNReal _ (div_nonneg hM.le hD.le), inv_div]
  rw [hnn, hcval] at hsurj
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (f (s₀, t₀)) ((|planeDet u v| / M - 2 * κ) * r) := by
    rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]
    exact h0
  obtain ⟨x, hx, hx0⟩ := hsurj hmem
  rw [hball] at hx
  exact ⟨x.1, hx.1, x.2, hx.2, sub_eq_zero.1 hx0⟩

/-- The determinant of a chord of `P` and a chord of `Q` is close to the determinant of the
directions `u` and `v`, scaled by the two parameter differences. -/
theorem abs_planeDet_chord_sub_le {P Q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u v : EuclideanSpace ℝ (Fin 2)} {κ M s s₁ t t₁ : ℝ}
    (hP : ‖P s - P s₁ - (s - s₁) • u‖ ≤ κ * |s - s₁|)
    (hQ : ‖Q t - Q t₁ - (t - t₁) • v‖ ≤ κ * |t - t₁|) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    |planeDet (P s - P s₁) (Q t - Q t₁) - (s - s₁) * (t - t₁) * planeDet u v| ≤
      (2 * κ * M + κ ^ 2) * (|s - s₁| * |t - t₁|) := by
  set a := s - s₁ with ha
  set b := t - t₁ with hb
  set e₁ := P s - P s₁ - a • u with he₁
  set e₂ := Q t - Q t₁ - b • v with he₂
  have hPe : P s - P s₁ = a • u + e₁ := by rw [he₁]; abel
  have hQe : Q t - Q t₁ = b • v + e₂ := by rw [he₂]; abel
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  have hexp : planeDet (P s - P s₁) (Q t - Q t₁) - a * b * planeDet u v =
      a * planeDet u e₂ + b * planeDet e₁ v + planeDet e₁ e₂ := by
    rw [hPe, hQe, planeDet_add_left, planeDet_add_right, planeDet_add_right, planeDet_smul_left,
      planeDet_smul_left, planeDet_smul_right, planeDet_smul_right]
    ring
  rw [hexp]
  have h1 : |a * planeDet u e₂| ≤ |a| * (M * (κ * |b|)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_planeDet_le _ _).trans (mul_le_mul hu hQ (norm_nonneg _) hM)) (abs_nonneg a)
  have h2 : |b * planeDet e₁ v| ≤ |b| * (κ * |a| * M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_planeDet_le _ _).trans
        (mul_le_mul hP hv (norm_nonneg _) ((norm_nonneg _).trans hP))) (abs_nonneg b)
  have h3 : |planeDet e₁ e₂| ≤ κ * |a| * (κ * |b|) :=
    (abs_planeDet_le _ _).trans (mul_le_mul hP hQ (norm_nonneg _) ((norm_nonneg _).trans hP))
  calc |a * planeDet u e₂ + b * planeDet e₁ v + planeDet e₁ e₂|
      ≤ |a * planeDet u e₂| + |b * planeDet e₁ v| + |planeDet e₁ e₂| := abs_add_three _ _ _
    _ ≤ |a| * (M * (κ * |b|)) + |b| * (κ * |a| * M) + κ * |a| * (κ * |b|) := by linarith
    _ = (2 * κ * M + κ ^ 2) * (|a| * |b|) := by ring

/-- Chords keep the sign of the crossing: if `κ` is small compared with the determinant of the
directions `u` and `v`, the determinant of a chord of `P` and a chord of `Q`, both run in the
direction of increasing parameter, has the same sign as the determinant of `u` and `v`. -/
theorem planeDet_chord_mul_pos {P Q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {u v : EuclideanSpace ℝ (Fin 2)} {κ M s s₁ t t₁ : ℝ}
    (hP : ‖P s - P s₁ - (s - s₁) • u‖ ≤ κ * |s - s₁|)
    (hQ : ‖Q t - Q t₁ - (t - t₁) • v‖ ≤ κ * |t - t₁|) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hκ : 2 * κ * M + κ ^ 2 < |planeDet u v|) (hs : s₁ < s) (ht : t₁ < t) :
    0 < planeDet (P s - P s₁) (Q t - Q t₁) * planeDet u v := by
  have h := abs_planeDet_chord_sub_le hP hQ hu hv
  have ha : 0 < s - s₁ := sub_pos.2 hs
  have hb : 0 < t - t₁ := sub_pos.2 ht
  rw [abs_of_pos ha, abs_of_pos hb] at h
  set X := planeDet (P s - P s₁) (Q t - Q t₁) with hX
  set D := planeDet u v with hD
  have hab : 0 < (s - s₁) * (t - t₁) := mul_pos ha hb
  have h1 : |X - (s - s₁) * (t - t₁) * D| < (s - s₁) * (t - t₁) * |D| := by
    calc |X - (s - s₁) * (t - t₁) * D| ≤ (2 * κ * M + κ ^ 2) * ((s - s₁) * (t - t₁)) := h
      _ < |D| * ((s - s₁) * (t - t₁)) := mul_lt_mul_of_pos_right hκ hab
      _ = (s - s₁) * (t - t₁) * |D| := by ring
  rcases abs_lt.1 h1 with ⟨h2, h3⟩
  rcases lt_or_ge D 0 with hneg | hpos
  · rw [abs_of_neg hneg] at h2 h3
    have : X < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg this hneg
  · rw [abs_of_nonneg hpos] at h2 h3
    have hDpos : 0 < D := by
      rcases eq_or_lt_of_le hpos with h0 | h0
      · rw [← h0] at h2 h3
        simp only [mul_zero, sub_zero, neg_zero] at h2 h3
        exact absurd h3 (not_lt.2 h2.le)
      · exact h0
    have : 0 < X := by nlinarith
    exact mul_pos this hDpos

end Reidemeister
