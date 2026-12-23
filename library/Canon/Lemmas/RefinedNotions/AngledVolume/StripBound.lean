import Canon.Lemmas.RefinedNotions.AngledVolume.FactorBound
import Canon.Lemmas.RefinedNotions.AngledVolume.HolomorphicValue

/-!
# The integrand at complex angles for small `b`

For angles `α + isβ` with `s` real the integrand decays at the rate of the volume of `α`, up to an
exponential in `s` whose slope is explicit.

## Main definitions

* `RefinedNotions.AngledVolume.shapeVolume`: the volume of a shape.
* `RefinedNotions.AngledVolume.shapeSlope`: the slope of the exponential.

## Main results

* `RefinedNotions.AngledVolume.exists_norm_lineIntegrand_mul_I_le`
-/

noncomputable section

open Complex Filter Topology Finset QuantumTeichmuller OrderedTriangulation
open Hyperbolic (lobachevsky)
open scoped Real

namespace RefinedNotions.AngledVolume

variable {X : OrderedTriangulation}

/-- The volume of a shape: the sum of the volumes of ideal tetrahedra with its angles. -/
def shapeVolume (α : X.Shape) : ℝ :=
  ∑ t, ∑ j, lobachevsky (α.angle t j)

/-- The slope of the exponential in the imaginary part of the angles. -/
def shapeSlope (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) : ℝ :=
  π / 4 * ∑ t, ((X.sign t : ℤ) : ℝ) * ((α.angle t 2 / π - 1 / 3) * (β t 0 / π) -
    (α.angle t 0 / π - 1 / 3) * (β t 2 / π))

theorem angleVolume_div_pi (α : X.Shape) (t : X.Tet) :
    angleVolume (α.angle t 0 / π) (α.angle t 2 / π) = ∑ j, lobachevsky (α.angle t j) := by
  have h := α.sum_angle t
  rw [Fin.sum_univ_three] at h ⊢
  rw [angleVolume, mul_sub, mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero,
    mul_div_cancel₀ _ Real.pi_ne_zero, show π * 1 - α.angle t 0 - α.angle t 2 = α.angle t 1 by
      linarith]
  ring

/-- A power is bounded by an exponential of small rate. -/
theorem exists_one_add_pow_le {η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q s : ℝ, 1 ≤ Q → 0 ≤ s →
      (1 + c * (s * Q)) ^ r ≤ C * Real.exp (Q ^ 2 * (η + η * s)) := by
  set k : ℝ := η / (1 + c) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨r.factorial / k ^ r, by positivity, fun Q s hQ hs => ?_⟩
  have hsQ : 0 ≤ s * Q := by positivity
  have h := Real.pow_div_factorial_le_exp (k * (1 + c * (s * Q))) (by positivity) r
  have h1 : k * (1 + c * (s * Q)) ≤ Q ^ 2 * (η + η * s) := by
    have e : η = k * (1 + c) := by rw [hk]; field_simp
    calc _ ≤ k * ((1 + c) * (1 + s * Q)) := by
          refine mul_le_mul_of_nonneg_left ?_ hk0.le
          nlinarith
      _ = η * (1 + s * Q) := by rw [e]; ring
      _ ≤ η * (Q ^ 2 + s * Q ^ 2) := by
          have h2 : Q ≤ Q ^ 2 := by nlinarith
          gcongr
          linarith
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h.trans ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (by positivity)))

/-- The modulus of the weight does not depend on the sign of the tetrahedron. -/
theorem norm_extWeight (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) :
    ‖extWeight b Q ε a₁ a₃ u x₀‖ = ‖posWeight b Q a₁ a₃ u x₀‖ := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [extWeight]

/-- **The integrand at complex angles for small `b`.** -/
theorem exists_norm_lineIntegrand_mul_I_le (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) {η : ℝ}
    (hη : 0 < η) (r : ℕ) : ∃ C b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ → ∀ (s : ℝ)
      (x : X.Face → ℝ), ‖lineIntegrand α β b (b + b⁻¹) (s * I) x‖ ≤
        C * Real.exp ((b + b⁻¹) ^ 2 *
          (-(shapeVolume α - η) / (2 * π) + shapeSlope α β * s + η * |s|)) *
          (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) := by
  have hπ := Real.pi_pos
  set N : ℝ := (Fintype.card X.Tet : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hangle : ∀ t, 0 < α.angle t 0 / π ∧ 0 < α.angle t 2 / π ∧
      α.angle t 0 / π + α.angle t 2 / π < 1 := fun t => by
    have h := α.sum_angle t
    rw [Fin.sum_univ_three] at h
    refine ⟨div_pos (α.angle_pos t 0) hπ, div_pos (α.angle_pos t 2) hπ, ?_⟩
    rw [← add_div, div_lt_one hπ]
    linarith [α.angle_pos t 1]
  choose d b₁ hd hb₁ hfac using fun t => exists_norm_posWeight_le (hangle t).1 (hangle t).2.1
    (hangle t).2.2 (η := η / (2 * (N + 1))) (by positivity)
  obtain ⟨e, he, hed⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ d t := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min d
      exact ⟨d t₀, hd t₀, ht₀⟩
  obtain ⟨b₂, hb₂, hb₂'⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ b₁ t := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min b₁
      exact ⟨b₁ t₀, hb₁ t₀, ht₀⟩
  obtain ⟨K, hK0, hK⟩ := exists_exp_neg_sum_le (ι := X.Tet) he r
  set c : ℝ := ‖fun t => β t 0 / π‖ with hc
  obtain ⟨C, hC0, hC⟩ := exists_one_add_pow_le (η := η / (4 * π)) (by positivity)
    (norm_nonneg fun t => β t 0 / π) r
  set v : ℝ := (shapeVolume α - N * (η / (2 * (N + 1)))) / (2 * π) with hv
  refine ⟨Real.exp (3 * |v|) * K * C, min 1 b₂, lt_min one_pos hb₂, fun b hb hb' s x => ?_⟩
  obtain ⟨hb1, hb2⟩ := lt_min_iff.1 hb'
  have hbi : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 hb1.le
  set Q : ℝ := b + b⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  set σ : X.Tet → ℝ := fun t => ((X.sign t : ℤ) : ℝ) * s * (β t 0 / π) * (Q / 2) with hσ
  have hσn : ‖σ‖ ≤ c * (|s| * Q) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    have h1 : |((X.sign t : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
    have h2 : |β t 0 / π| ≤ c := norm_le_pi_norm (fun t => β t 0 / π) t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, h1, one_mul, abs_of_pos (half_pos hQ0)]
    calc |s| * |β t 0 / π| * (Q / 2) ≤ |s| * c * Q := by gcongr; linarith
      _ = _ := by ring
  have hQb : (b ^ 2)⁻¹ = Q ^ 2 - (2 + b ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hw : ∀ t, ‖lineWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) (β t 0 / π)
      (β t 2 / π) (X.shearVar x t) (x (X.face t 0)) (s * I)‖ ≤
      Real.exp (Q ^ 2 * s * (π / 4 * (((X.sign t : ℤ) : ℝ) * ((α.angle t 2 / π - 1 / 3) *
        (β t 0 / π) - (α.angle t 0 / π - 1 / 3) * (β t 2 / π)))) -
        (∑ j, lobachevsky (α.angle t j) - η / (2 * (N + 1))) / (2 * π) * (b ^ 2)⁻¹ -
        e * |X.shearVar x t - σ t|) := fun t => by
    have h := hfac t b hb (hb2.trans_le (hb₂' t)) (X.shearVar x t - σ t) (x (X.face t 0))
    rw [norm_lineWeight hQ0, norm_extWeight]
    simp only [re_ofReal_mul, I_re, mul_zero, zero_mul, add_zero, im_ofReal_mul, I_im, mul_one]
    rw [angleVolume_div_pi] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : e * |X.shearVar x t - σ t| ≤ d t * |X.shearVar x t - σ t| / b := by
      rw [le_div_iff₀ hb]
      calc _ ≤ e * |X.shearVar x t - σ t| * 1 :=
            mul_le_mul_of_nonneg_left hb1.le (by positivity)
        _ ≤ _ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (hed t) (abs_nonneg _)
    have h2 : -(∑ j, lobachevsky (α.angle t j) - η / (2 * (N + 1))) / (2 * π * b ^ 2) =
        -((∑ j, lobachevsky (α.angle t j) - η / (2 * (N + 1))) / (2 * π) * (b ^ 2)⁻¹) := by
      field_simp
    rw [h2]
    linarith
  have hsum : ∑ t, (Q ^ 2 * s * (π / 4 * (((X.sign t : ℤ) : ℝ) * ((α.angle t 2 / π - 1 / 3) *
        (β t 0 / π) - (α.angle t 0 / π - 1 / 3) * (β t 2 / π)))) -
        (∑ j, lobachevsky (α.angle t j) - η / (2 * (N + 1))) / (2 * π) * (b ^ 2)⁻¹ -
        e * |X.shearVar x t - σ t|) =
      Q ^ 2 * (shapeSlope α β * s) - v * (b ^ 2)⁻¹ - e * ∑ t, |X.shearVar x t - σ t| := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul, ← sum_div,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN, hv, shapeVolume, shapeSlope]
    ring
  rw [lineIntegrand, norm_prod]
  refine (prod_le_prod (fun t _ => norm_nonneg _) fun t _ => hw t).trans ?_
  rw [← Real.exp_sum, hsum, sub_eq_add_neg _ (e * _), Real.exp_add]
  have h1 := (hK (X.shearVar x) σ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (add_le_add_right hσn 1) r).trans
      (hC Q |s| (by linarith) (abs_nonneg s))) hK0) (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [show ∀ y z : ℝ, Real.exp y * (K * (C * Real.exp z) * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ))) =
      K * C * Real.exp (y + z) * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) from fun y z => by
    rw [Real.exp_add]; ring]
  rw [show ∀ y z : ℝ, Real.exp y * K * C * Real.exp z * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) =
      K * C * Real.exp (y + z) * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) from fun y z => by
    rw [Real.exp_add]; ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity)) (by positivity)
  have h2 : v * (2 + b ^ 2) ≤ 3 * |v| := by
    calc _ ≤ |v| * (2 + b ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self v) (by positivity)
      _ ≤ |v| * 3 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg v)
      _ = _ := by ring
  have h3 : -v + η / (4 * π) ≤ -(shapeVolume α - η) / (2 * π) := by
    have h4 : N * (η / (2 * (N + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h5 : η / (4 * π) = η / 2 / (2 * π) := by field_simp; norm_num
    rw [hv, h5, ← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 : η / (4 * π) * |s| ≤ η * |s| := by
    refine mul_le_mul_of_nonneg_right (div_le_self hη.le ?_) (abs_nonneg s)
    linarith [Real.pi_gt_three]
  rw [hQb]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h3 h4) (sq_nonneg Q)]

end RefinedNotions.AngledVolume

end
