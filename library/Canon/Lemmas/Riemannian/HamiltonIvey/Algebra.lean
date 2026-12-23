/-
The algebra of the Hamilton-Ivey pinching estimate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The algebra of Hamilton-Ivey pinching

For the curvature operator of a three-dimensional metric with least eigenvalue `-X` and scalar
curvature `R`, pinching says that `R` is at least `X (log (τ X) - k)`, where `τ = 1 + t` and
`k = 3`.  In the Ricci eigenvalues `a, b, c` with `c` the largest, `X = c - a - b` and
`R = a + b + c`.

* `Riemannian.HamiltonIvey.bound τ k`: the function `X ↦ X (log (τ X) - k)`.
* `Riemannian.HamiltonIvey.bound_tangent`: it lies above its tangents.
* `Riemannian.HamiltonIvey.bound_deriv_pos`: it increases where it exceeds its value at `τ⁻¹`.
* `Riemannian.HamiltonIvey.reaction_gt`: on the boundary of the pinching set the reaction of the
  Ricci flow points strictly inwards.
-/

namespace Riemannian.HamiltonIvey

/-- The lower bound `X ↦ X (log (τ X) - k)` of Hamilton-Ivey pinching. -/
noncomputable def bound (τ k X : ℝ) : ℝ := X * (Real.log (τ * X) - k)

/-- The derivative of `bound τ k` at `X`. -/
noncomputable def boundDeriv (τ k X : ℝ) : ℝ := Real.log (τ * X) - k + 1

variable {τ k X Y : ℝ}

/-- The derivative of the bound. -/
theorem hasDerivAt_bound (hτ : 0 < τ) (hX : 0 < X) :
    HasDerivAt (bound τ k) (boundDeriv τ k X) X := by
  have h := (hasDerivAt_id X).mul
    ((((hasDerivAt_id X).const_mul τ).log (mul_pos hτ hX).ne').sub_const k)
  refine h.congr_deriv ?_
  simp only [boundDeriv, id, mul_one]
  field_simp

/-- The second derivative of the bound is `X⁻¹`. -/
theorem hasDerivAt_boundDeriv (hτ : 0 < τ) (hX : 0 < X) :
    HasDerivAt (boundDeriv τ k) X⁻¹ X := by
  have h := ((((hasDerivAt_id X).const_mul τ).log (mul_pos hτ hX).ne').sub_const k).add_const 1
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  field_simp

/-- The bound at `τ⁻¹` is `-k / τ`. -/
theorem bound_inv (hτ : 0 < τ) : bound τ k τ⁻¹ = -k / τ := by
  rw [bound, mul_inv_cancel₀ hτ.ne', Real.log_one]
  ring

/-- The bound lies above its tangents. -/
theorem bound_tangent (hτ : 0 < τ) (hX : 0 < X) (hY : 0 < Y) :
    bound τ k X + boundDeriv τ k X * (Y - X) ≤ bound τ k Y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hX hY)
  rw [Real.log_div hX.ne' hY.ne'] at h
  have h' : Y * (Real.log X - Real.log Y) ≤ X - Y := by
    have := mul_le_mul_of_nonneg_left h hY.le
    rwa [mul_sub Y (X / Y) 1, mul_div_cancel₀ _ hY.ne', mul_one] at this
  simp only [bound, boundDeriv, Real.log_mul hτ.ne' hX.ne', Real.log_mul hτ.ne' hY.ne']
  linarith

/-- Where the bound exceeds its value at `τ⁻¹`, beyond that point, it increases. -/
theorem bound_deriv_pos (hτ : 0 < τ) (hX : τ⁻¹ ≤ X) (h : -k / τ < bound τ k X) :
    0 < boundDeriv τ k X ∧ τ⁻¹ < X := by
  have h0 : 0 < τ⁻¹ := inv_pos.2 hτ
  have ht := bound_tangent (k := k) hτ (h0.trans_le hX) h0
  rw [bound_inv hτ] at ht
  rcases hX.lt_or_eq with hlt | heq
  · refine ⟨?_, hlt⟩
    by_contra! hd
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.2 hX)]
  · rw [← heq, bound_inv hτ] at h
    exact absurd h (lt_irrefl _)

/-- Beyond a point where the bound exceeds its value at `τ⁻¹` it is strictly larger. -/
theorem bound_lt_bound (hτ : 0 < τ) (hX : τ⁻¹ ≤ X) (h : -k / τ < bound τ k X) (hXY : X < Y) :
    bound τ k X < bound τ k Y := by
  obtain ⟨hd, hX'⟩ := bound_deriv_pos hτ hX h
  have h0 : 0 < X := (inv_pos.2 hτ).trans hX'
  nlinarith [bound_tangent (k := k) hτ h0 (h0.trans hXY), mul_pos hd (sub_pos.2 hXY)]

/-- For every `ε > 0` the bound `bound τ 3 X ≤ R` gives `X ≤ ε max(R, 0) + exp (3 + 1/ε) / τ`. -/
theorem le_of_bound_le {R ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (h : τ⁻¹ ≤ X → bound τ 3 X ≤ R) : X ≤ ε * max R 0 + Real.exp (3 + ε⁻¹) / τ := by
  have hnn : 0 ≤ ε * max R 0 := mul_nonneg hε.le (le_max_right _ _)
  rcases le_or_gt X (Real.exp (3 + ε⁻¹) / τ) with hle | hlt
  · linarith
  · have hexp : 1 ≤ Real.exp (3 + ε⁻¹) := Real.one_le_exp (by positivity)
    have hX : τ⁻¹ ≤ X := le_trans (by rw [inv_eq_one_div]; gcongr) hlt.le
    have hX0 : 0 < X := (inv_pos.2 hτ).trans_le hX
    have hlog : ε⁻¹ < Real.log (τ * X) - 3 := by
      rw [div_lt_iff₀ hτ, mul_comm] at hlt
      have := Real.log_lt_log (Real.exp_pos _) hlt
      rw [Real.log_exp] at this
      linarith
    have hR : X * ε⁻¹ ≤ R := (mul_le_mul_of_nonneg_left hlog.le hX0.le).trans (h hX)
    rw [← div_eq_mul_inv, div_le_iff₀ hε] at hR
    have := mul_le_mul_of_nonneg_left (le_max_left R 0) hε.le
    have := div_nonneg (Real.exp_pos (3 + ε⁻¹)).le hτ.le
    linarith

/-- The cubic inequality behind pinching, in the eigenvalues `L, m, -X` of the curvature
operator, of which `-X` is the least. -/
theorem cubic_reaction {L m : ℝ} (hX : 0 ≤ X) (hL : -X ≤ L) (hm : -X ≤ m) :
    0 ≤ X * (L ^ 2 + m ^ 2 + L * m) + L * m * (L + m) := by
  rcases le_total L 0 with hL0 | hL0 <;> rcases le_total m 0 with hm0 | hm0
  · nlinarith [mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hL0 hm0)
      (by linarith : 0 ≤ L + X + m + X), sq_nonneg (L - m), mul_nonneg hX (sq_nonneg (L - m))]
  · rcases le_total (L + m) 0 with hs | hs
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hL0 hm0) hs,
        mul_nonneg hX (sq_nonneg (L + m / 2)), mul_nonneg hX (sq_nonneg m)]
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ L + X) hm0) hs,
        mul_nonneg hX (sq_nonneg L)]
  · rcases le_total (L + m) 0 with hs | hs
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hL0 hm0) hs,
        mul_nonneg hX (sq_nonneg (m + L / 2)), mul_nonneg hX (sq_nonneg L)]
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ m + X) hL0) hs,
        mul_nonneg hX (sq_nonneg m)]
  · positivity

/-- **The reaction on the boundary of the pinching set.**  If `c` is the largest Ricci eigenvalue,
`X = c - a - b > τ⁻¹` and `a + b + c = X (log (τ X) - k)`, then the reaction
`R' = 2 (a² + b² + c²)` of the scalar curvature exceeds the time derivative `X / τ` of the bound
plus its slope times the reaction `2 (c (a + b) + (a - b)²) - R'` of `X`. -/
theorem reaction_gt (hτ : 0 < τ) {a b c : ℝ} (hac : a ≤ c) (hbc : b ≤ c) (hX : τ⁻¹ < c - a - b)
    (hR : a + b + c = bound τ k (c - a - b)) :
    boundDeriv τ k (c - a - b) *
        (2 * (c * (a + b) + (a - b) ^ 2) - 2 * (a ^ 2 + b ^ 2 + c ^ 2)) + (c - a - b) / τ <
      2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  set X := c - a - b with hXdef
  have hX0 : 0 < X := (inv_pos.2 hτ).trans hX
  have hd : boundDeriv τ k X * X = a + b + c + X := by
    rw [hR, boundDeriv, bound]
    ring
  have key := cubic_reaction hX0.le (L := b + c - a) (m := a + c - b) (by linarith) (by linarith)
  have hτX : X / τ * X < X ^ 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hτ]
    have : 1 < X * τ := by rwa [← div_lt_iff₀ hτ, one_div]
    nlinarith [mul_pos hX0 hX0]
  have hid : (a + b + c + X) * (2 * (c * (a + b) + (a - b) ^ 2) - 2 * (a ^ 2 + b ^ 2 + c ^ 2)) +
      X ^ 3 + (X * ((b + c - a) ^ 2 + (a + c - b) ^ 2 + (b + c - a) * (a + c - b)) +
        (b + c - a) * (a + c - b) * ((b + c - a) + (a + c - b))) =
      2 * (a ^ 2 + b ^ 2 + c ^ 2) * X := by
    rw [hXdef]
    ring
  refine lt_of_mul_lt_mul_right ?_ hX0.le
  rw [add_mul, mul_right_comm, hd]
  linarith

end Riemannian.HamiltonIvey
