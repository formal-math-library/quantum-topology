import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier

/-!
# The three tetrahedra shared by the triangulations of `5₂`

The ideal triangulation and the H-triangulation of `5₂` share three positive tetrahedra with the
sides `(z, u, w, p)`, `(q, y, v, w)` and `(y, v, u, z)`, where the delta factors leave `p`, `q`,
`w`, `v` free with `z = -q - w`, `u = -q`, `y = q + v`.  The integral over `v` of the product of
their weights is evaluated by the Fourier transform of one weight.

## Main results

* `QuantisationTheory.FiveTwo.integral_bodyIntegrand`
* `QuantisationTheory.FiveTwo.exists_norm_bodyIntegrand_le`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller
open scoped Real

namespace QuantisationTheory.FiveTwo

variable {b : ℂ}

/-- The angles, in units of `π`, at two of the three pairs of edges of three tetrahedra. -/
structure IsShape (A C : Fin 3 → ℝ) : Prop where
  /-- The first angles are positive. -/
  fst_pos : ∀ k, 0 < A k
  /-- The third angles are positive. -/
  trd_pos : ∀ k, 0 < C k
  /-- The second angles are positive. -/
  add_lt : ∀ k, A k + C k < 1

/-- The product of the weights of the three tetrahedra in the free variables. -/
def bodyIntegrand (b : ℂ) (A C : Fin 3 → ℝ) (p q w v : ℝ) : ℂ :=
  positiveWeight b (A 0) (C 0) (p - w) (-q - w) * positiveWeight b (A 1) (C 1) (w - v) q *
    positiveWeight b (A 2) (C 2) (-w) (q + v)

/-- The sum of the phases of the three weights and of the Fourier transform. -/
def bodyPhase (b : ℂ) (A C : Fin 3 → ℝ) : ℝ :=
  ∑ k, weightPhase (2 * halfWidth b) (A k) (C k) + fourierPhase b (A 1) (C 1)

/-- The weight is continuous. -/
theorem continuous_positiveWeight (hb : IsParameter b) {a c : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Continuous fun x : ℝ × ℝ => positiveWeight b a c x.1 x.2 := by
  have h : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  refine continuous_iff_continuousAt.2 fun x => (by fun_prop : ContinuousAt (fun x : ℝ × ℝ =>
    exp (2 * π * I * x.1 * x.2 + 2 * π * halfWidth b * c * x.1 +
      weightPhase (2 * halfWidth b) a c * I)) x).div ?_ (hb.dilogAt_ne_zero h)
  exact ContinuousAt.comp (g := faddeevPhiC b)
    (hb.differentiableAt_faddeevPhiC (hb.abs_im_lt h)).continuousAt (by fun_prop)

/-- The product is continuous. -/
theorem continuous_bodyIntegrand (hb : IsParameter b) {A C : Fin 3 → ℝ} (h : IsShape A C) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => bodyIntegrand b A C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hk : ∀ k, A k < 1 := fun k => by linarith [h.add_lt k, h.trd_pos k]
  unfold bodyIntegrand
  exact (((continuous_positiveWeight hb (h.fst_pos 0) (hk 0)).comp₂ (by fun_prop) (by fun_prop)).mul
    ((continuous_positiveWeight hb (h.fst_pos 1) (hk 1)).comp₂ (by fun_prop) (by fun_prop))).mul
    ((continuous_positiveWeight hb (h.fst_pos 2) (hk 2)).comp₂ (by fun_prop) (by fun_prop))

/-- The product decays exponentially in the differences on which the dilogarithms depend. -/
theorem exists_norm_bodyIntegrand_le (hb : IsParameter b) {A C : Fin 3 → ℝ} (h : IsShape A C) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ p q w v : ℝ,
      ‖bodyIntegrand b A C p q w v‖ ≤ K * Real.exp (-κ * (|p - w| + |w - v| + |w|)) := by
  choose K hK0 hK using fun k : Fin 3 =>
    exists_norm_exp_div_dilogAt_le hb (h.fst_pos k) (h.trd_pos k) (h.add_lt k)
  set m : Fin 3 → ℝ := fun k => min (C k) (1 - A k - C k) with hm
  have hm0 : ∀ k, 0 < m k := fun k => lt_min (h.trd_pos k) (by linarith [h.add_lt k])
  set κ₀ := min (m 0) (min (m 1) (m 2))
  have hκ0 : 0 < κ₀ := lt_min (hm0 0) (lt_min (hm0 1) (hm0 2))
  have hh := hb.halfWidth_pos
  have hw : ∀ k, κ₀ ≤ m k → ∀ u x₀ : ℝ, ‖positiveWeight b (A k) (C k) u x₀‖ ≤
      K k * Real.exp (-(2 * π * halfWidth b * κ₀) * |u|) := fun k hk u x₀ => by
    have e : ‖positiveWeight b (A k) (C k) u x₀‖ =
        ‖exp (2 * π * halfWidth b * C k * u) / dilogAt b u (A k - 1)‖ := by
      rw [positiveWeight, norm_div, norm_div, norm_exp, norm_exp]
      simp [mul_re, mul_im]
    rw [e]
    refine (hK k u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hK0 k).le)
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * halfWidth b)
      (abs_nonneg u))
    simp only [hm] at this
    nlinarith
  refine ⟨K 0 * K 1 * K 2, 2 * π * halfWidth b * κ₀,
    mul_pos (mul_pos (hK0 0) (hK0 1)) (hK0 2), by positivity, fun p q w v => ?_⟩
  have h1 := hw 0 (min_le_left _ _) (p - w) (-q - w)
  have h2 := hw 1 ((min_le_right _ _).trans (min_le_left _ _)) (w - v) q
  have h3 := hw 2 ((min_le_right _ _).trans (min_le_right _ _)) (-w) (q + v)
  rw [abs_neg] at h3
  rw [bodyIntegrand, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity [hK0 0])) h3 (norm_nonneg _)
    (by positivity [hK0 0, hK0 1])).trans_eq ?_
  rw [show ∀ k l n a c d : ℝ, k * a * (l * c) * (n * d) = k * l * n * (a * c * d) from
    fun k l n a c d => by ring, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- **The integral over `v`.**  With `t = -w` it leaves the product of three dilogarithms. -/
theorem integral_bodyIntegrand (hb : IsParameter b) {A C : Fin 3 → ℝ} (h : IsShape A C)
    (p q w : ℝ) :
    ∫ v : ℝ, bodyIntegrand b A C p q w v =
      exp (π * I * (-w - q : ℝ) ^ 2 + 2 * π * I * p * (-w - q : ℝ) +
          2 * π * halfWidth b * (C 0 * (p - w : ℝ) + (1 - A 1 - C 1) * (-w - q : ℝ) +
            C 2 * (-w : ℝ)) + bodyPhase b A C * I) /
        (dilogAt b (p - w) (A 0 - 1) * dilogAt b (-w - q) (C 1 - 1) *
          dilogAt b (-w) (A 2 - 1)) := by
  set hw := halfWidth b with hhw
  set N : ℂ := exp (2 * π * I * p * (-w - q : ℝ) +
      2 * π * hw * (C 0 * (p - w : ℝ) + C 2 * (-w : ℝ)) +
      (∑ k, weightPhase (2 * hw) (A k) (C k) : ℝ) * I) /
    (dilogAt b (p - w) (A 0 - 1) * dilogAt b (-w) (A 2 - 1))
  have hf : ∀ v : ℝ, bodyIntegrand b A C p q w v =
      N * (fun s : ℝ => exp (-(2 * π * I * (-w - q : ℝ) * s)) * exp (2 * π * hw * C 1 * s) /
        dilogAt b s (A 1 - 1)) (w - v) := fun v => by
    simp only [bodyIntegrand, positiveWeight, N, ← hhw, Fin.sum_univ_three, ← exp_add,
      div_mul_div_comm]
    congr 1
    · congr 1
      push_cast
      ring
    · ring
  simp only [hf]
  rw [integral_const_mul, integral_sub_left_eq_self (fun s : ℝ =>
      exp (-(2 * π * I * (-w - q : ℝ) * s)) * exp (2 * π * hw * C 1 * s) /
        dilogAt b s (A 1 - 1)) volume w,
    integral_exp_mul_exp_div_dilogAt hb (h.fst_pos 1) (h.trd_pos 1) (h.add_lt 1)]
  simp only [N, bodyPhase, Fin.sum_univ_three, ← hhw, div_mul_div_comm, ← exp_add]
  congr 1
  · congr 1
    push_cast
    ring
  · ring

end QuantisationTheory.FiveTwo

end
