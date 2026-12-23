/-
The theta function in the denominator of the lattice sum, near its zero.
-/
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Lattice
import Canon.Lemmas.StatementNotions.StateIntegral.DeformedSeries

/-!
# The theta function near its zero

The theta function `θ(t) = (e^(2πt/a); q')_∞ (q' e^(-2πt/a); q')_∞` has its zeros at the points of a
lattice.  The quotient `θ(t) / t` is holomorphic near the origin, and its logarithmic derivative
there is `π / a`.

## Main results

* `HolomorphicBlocks.slope_ne_zero`: the quotient has no zero in the open cell.
* `HolomorphicBlocks.hasDerivAt_slope`: its derivative at the origin.
* `HolomorphicBlocks.sq_mul_deformedTail`: the transformation law of the two products `(q; q)_∞`.
-/

noncomputable section

open Complex FigureEightDescendant StatementNotions.StateIntegral

open scoped ComplexConjugate Real Topology

namespace HolomorphicBlocks

/-- The theta function of the lower nome as a function on the plane. -/
def planeTheta (a t : ℂ) : ℂ := theta (exp (-2 * π * I * a⁻¹ ^ 2)) (exp (2 * π * a⁻¹ * t))

variable {a : ℂ}

theorem differentiable_planeTheta (ha : 0 < a.re) (him : 0 < a.im) :
    Differentiable ℂ (planeTheta a) := by
  have h := differentiable_qProd (norm_nome_lt ha him).2
  have h1 : Differentiable ℂ fun t => exp (-2 * π * I * a⁻¹ ^ 2) / exp (2 * π * a⁻¹ * t) :=
    (differentiable_const _).div (by fun_prop) fun t => exp_ne_zero _
  exact (h.comp (by fun_prop : Differentiable ℂ fun t => exp (2 * π * a⁻¹ * t))).mul (h.comp h1)

/-- The zeros of the theta function. -/
theorem planeTheta_ne_zero (ha : 0 < a.re) (him : 0 < a.im) {t : ℂ}
    (ht : ∀ k n : ℤ, t ≠ k * (a * I) + n * (a⁻¹ * I)) : planeTheta a t ≠ 0 := by
  have h0 : a ≠ 0 := fun h => by simp [h] at ha
  refine mul_ne_zero ?_ (qProd_ne_zero (norm_nome_lt ha him).2 fun n h => ?_)
  · have := denom_ne_zero ha him fun k n => ht k n
    rwa [denom, add_sub_cancel_left] at this
  · rw [div_mul_eq_mul_div, ← pow_succ', ← exp_nat_mul, ← exp_sub, exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ht (-k) (-(n + 1)) ?_
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp at hk ⊢
    push_cast at hk ⊢
    linear_combination -hk

/-- In the open cell the theta function vanishes at the centre alone. -/
theorem planeTheta_ne_zero_of_mem (ha : 0 < a.re) (him : 0 < a.im) {t : ℂ}
    (ht : t ∈ openCell (a * I) (a⁻¹ * I)) (h0 : t ≠ 0) : planeTheta a t ≠ 0 := by
  refine planeTheta_ne_zero ha him fun k n h => h0 ?_
  have hpos := im_direction_pos ha him
  obtain ⟨h1, h2⟩ := im_mul_conj (p := a * I) (r := a⁻¹ * I) k n
  push_cast at h1 h2
  obtain ⟨h3, h4⟩ := ht
  rw [h, h1, abs_mul, abs_of_pos hpos, mul_lt_iff_lt_one_left hpos] at h3
  rw [h, h2, abs_mul, abs_of_pos hpos, abs_neg, mul_lt_iff_lt_one_left hpos] at h4
  have hk : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  have hn : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  simpa [hk, hn] using h

/-- The first factor of the theta function split off. -/
theorem planeTheta_eq (ha : 0 < a.re) (him : 0 < a.im) (t : ℂ) :
    planeTheta a t = (1 - exp (2 * π * a⁻¹ * t)) *
      (deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (π * a⁻¹ * t) *
        deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (-(π * a⁻¹ * t))) := by
  have e : 2 * (π * a⁻¹ * t) = 2 * π * a⁻¹ * t := by ring
  rw [planeTheta, theta, qProd_eq_mul (norm_nome_lt ha him).2 (exp (2 * π * a⁻¹ * t)),
    deformedTail_eq, deformedTail_eq, zero_add, pow_one, mul_neg, exp_neg, e, div_eq_mul_inv,
    mul_comm (exp (2 * π * a⁻¹ * t)), mul_assoc]

/-- The symmetry of the theta function. -/
theorem planeTheta_neg (ha : 0 < a.re) (him : 0 < a.im) (t : ℂ) :
    planeTheta a (-t) = -exp (-(2 * π * a⁻¹ * t)) * planeTheta a t := by
  rw [planeTheta_eq ha him, planeTheta_eq ha him]
  simp only [mul_neg, neg_neg]
  have h : exp (-(2 * π * a⁻¹ * t)) * exp (2 * π * a⁻¹ * t) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination -(deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (π * a⁻¹ * t) *
    deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (-(π * a⁻¹ * t))) * h

/-- The derivative of a product whose first factor vanishes. -/
theorem hasDerivAt_one_sub_exp_mul {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) (c : ℂ) :
    HasDerivAt (fun t => (1 - exp (c * t)) * f t) (-c * f 0) 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).const_mul c).cexp.const_sub 1).fun_mul hf.hasDerivAt
  simpa using h

/-- The theta function has a simple zero at the origin. -/
theorem hasDerivAt_planeTheta (ha : 0 < a.re) (him : 0 < a.im) :
    HasDerivAt (planeTheta a)
      (-(2 * π * a⁻¹) * deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 0 ^ 2) 0 := by
  have hd := differentiable_deformedTail (norm_nome_lt ha him).2 0
  have h := hasDerivAt_one_sub_exp_mul (f := fun t =>
    deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (π * a⁻¹ * t) *
      deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 (-(π * a⁻¹ * t)))
    ((hd.comp (by fun_prop)).mul (hd.comp (by fun_prop))).differentiableAt (2 * π * a⁻¹)
  rw [← funext (planeTheta_eq ha him)] at h
  simpa [sq] using h

/-- The quotient of the theta function by `t`. -/
def slope (a : ℂ) : ℂ → ℂ := dslope (planeTheta a) 0

theorem mul_slope (ha : 0 < a.re) (him : 0 < a.im) (t : ℂ) : t * slope a t = planeTheta a t := by
  have h := sub_smul_dslope (planeTheta a) 0 t
  rw [planeTheta_eq ha him 0] at h
  rw [slope]
  simpa using h

theorem differentiable_slope (ha : 0 < a.re) (him : 0 < a.im) : Differentiable ℂ (slope a) :=
  differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2
    (differentiable_planeTheta ha him).differentiableOn)

theorem slope_zero (ha : 0 < a.re) (him : 0 < a.im) :
    slope a 0 = -(2 * π * a⁻¹) * deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 0 ^ 2 := by
  rw [slope, dslope_same, (hasDerivAt_planeTheta ha him).deriv]

/-- In the open cell the quotient has no zero. -/
theorem slope_ne_zero (ha : 0 < a.re) (him : 0 < a.im) {t : ℂ}
    (ht : t ∈ openCell (a * I) (a⁻¹ * I)) : slope a t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | h0
  · have h : a ≠ 0 := fun h => by simp [h] at ha
    rw [slope_zero ha him]
    have := deformedTail_zero_ne_zero (norm_nome_lt ha him).2 0
    have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hp) (inv_ne_zero h)))
      (pow_ne_zero 2 this)
  · exact right_ne_zero_of_mul (mul_slope ha him t ▸ planeTheta_ne_zero_of_mem ha him ht h0)

/-- **The logarithmic derivative of the quotient** at the origin is `π / a`. -/
theorem hasDerivAt_slope (ha : 0 < a.re) (him : 0 < a.im) :
    HasDerivAt (slope a) (π * a⁻¹ * slope a 0) 0 := by
  have hd := (differentiable_slope ha him 0).hasDerivAt
  -- the symmetry of the theta function
  have hs : (fun t => slope a (-t)) = fun t => exp (-(2 * π * a⁻¹) * t) * slope a t := by
    funext t
    rcases eq_or_ne t 0 with rfl | h0
    · simp
    · refine mul_left_cancel₀ (neg_ne_zero.2 h0) ?_
      rw [mul_slope ha him, planeTheta_neg ha him, ← mul_slope ha him t]
      ring_nf
  have h1 : HasDerivAt (fun t => slope a (-t)) (-deriv (slope a) 0) 0 := by
    have := (neg_zero (G := ℂ)).symm ▸ hd
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℂ) this (hasDerivAt_neg (0 : ℂ))
  have h2 := ((hasDerivAt_id (0 : ℂ)).const_mul (-(2 * π * a⁻¹))).cexp.fun_mul hd
  simp only [id] at h2
  rw [← hs] at h2
  have h3 := h1.unique h2
  simp only [mul_zero, exp_zero, one_mul, mul_one] at h3
  refine hd.congr_deriv ?_
  linear_combination (-1 / 2 : ℂ) * h3

/-- **The transformation law** of the products `(q; q)_∞` and `(q'; q')_∞`, from the inversion
relation at a common zero of its two sides. -/
theorem sq_mul_deformedTail (ha : 0 < a.re) (him : 0 < a.im) :
    a ^ 2 * deformedTail (exp (2 * π * I * a ^ 2)) 0 0 ^ 2 =
      -(exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * exp (π * I * (I / 2 * (a + a⁻¹)) ^ 2)) *
        deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 0 ^ 2 := by
  have h0 : a ≠ 0 := fun h => by simp [h] at ha
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  set q := exp (2 * π * I * a ^ 2) with hqdef
  set q' := exp (-2 * π * I * a⁻¹ ^ 2) with hq'def
  set c := I / 2 * (a + a⁻¹) with hc
  set κ := exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12)
  have hn (t : ℂ) : numer a (-(c + t)) =
      (1 - exp (-(2 * π * a) * t)) * deformedTail q 0 (-(π * a * t)) := by
    rw [numer, ← hc, ← hqdef, qProd_eq_mul hq, deformedTail_eq, zero_add, pow_one,
      show 2 * π * a * (-(c + t) + c) = -(2 * π * a) * t by ring,
      show 2 * -(π * a * t) = -(2 * π * a) * t by ring, mul_comm q]
  have hd (t : ℂ) : denom a (c + t) =
      (1 - exp (2 * π * a⁻¹ * t)) * deformedTail q' 0 (π * a⁻¹ * t) := by
    rw [denom, ← hc, ← hq'def, add_sub_cancel_left, qProd_eq_mul hq', deformedTail_eq, zero_add,
      pow_one, show 2 * (π * a⁻¹ * t) = 2 * π * a⁻¹ * t by ring, mul_comm q']
  have hfun : (fun t => (1 - exp (-(2 * π * a) * t)) *
      (numer a (c + t) * deformedTail q 0 (-(π * a * t)))) = fun t =>
        (1 - exp (2 * π * a⁻¹ * t)) * (κ * exp (π * I * (c + t) ^ 2) *
          (deformedTail q' 0 (π * a⁻¹ * t) * denom a (-(c + t)))) := by
    funext t
    have h := numer_mul_numer_neg ha him (c + t)
    rw [hn, hd] at h
    linear_combination h
  have dn := differentiable_numer ha him
  have dd := differentiable_denom ha him
  have dt := differentiable_deformedTail hq 0
  have dt' := differentiable_deformedTail hq' 0
  have h1 := hasDerivAt_one_sub_exp_mul
    (f := fun t => numer a (c + t) * deformedTail q 0 (-(π * a * t)))
    (by fun_prop : Differentiable ℂ _).differentiableAt (-(2 * π * a))
  have h2 := hasDerivAt_one_sub_exp_mul (f := fun t => κ * exp (π * I * (c + t) ^ 2) *
      (deformedTail q' 0 (π * a⁻¹ * t) * denom a (-(c + t))))
    (by fun_prop : Differentiable ℂ _).differentiableAt (2 * π * a⁻¹)
  rw [hfun] at h1
  have h3 := h1.unique h2
  have e1 : numer a c = deformedTail q 0 0 := by
    have := numer_lattice h0 0 0 0
    simpa using this
  have e2 : denom a (-c) = deformedTail q' 0 0 := by
    rw [denom, deformedTail_eq, zero_add, pow_one, mul_zero, exp_zero, mul_one]
    congr 1
    rw [hq'def, exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    rw [hc]
    push_cast
    field_simp
    ring
  simp only [add_zero, mul_zero, neg_zero, e1, e2] at h3
  field_simp at h3
  linear_combination h3

end HolomorphicBlocks

end
