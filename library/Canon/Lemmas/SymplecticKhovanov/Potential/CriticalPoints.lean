import Canon.Lemmas.FurtherNotions.NilpotentSlice.HomogeneousSlice
import Canon.Lemmas.Symplectic.NilpotentSlice.Infinity
import Canon.Lemmas.SymplecticKhovanov.Potential.Basic

/-!
# Critical points of a potential on the fibres of the slice

The contracting action on the slice carries vectors tangent to the orbits of matrices to such
vectors.  Rescaled to the unit sphere, an asymptotically homogeneous potential is nearly homogeneous
far out, and near the nilpotent matrices there are vectors tangent to the orbits that are nearly
those of the action.  So the points at which the potential is critical along the orbits are bounded
over bounded sets of configurations.

## Main definitions and results

* `SymplecticKhovanov.IsOrbitDirection y v`: the vector `v` is tangent to the orbit of `y`.
* `SymplecticKhovanov.IsSlicePotential.exists_norm_le_of_critical`
-/

open Filter Set Topology Matrix FurtherNotions.NilpotentSlice Symplectic.NilpotentSlice
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The vector `v` of the slice is tangent to the orbit of the matrix `y`: as a matrix it is a
commutator with `y`. -/
def IsOrbitDirection (y v : Slice n) : Prop :=
  ∃ u, sliceMatrix v - sliceMatrix (0 : Slice n) = u * sliceMatrix y - sliceMatrix y * u

/-- The contracting action: the entries of block `i` are multiplied by `r ^ (i + 1)`. -/
def weightScale (r : ℂ) : Slice n →ₗ[ℂ] Slice n where
  toFun y := ⟨WithLp.toLp 2 fun p => r ^ (p.1.val + 1) * y.1 p,
    fun i hi => by simp only [hi]; linear_combination r * y.2 i hi⟩
  map_add' y z := Subtype.ext (PiLp.ext fun p => by simp [mul_add])
  map_smul' c y := Subtype.ext (PiLp.ext fun p => by simp [mul_left_comm])

theorem entry_weightScale (r : ℂ) (p : Fin n × Fin 2 × Fin 2) (y : Slice n) :
    entry p (weightScale r y) = r ^ (p.1.val + 1) * entry p y := rfl

theorem sliceMatrix_weightScale {r : ℂ} (hr : r ≠ 0) (y : Slice n) :
    sliceMatrix (weightScale r y) = scale r (sliceMatrix y) := by
  ext p q
  rw [scale_apply, sliceMatrix, sliceMatrix]
  by_cases hq : q.1.val = 0
  · simp [hq, weightScale]
  · by_cases h : p.1.val + 1 = q.1.val ∧ p.2 = q.2
    · simp [hq, h, hr]
    · simp [hq, h]

theorem IsOrbitDirection.weightScale {y v : Slice n} (h : IsOrbitDirection y v) {r : ℂ}
    (hr : r ≠ 0) : IsOrbitDirection (weightScale r y) (weightScale r v) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨r⁻¹ • scale r u, ?_⟩
  have h0 : scale r (sliceMatrix v - sliceMatrix 0) = scale r (sliceMatrix v) -
      scale r (sliceMatrix 0) := eq_sub_of_add_eq (by rw [← scale_add, sub_add_cancel])
  have h1 : scale r (u * sliceMatrix y - sliceMatrix y * u) = scale r (u * sliceMatrix y) -
      scale r (sliceMatrix y * u) := eq_sub_of_add_eq (by rw [← scale_add, sub_add_cancel])
  rw [sliceMatrix_weightScale hr, sliceMatrix_weightScale hr, smul_mul_assoc, mul_smul_comm,
    ← scale_mul hr, ← scale_mul hr, inv_smul_smul₀ hr, inv_smul_smul₀ hr, ← h1, ← hu, h0,
    ← sliceMatrix_weightScale hr 0, map_zero]

/-- The contracting action scales the coefficients of the characteristic polynomial. -/
theorem coeff_charpoly_weightScale {r : ℂ} (hr : r ≠ 0) (y : Slice n) {i : ℕ} (hi : i ≤ 2 * n) :
    (sliceMatrix (weightScale r y)).charpoly.coeff i =
      r ^ (2 * n - i) * (sliceMatrix y).charpoly.coeff i := by
  have hc : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [mul_comm]
  have hM : sliceMatrix (weightScale r y) = Matrix.of fun p q : Fin n × Fin 2 =>
      if (q.1 : ℕ) = 0 then r ^ ((p.1 : ℕ) + 1) * sliceMatrix y p q else sliceMatrix y p q := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hj : (j : ℕ) = 0 <;> simp [sliceMatrix, hj, weightScale]
  have h : (sliceMatrix (weightScale r y)).charpoly.comp (Polynomial.C r * Polynomial.X) =
      Polynomial.C (r ^ (2 * n)) * (sliceMatrix y).charpoly := Polynomial.funext fun x => by
    rw [Polynomial.eval_comp, Polynomial.eval_C_mul, Polynomial.eval_C_mul, Polynomial.eval_X, hM,
      eval_charpoly_weightedScale _ (fun i j a b hj => by simp [sliceMatrix, hj]) hr, hc]
  have h1 := congrArg (fun p => Polynomial.coeff p i) h
  simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at h1
  have h2 : r ^ (2 * n) = r ^ (2 * n - i) * r ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  refine mul_right_cancel₀ (pow_ne_zero i hr) ?_
  rw [h1, h2]
  ring

/-- The power of the modulus is homogeneous, and so is its derivative. -/
theorem fderiv_norm_rpow_smul {β : ℝ} (hβ : 1 < β) {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) (s * z) (s * w) =
      s ^ β * fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w := by
  have h1 : ⟪(s : ℂ) * z, (s : ℂ) * w⟫_ℝ = s ^ 2 * ⟪z, w⟫_ℝ := by
    simp only [Complex.inner, map_mul, Complex.conj_ofReal]
    rw [show (s : ℂ) * w * (s * (starRingEnd ℂ) z) = ((s ^ 2 : ℝ) : ℂ) * (w * (starRingEnd ℂ) z) by
      push_cast; ring, Complex.re_ofReal_mul]
  have h2 : s ^ β = s ^ (β - 2) * s ^ 2 := by
    rw [← Real.rpow_add_natCast hs.ne']
    congr 1
    push_cast
    ring
  rw [fderiv_norm_rpow' hβ, fderiv_norm_rpow' hβ, h1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg z), h2]
  ring

/-- The differential of a summand is that of the power of the modulus, up to a constant. -/
theorem IsSummand.exists_abs_fderiv_sub_le {β : ℝ} {φ : ℂ → ℝ} (h : IsSummand β φ) :
    ∃ C, ∀ z w, |fderiv ℝ φ z w - fderiv ℝ (fun x : ℂ => ‖x‖ ^ β) z w| ≤ C * ‖w‖ := by
  have h1 : ContDiff ℝ 1 fun z : ℂ => φ z - ‖z‖ ^ β :=
    (h.contDiff.of_le (by simp)).sub (contDiff_norm_rpow h.one_lt)
  obtain ⟨C, hC⟩ := (h1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨C, fun z w => ?_⟩
  have h2 := (fderiv ℝ (fun z : ℂ => φ z - ‖z‖ ^ β) z).le_of_opNorm_le (hC z) w
  rwa [fderiv_fun_sub (h.contDiff.differentiable (by simp) z)
    (differentiable_norm_rpow h.one_lt z)] at h2

/-- A matrix of trace zero with entries in the first block column only is a direction of the
slice. -/
theorem exists_sliceMatrix_sub_eq {v : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ}
    (hv : ∀ p (j : Fin n) b, (j : ℕ) ≠ 0 → v p (j, b) = 0) (ht : v.trace = 0) :
    ∃ w : Slice n, sliceMatrix w - sliceMatrix (0 : Slice n) = v := by
  rcases n with _ | m
  · exact ⟨0, Matrix.ext fun p => p.1.elim0⟩
  refine ⟨⟨WithLp.toLp 2 fun p => v (p.1, p.2.1) (0, p.2.2), fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two] at ht
    have h0 : ∀ (k : Fin m) a, v (k.succ, a) (k.succ, a) = 0 := fun k a => hv _ _ _ (by simp)
    simp only [Matrix.diag_apply, h0, Finset.sum_const_zero, add_zero] at ht
    simpa using ht
  · ext p ⟨j, b⟩
    by_cases hj : (j : ℕ) = 0
    · obtain rfl : j = 0 := Fin.ext hj
      simp [sliceMatrix]
    · simp [sliceMatrix, hj, hv p j b hj]

/-- **Critical points along the orbits are bounded.**  The points at which the potential is critical
in all directions of the slice tangent to the orbits are bounded where the coefficients of the
characteristic polynomial are. -/
theorem IsSlicePotential.exists_norm_le_of_critical {α : ℝ} {φ : ℕ → ℂ → ℝ}
    (h : IsSlicePotential n α φ) (c : ℝ) : ∃ R : ℝ, ∀ y : Slice n,
      (∀ i < 2 * n, ‖(sliceMatrix y).charpoly.coeff i‖ ≤ c) →
        (∀ v, IsOrbitDirection y v → fderiv ℝ (slicePotential n φ) y v = 0) → ‖y‖ ≤ R := by
  have hφ := h.isSummand
  have hα : 0 < α := (Nat.cast_nonneg n).trans_lt h.lt_exponent
  let β : Fin n → ℝ := fun i => α / (i + 1)
  let ξ : Slice n → ℝ := fun y => ∑ p, ‖entry p y‖ ^ β p.1
  have hξ : Continuous ξ := continuous_finsetSum _ fun p _ =>
    (entry p).continuous.norm.rpow_const fun _ => Or.inr (zero_le_one.trans (hφ p.1).one_lt.le)
  have hξle : ∀ y, ‖y‖ ≤ ξ y + ∑ _p : Fin n × Fin 2 × Fin 2, (1 : ℝ) := h.norm_le_sum_rpow
  -- the unit sphere and the derivative of the homogeneous part on matrices
  let K : Set (Slice n) := {y | ξ y = 1}
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded (isClosed_eq hξ continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨_, fun y hy =>
      (hξle y).trans_eq (by rw [show ξ y = 1 from hy])⟩)
  have hsl : Continuous (sliceMatrix (n := n)) := continuous_matrix fun p q => by
    unfold sliceMatrix
    split
    · exact ((entry (p.1, p.2, q.2)).continuous).add continuous_const
    · exact continuous_const
  let D : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ → ℝ :=
    fun y v => ∑ p : Fin n × Fin 2 × Fin 2, fderiv ℝ (fun z : ℂ => ‖z‖ ^ β p.1)
      (y (p.1, p.2.1) (⟨0, p.1.pos⟩, p.2.2)) (v (p.1, p.2.1) (⟨0, p.1.pos⟩, p.2.2))
  have hD : Continuous (Function.uncurry D) := continuous_finsetSum _ fun p _ =>
    (((contDiff_norm_rpow (hφ p.1).one_lt).continuous_fderiv (by simp)).comp
      (continuous_fst.matrix_elem _ _)).clm_apply (continuous_snd.matrix_elem _ _)
  have hent : ∀ (y : Slice n) (p : Fin n × Fin 2 × Fin 2),
      sliceMatrix y (p.1, p.2.1) (⟨0, p.1.pos⟩, p.2.2) = entry p y := fun y p => by
    simp [sliceMatrix, entry_apply]
  obtain ⟨ε, hε, M, hM⟩ := exists_bound_tangent_derivative_pos (𝕜 := ℂ) (ι := Fin 2) (m := n)
    (sliceMatrix '' K) (hK.image hsl) (by
      rintro _ ⟨y, -, rfl⟩ i j a b hj
      simp [sliceMatrix, hj]) D hD (by
      rintro _ ⟨y, hy, rfl⟩ -
      have h1 : D (sliceMatrix y) (Matrix.of fun p q : Fin n × Fin 2 =>
          if (q.1 : ℕ) = 0 then ((p.1 : ℕ) + 1 : ℂ) * sliceMatrix y p q else 0) = α * ξ y := by
        simp only [D, ξ, Matrix.of_apply, if_true, Finset.mul_sum, hent]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h2 : ((p.1 : ℕ) + 1 : ℂ) * entry p y = ((p.1 : ℝ) + 1) • entry p y := by
          simp
        have h5 : fderiv ℝ (fun z : ℂ => ‖z‖ ^ β p.1) (entry p y) (entry p y) =
            β p.1 * ‖entry p y‖ ^ (β p.1 - 2) * ⟪entry p y, entry p y⟫_ℝ :=
          fderiv_norm_rpow' (hφ p.1).one_lt _ _
        rw [h2, map_smul, h5, real_inner_self_eq_norm_sq, smul_eq_mul]
        have h3 : ‖entry p y‖ ^ β p.1 = ‖entry p y‖ ^ (β p.1 - 2) * ‖entry p y‖ ^ 2 := by
          rcases eq_or_ne (entry p y) 0 with h0 | h0
          · have : β p.1 ≠ 0 := (zero_lt_one.trans (hφ p.1).one_lt).ne'
            simp [h0, this]
          rw [← Real.rpow_add_natCast (norm_pos_iff.2 h0).ne']
          congr 1
          push_cast
          ring
        have h4 : ((p.1 : ℝ) + 1) * β p.1 = α := mul_div_cancel₀ _ (by positivity)
        rw [h3]
        linear_combination ‖entry p y‖ ^ (β p.1 - 2) * ‖entry p y‖ ^ 2 * h4
      rw [h1, show ξ y = 1 from hy, mul_one]
      exact hα)
  choose B hB using fun i => (hφ i).exists_abs_fderiv_sub_le
  let Q : ℝ := ∑ p : Fin n × Fin 2 × Fin 2, |B p.1| * |M|
  -- far out the potential is nearly homogeneous
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, ∀ r ≥ r₀, 1 ≤ r ∧ c < ε * r ∧ Q < ε * r ^ (α - n) := by
    have h1 : Tendsto (fun r : ℝ => ε * r ^ (α - n)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.2 h.lt_exponent)).const_mul_atTop hε
    exact eventually_atTop.1 ((eventually_ge_atTop 1).and
      (((tendsto_id.const_mul_atTop hε).eventually_gt_atTop c).and (h1.eventually_gt_atTop Q)))
  refine ⟨|r₀| ^ α + ∑ _p : Fin n × Fin 2 × Fin 2, (1 : ℝ), fun y hc hcrit => (hξle y).trans
    (add_le_add_left (le_of_not_gt fun hlt => ?_) _)⟩
  have hξ0 : 0 < ξ y := (by positivity : (0 : ℝ) ≤ |r₀| ^ α).trans_lt hlt
  let r : ℝ := ξ y ^ α⁻¹
  have hrα : r ^ α = ξ y := Real.rpow_inv_rpow hξ0.le hα.ne'
  have hr : r₀ ≤ r := (le_abs_self r₀).trans (le_of_lt
    ((Real.rpow_lt_rpow_iff (abs_nonneg r₀) (by positivity) hα).1 (hlt.trans_eq hrα.symm)))
  obtain ⟨hr1, hrc, hrQ⟩ := hr₀ r hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  let u : Slice n := weightScale (r : ℂ)⁻¹ y
  have hyu : y = weightScale (r : ℂ) u := Subtype.ext (PiLp.ext fun p => by
    change y.1 p = r ^ (p.1.val + 1) * ((r : ℂ)⁻¹ ^ (p.1.val + 1) * y.1 p)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hrC, one_pow, one_mul])
  have hpow : ∀ i : Fin n, (r ^ (i.val + 1)) ^ β i = r ^ α := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  have hu : ξ u = 1 := by
    have h1 : ξ y = r ^ α * ξ u := by
      conv_lhs => rw [hyu]
      simp only [ξ, entry_weightScale, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow (by positivity) (norm_nonneg _), hpow]
    rw [hrα] at h1
    exact (mul_right_cancel₀ hξ0.ne' ((one_mul _).trans (h1.trans (mul_comm _ _)))).symm
  have hcu : ∀ i < Fintype.card (Fin n × Fin 2), ‖(sliceMatrix u).charpoly.coeff i‖ < ε :=
    fun i hi => by
      have hi' : i < 2 * n := by simpa [mul_comm] using hi
      have h1 := hc i hi'
      rw [hyu, coeff_charpoly_weightScale hrC u hi'.le, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le] at h1
      have h2 : r ≤ r ^ (2 * n - i) := le_self_pow₀ hr1 (by omega)
      by_contra! h3
      have h4 : ε * r ≤ r ^ (2 * n - i) * ‖(sliceMatrix u).charpoly.coeff i‖ := by
        rw [mul_comm]
        gcongr
      linarith
  obtain ⟨v, hv1, ⟨x, hx⟩, hvM, hvε⟩ := hM _ ⟨u, hu, rfl⟩ hcu
  obtain ⟨w, hw⟩ := exists_sliceMatrix_sub_eq hv1 (by
    rw [hx, trace_sub, trace_mul_comm, sub_self])
  have hwv : ∀ p, v (p.1, p.2.1) (⟨0, p.1.pos⟩, p.2.2) = entry p w := fun p => by
    rw [← hw, Matrix.sub_apply, hent, hent, map_zero, sub_zero]
  have h0 := hcrit (weightScale r w) (by
    have h1 := IsOrbitDirection.weightScale ⟨x, hw.trans hx⟩ hrC
    rwa [← hyu] at h1)
  rw [h.fderiv_slicePotential] at h0
  -- the homogeneous part
  have h1 : ∑ p : Fin n × Fin 2 × Fin 2, fderiv ℝ (fun z : ℂ => ‖z‖ ^ β p.1) (entry p y)
      (entry p (weightScale r w)) = r ^ α * D (sliceMatrix u) v := by
    simp only [D, Finset.mul_sum, hent, hwv]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 := fderiv_norm_rpow_smul (hφ p.1).one_lt (pow_pos hr0 (p.1.val + 1)) (entry p u)
      (entry p w)
    have h3 : entry p y = ((r ^ (p.1.val + 1) : ℝ) : ℂ) * entry p u := by
      conv_lhs => rw [hyu]
      rw [entry_weightScale]
      push_cast
      rfl
    rw [h3, entry_weightScale, ← hpow p.1]
    push_cast at h2 ⊢
    exact h2
  -- the rest
  have h2 : |∑ p : Fin n × Fin 2 × Fin 2, (fderiv ℝ (φ p.1) (entry p y)
      (entry p (weightScale r w)) - fderiv ℝ (fun z : ℂ => ‖z‖ ^ β p.1) (entry p y)
        (entry p (weightScale r w)))| ≤ r ^ n * Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => (hB p.1 _ _).trans ?_
    rw [entry_weightScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      ← hwv]
    have h3 : r ^ (p.1.val + 1) ≤ r ^ n := pow_le_pow_right₀ hr1 p.1.isLt
    calc _ ≤ |B p.1| * (r ^ n * |M|) := by
          gcongr
          · exact le_abs_self _
          · exact (hvM _ _).trans (le_abs_self M)
      _ = _ := by ring
  rw [Finset.sum_sub_distrib, h0, h1, zero_sub, abs_neg] at h2
  have h3 : r ^ α = r ^ n * r ^ (α - n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    ring
  have h4 : r ^ n * (ε * r ^ (α - n)) ≤ r ^ n * Q := by
    refine le_trans ?_ ((le_abs_self _).trans h2)
    rw [h3]
    have : 0 < r ^ n * r ^ (α - n) := by positivity
    nlinarith
  exact absurd (le_of_mul_le_mul_left h4 (by positivity)) (not_le.2 hrQ)

end SymplecticKhovanov
