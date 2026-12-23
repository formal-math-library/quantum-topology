/-
The curvature of the standard cap and of all its derivatives.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric

/-!
# Initial data of a standard solution

Outside the unit ball the cap is invariant under dilations, so every `|∇ᵏRm|²` there takes only
its values on a compact sphere.

* `Riemannian.StandardCap.derivSq_capCoord_radial`: the invariance.
* `Riemannian.StandardCap.exists_derivSq_capCoord_le`: every `|∇ᵏRm|²` of the cap is bounded.
* `Riemannian.StandardCap.ginv_capCoord`, `ric_capCoord`: the inverse metric and the Ricci tensor.
* `Riemannian.StandardCap.scal_capCoord`: the scalar curvature of the cap.
* `Riemannian.StandardCap.scal_capCoord_of_one_le`: it is `(n - 1)(n - 2)/2` outside the ball.
* `Riemannian.StandardCap.exists_pos_le_scal_capCoord`: for `3 ≤ n` it is bounded below by a
  positive constant.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian.StandardCap

variable {n : ℕ}

/-- Outside the unit ball `|∇ᵏRm|²` of the cap is constant on rays. -/
theorem derivSq_capCoord_radial {c : ℝ} (hc : 0 < c) {y : Coord.Space n} (hy : 1 < ‖y‖)
    (hcy : 1 < c * ‖y‖) (k : ℕ) :
    Coord.derivSq capCoord k y = Coord.derivSq capCoord k (c • y) := by
  refine Coord.derivSq_pullback (τ := fun z => c • z) isMetricOn_capCoord isMetricOn_capCoord
    (mem_univ y) (mem_univ (c • y)) (contDiff_const_smul c).contDiffAt ?_ k
  have hd : ∀ z u : Coord.Space n, fderiv ℝ (fun w : Coord.Space n => c • w) z u = c • u := by
    intro z u
    rw [show (fun w : Coord.Space n => c • w) =
      ⇑(c • ContinuousLinearMap.id ℝ (Coord.Space n)) from rfl, ContinuousLinearMap.fderiv]
    simp
  have hopen : ∀ᶠ z : Coord.Space n in 𝓝 y, 1 < ‖z‖ ∧ 1 < c * ‖z‖ :=
    (continuous_norm.continuousAt.eventually_const_lt hy).and
      ((continuous_const.mul continuous_norm).continuousAt.eventually_const_lt hcy)
  filter_upwards [hopen] with z hz u v
  have hz0 : (0 : ℝ) < ‖z‖ := one_pos.trans hz.1
  rw [hd, hd, capCoord_of_one_le hz.1.le,
    capCoord_of_one_le (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]; exact hz.2.le),
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- All derivatives of the curvature of the cap are bounded. -/
theorem exists_derivSq_capCoord_le (k : ℕ) :
    ∃ C, ∀ y : Coord.Space n, Coord.derivSq capCoord k y ≤ C := by
  have hcont : Continuous (Coord.derivSq (n := n) capCoord k) :=
    continuousOn_univ.1 (Coord.contDiffOn_derivSq isMetricOn_capCoord k).continuousOn
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Coord.Space n) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, fun y => ?_⟩
  rcases le_or_gt ‖y‖ 2 with h | h
  · exact (le_abs_self _).trans (hC y (mem_closedBall_zero_iff.2 h))
  · have hy0 : 0 < ‖y‖ := two_pos.trans h
    rw [derivSq_capCoord_radial (c := 2 / ‖y‖) (by positivity) (by linarith)
      (by rw [div_mul_cancel₀ _ hy0.ne']; norm_num)]
    refine (le_abs_self _).trans (hC _ (mem_closedBall_zero_iff.2 (le_of_eq ?_)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hy0.ne']

/-- The inverse of the cap metric in components. -/
theorem ginv_capCoord (y : Coord.Space n) (i j : Fin n) :
    Coord.ginv capCoord i j y =
      if i = j then (2 * Real.exp (logFactor (‖y‖ ^ 2)))⁻¹ else 0 := by
  set lam := 2 * Real.exp (logFactor (‖y‖ ^ 2)) with hlam
  have hgram : Coord.gram capCoord y = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Coord.gram, capCoord_apply, hlam, Coord.vec, EuclideanSpace.inner_single_left,
      Matrix.one_apply]
  rw [Coord.ginv, hgram, show (lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
    lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) from Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ (by positivity), one_smul])]
  simp [Matrix.one_apply]

/-- **The Ricci tensor of the cap**, by polarisation of the quadratic form of the curvature. -/
theorem ric_capCoord (y : Coord.Space n) (i j : Fin n) :
    Coord.ric capCoord i j y =
      (2 * deriv rate (‖y‖ ^ 2) + rate (‖y‖ ^ 2) ^ 2) * ((n : ℝ) - 2) * (y i * y j) +
        ((2 * deriv rate (‖y‖ ^ 2) + rate (‖y‖ ^ 2) ^ 2) * ‖y‖ ^ 2 +
          ((n : ℝ) - 1) * (rate (‖y‖ ^ 2) * (2 - ‖y‖ ^ 2 * rate (‖y‖ ^ 2)))) *
          (if i = j then 1 else 0) := by
  set lam := 2 * Real.exp (logFactor (‖y‖ ^ 2)) with hlam
  set a := 2 * deriv rate (‖y‖ ^ 2) + rate (‖y‖ ^ 2) ^ 2
  set b := rate (‖y‖ ^ 2) * (2 - ‖y‖ ^ 2 * rate (‖y‖ ^ 2))
  set A := a * ((n : ℝ) - 2)
  set B := a * ‖y‖ ^ 2 + ((n : ℝ) - 1) * b
  have hQ : ∀ v : Coord.Space n, ∑ p, curvature capCoord y (Coord.vec p) v v p =
      A * ⟪y, v⟫ ^ 2 + B * ‖v‖ ^ 2 := by
    intro v
    have hp : ∀ p, curvature capCoord y (Coord.vec p) v v p =
        a * (y p ^ 2 * ‖v‖ ^ 2 + ⟪y, v⟫ ^ 2 - 2 * ⟪y, v⟫ * (y p * v p)) +
          b * (‖v‖ ^ 2 - v p ^ 2) := fun p => by
      have h := apply_curvature_capCoord y (Coord.vec p) v
      rw [capCoord_apply, ← hlam, mul_right_inj' (by positivity), norm_sub_sq_real] at h
      simp only [Coord.vec, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
        norm_smul, real_inner_smul_right, PiLp.norm_single, Real.norm_eq_abs, PiLp.smul_apply,
        smul_eq_mul, conj_trivial, abs_one, one_mul, mul_one, mul_pow, sq_abs, one_pow] at h
      rw [h]
      simp only [a, b]
      ring
    have hv : ‖v‖ ^ 2 = ∑ p, v p ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    have hy : ‖y‖ ^ 2 = ∑ p, y p ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    have hyv : ∑ p, y p * v p = ⟪y, v⟫ := by simp [PiLp.inner_apply, mul_comm]
    simp only [hp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hyv,
      ← hv, ← hy, A, B]
    ring
  have hg := isMetricOn_capCoord (E := Coord.Space n)
  have hR : ∀ u v w : Coord.Space n,
      curvature capCoord y u v w = curvatureLM hg (mem_univ y) u v w := fun _ _ _ => rfl
  have hij := hQ (Coord.vec i + Coord.vec j)
  have hi := hQ (Coord.vec i)
  have hj := hQ (Coord.vec j)
  simp only [hR, map_add, LinearMap.add_apply, PiLp.add_apply, Finset.sum_add_distrib,
    inner_add_right, norm_add_sq_real] at hij hi hj
  simp only [← hR, Coord.vec, EuclideanSpace.inner_single_right, PiLp.norm_single, norm_one,
    conj_trivial, one_mul, one_pow, mul_one, PiLp.single_apply] at hij hi hj
  have hsymm : Coord.ric capCoord j i y = Coord.ric capCoord i j y :=
    Coord.ric_symm hg (mem_univ y) j i
  simp only [Coord.ric, Coord.riem, Coord.vec] at hsymm ⊢
  rcases eq_or_ne i j with rfl | h
  · simp only [if_true, mul_one] at hij ⊢
    linarith
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero, add_zero] at hij ⊢
    linarith

/-- **The scalar curvature of the cap.** -/
theorem scal_capCoord (y : Coord.Space n) :
    Coord.scal capCoord y =
      ((n : ℝ) - 1) * (2 * (rate (‖y‖ ^ 2) + ‖y‖ ^ 2 * deriv rate (‖y‖ ^ 2)) * 2 +
          ((n : ℝ) - 2) * (rate (‖y‖ ^ 2) * (2 - ‖y‖ ^ 2 * rate (‖y‖ ^ 2)))) /
        (2 * Real.exp (logFactor (‖y‖ ^ 2))) := by
  have hsum : ‖y‖ ^ 2 = ∑ i : Fin n, y i * y i := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq]
  simp only [Coord.scal, ginv_capCoord, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ric_capCoord, mul_one, mul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← hsum]
  ring

/-- Outside the unit ball the scalar curvature of the cap is that of the cylinder. -/
theorem scal_capCoord_of_one_le {y : Coord.Space n} (hy : 1 ≤ ‖y‖) :
    Coord.scal capCoord y = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
  have hcont : Continuous (Coord.scal (n := n) capCoord) :=
    continuousOn_univ.1 (Coord.contDiffOn_scal isMetricOn_capCoord).continuousOn
  have hout : ∀ z : Coord.Space n, 1 < ‖z‖ →
      Coord.scal capCoord z = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
    intro z hz
    have hs : 1 < ‖z‖ ^ 2 := one_lt_pow₀ hz two_ne_zero
    have hz0 : ‖z‖ ≠ 0 := (one_pos.trans hz).ne'
    rw [scal_capCoord, rate_of_one_le hs.le, deriv_rate_of_one_lt hs,
      exp_logFactor_of_one_le hs.le]
    field_simp
    ring
  rcases hy.eq_or_lt with h | h
  · have hlim : Filter.Tendsto (fun t : ℝ => Coord.scal capCoord (t • y)) (𝓝[>] 1)
        (𝓝 (Coord.scal capCoord y)) := by
      have := (hcont.comp (continuous_id.smul continuous_const)).tendsto (1 : ℝ) (f := fun t : ℝ =>
        Coord.scal capCoord (t • y))
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (Filter.Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (hout _ ?_).symm
    rw [norm_smul, ← h, mul_one, Real.norm_eq_abs, abs_of_pos (one_pos.trans ht)]
    exact ht
  · exact hout y h

/-- For `3 ≤ n` the scalar curvature of the cap is everywhere positive. -/
theorem scal_capCoord_pos (hn : 3 ≤ n) (y : Coord.Space n) : 0 < Coord.scal capCoord y := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [scal_capCoord]
  refine div_pos (mul_pos (by linarith) (add_pos_of_nonneg_of_pos ?_ ?_)) (by positivity)
  · have := rate_add_mul_deriv_nonneg (sq_nonneg ‖y‖)
    positivity
  · exact mul_pos (by linarith) (mul_pos (rate_pos _) (by linarith [mul_rate_le_one (‖y‖ ^ 2)]))

/-- For `3 ≤ n` the scalar curvature of the cap is at least a positive constant. -/
theorem exists_pos_le_scal_capCoord (hn : 3 ≤ n) :
    ∃ c > 0, ∀ y : Coord.Space n, c ≤ Coord.scal capCoord y := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, hm, hle⟩ := (isCompact_closedBall (0 : Coord.Space n) 1).exists_forall_le' (a := 0)
    (continuousOn_univ.1
      (Coord.contDiffOn_scal isMetricOn_capCoord).continuousOn).continuousOn
    fun y _ => scal_capCoord_pos hn y
  refine ⟨min m (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2),
    lt_min hm (div_pos (mul_pos (by linarith) (by linarith)) two_pos), fun y => ?_⟩
  rcases le_or_gt ‖y‖ 1 with h | h
  · exact (min_le_left _ _).trans (hle y (mem_closedBall_zero_iff.2 h))
  · exact (min_le_right _ _).trans_eq (scal_capCoord_of_one_le h.le).symm

end Riemannian.StandardCap
