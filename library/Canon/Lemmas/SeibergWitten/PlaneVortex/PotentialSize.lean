/-
The size of the potential of a vortex.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Barrier
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential

/-!
# The size of the potential of a vortex

Let `g` be the potential of the vortex with the zeros `a i`.  Then `exp g` is comparable to the
product of the functions `(1 + |z - a i|)⁻¹`, with constants that depend on the degree only: sums of
the functions `- log (c + |z - a i|²) / 2` and constants are a subsolution and a supersolution of
the equation for `g`, for large and for small `c`.

## Main results

* `SeibergWitten.PlaneVortex.exists_exp_potential_le`: the bounds.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ c t : ℝ} {m : ℕ}

/-- **Maximum principle**: a function that vanishes at infinity and is strictly subharmonic where it
is larger than `T` is at most `T`. -/
private theorem le_of_laplacian_pos {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {T : ℝ} (hT : 0 < T)
    (h0 : Tendsto u (cocompact ℂ) (𝓝 0)) (h : ∀ z, T < u z → 0 < Δ u z) (z : ℂ) : u z ≤ T := by
  by_contra! hz
  obtain ⟨x, hx⟩ := hu.continuous.exists_forall_ge' z (h0.eventually_le_const (hT.trans hz))
  exact (h x (hz.trans_le (hx z))).not_ge
    (laplacian_nonpos_of_isLocalMax hu.contDiffAt (Eventually.of_forall hx))

/-- The sum of the functions `log (c + |z - a i|²)`. -/
private theorem contDiff_sum_log (hc : 0 < c) (a : Fin m → ℂ) :
    ContDiff ℝ ∞ (fun z => ∑ i, Real.log (c + ‖z - a i‖ ^ 2)) ∧ ∀ z,
      Δ (fun z => ∑ i, Real.log (c + ‖z - a i‖ ^ 2)) z =
        ∑ i, 4 * c / (c + ‖z - a i‖ ^ 2) ^ 2 := by
  have h1 := contDiff_sum_translates (f := fun w => Real.log (c + ‖w‖ ^ 2))
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun z => by positivity) (Finset.univ.val.map a)
  simp only [laplacian_log_add_norm_sq hc, Multiset.map_map] at h1
  exact h1

/-- The potential near infinity. -/
private theorem tendsto_potential_add (hκ : 0 < κ) (hc : 0 < c) (a : Fin m → ℂ) :
    Tendsto (fun z => potential κ (∏ i, (X - C (a i))) z +
      1 / 2 * ∑ i, Real.log (c + ‖z - a i‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  have hP : (∏ i, (X - C (a i))).Monic := monic_prod_X_sub_C _ _
  have hn (i : Fin m) : Tendsto (fun z => ‖z - a i‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop.comp
      (Homeomorph.subRight (a i)).isClosedEmbedding.tendsto_cocompact
  have h1 := ((potential_spec hκ hP).2.tendsto_norm hκ).log one_ne_zero
  have h2 (i : Fin m) : Tendsto (fun z => 1 / 2 * Real.log (c / ‖z - a i‖ ^ 2 + 1)) (cocompact ℂ)
      (𝓝 0) := by
    have h3 := ((((tendsto_pow_atTop two_ne_zero).comp (hn i)).const_div_atTop c).add_const 1).log
      (by norm_num) |>.const_mul (1 / 2)
    rwa [zero_add, Real.log_one, mul_zero] at h3
  have h3 := h1.add (tendsto_finsetSum Finset.univ fun i _ => h2 i)
  rw [Real.log_one, Finset.sum_const_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_all.2 fun i => (hn i).eventually_gt_atTop 0] with z hz
  have h4 : ‖(∏ i, (X - C (a i))).eval z‖ = ∏ i, ‖z - a i‖ := by
    rw [eval_prod, norm_prod]
    simp
  have h5 (i : Fin m) : 1 / 2 * Real.log (c / ‖z - a i‖ ^ 2 + 1) =
      1 / 2 * Real.log (c + ‖z - a i‖ ^ 2) - Real.log ‖z - a i‖ := by
    have h6 := hz i
    rw [div_add_one (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [norm_mul, h4, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun i _ => (hz i).ne') (Real.exp_pos _).ne',
    Real.log_exp, Real.log_prod fun i _ => (hz i).ne', Finset.sum_congr rfl fun i _ => h5 i,
    Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- The Laplacian is linear. -/
private theorem laplacian_add_mul {f h : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (t : ℝ)
    (z : ℂ) : Δ (fun w => f w + t * h w) z = Δ f z + t * Δ h z :=
  (hf.contDiffAt.laplacian_add (hh.contDiffAt.const_smul t)).trans
    (congrArg _ (laplacian_smul t hh.contDiffAt))

/-- The Laplacian of the sum of the potential and the logarithms. -/
private theorem laplacian_potential_add (hκ : 0 < κ) (hc : 0 < c) (a : Fin m → ℂ) :
    ContDiff ℝ 2 (fun z => potential κ (∏ i, (X - C (a i))) z +
      1 / 2 * ∑ i, Real.log (c + ‖z - a i‖ ^ 2)) ∧ ∀ z, Δ (fun z =>
        potential κ (∏ i, (X - C (a i))) z + 1 / 2 * ∑ i, Real.log (c + ‖z - a i‖ ^ 2)) z =
          κ * ((∏ i, ‖z - a i‖ ^ 2) * Real.exp (2 * potential κ (∏ i, (X - C (a i))) z) - 1) +
            ∑ i, 2 * c / (c + ‖z - a i‖ ^ 2) ^ 2 := by
  have hP : (∏ i, (X - C (a i))).Monic := monic_prod_X_sub_C _ _
  obtain ⟨he, heΔ⟩ := contDiff_sum_log hc a
  have h1 := contDiff_infty.1 (potential_spec hκ hP).1 2
  have h2 := contDiff_infty.1 he 2
  have h3 (z : ℂ) : ‖(∏ i, (X - C (a i))).eval z‖ ^ 2 = ∏ i, ‖z - a i‖ ^ 2 := by
    rw [eval_prod, norm_prod, ← Finset.prod_pow]
    simp
  refine ⟨h1.add (contDiff_const.mul h2), fun z => ?_⟩
  rw [laplacian_add_mul h1 h2, heΔ, laplacian_potential hκ hP, h3, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The size of the potential of a vortex.** -/
theorem exists_exp_potential_le (hκ : 0 < κ) (m : ℕ) :
    ∃ K : ℝ, ∀ (a : Fin m → ℂ) (z : ℂ),
      1 ≤ K * (Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖)) ∧
        Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖) ≤ K := by
  have hexp {c : ℝ} (hc : 0 < c) (a : Fin m → ℂ) (z : ℂ) :
      Real.exp (∑ i, Real.log (c + ‖z - a i‖ ^ 2)) = ∏ i, (c + ‖z - a i‖ ^ 2) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (by positivity)
  have hsq (a : Fin m → ℂ) (z : ℂ) (t : ℝ) : (Real.exp t * ∏ i, (1 + ‖z - a i‖)) ^ 2 =
      Real.exp (2 * t) * ∏ i, (1 + ‖z - a i‖) ^ 2 := by
    rw [mul_pow, ← Finset.prod_pow, ← Real.exp_nat_mul]
    norm_num
  have hprod {x y : Fin m → ℝ} {K : ℝ} (h0 : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ K * y i) :
      ∏ i, x i ≤ K ^ m * ∏ i, y i := by
    refine (Finset.prod_le_prod (fun i _ => h0 i) fun i _ => h i).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have upper : ∃ A, 0 ≤ A ∧ ∀ (a : Fin m → ℂ) (z : ℂ),
      (Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖)) ^ 2 ≤ A := by
    obtain ⟨c, hc, hcκ⟩ : ∃ c : ℝ, 0 < c ∧ 4 * κ * c = 1 :=
      ⟨(4 * κ)⁻¹, by positivity, by field_simp⟩
    refine ⟨2 ^ (m + 1) * (2 / c + 2) ^ m, by positivity, fun a z => ?_⟩
    obtain ⟨hs, hΔ⟩ := laplacian_potential_add hκ hc a
    have hT : 0 < Real.log (2 ^ (m + 1)) := Real.log_pos (one_lt_pow₀ one_lt_two m.succ_ne_zero)
    have h1 := le_of_laplacian_pos hs (half_pos hT) (tendsto_potential_add hκ hc a)
      (fun w hw => ?_) z
    · have h2 : 2 * potential κ (∏ i, (X - C (a i))) z + ∑ i, Real.log (c + ‖z - a i‖ ^ 2) ≤
        Real.log (2 ^ (m + 1)) := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, hexp hc, Real.exp_log (by positivity)] at h3
      have h4 : ∏ i, (1 + ‖z - a i‖) ^ 2 ≤ (2 / c + 2) ^ m * ∏ i, (c + ‖z - a i‖ ^ 2) :=
        hprod (fun i => by positivity) fun i => by
          have h4 : (2 / c + 2) * (c + ‖z - a i‖ ^ 2) =
            2 + 2 * c + 2 / c * ‖z - a i‖ ^ 2 + 2 * ‖z - a i‖ ^ 2 := by field_simp; ring
          have h5 : 0 ≤ 2 / c * ‖z - a i‖ ^ 2 := by positivity
          rw [h4]
          linarith [sq_nonneg (1 - ‖z - a i‖)]
      rw [hsq]
      refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, mul_comm]
      gcongr
    · have h2 : Real.log (2 ^ (m + 1)) ≤
          2 * potential κ (∏ i, (X - C (a i))) w + ∑ i, Real.log (c + ‖w - a i‖ ^ 2) := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, hexp hc, Real.exp_log (by positivity)] at h3
      rw [hΔ]
      have h4 (i : Fin m) : 0 ≤ 2 * c / (c + ‖w - a i‖ ^ 2) ^ 2 := by positivity
      by_cases h5 : ∃ i, ‖w - a i‖ ^ 2 ≤ c
      · obtain ⟨i, hi⟩ := h5
        have h6 : 2 * κ ≤ 2 * c / (c + ‖w - a i‖ ^ 2) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          calc _ ≤ 2 * κ * (2 * c) ^ 2 := by gcongr; linarith
            _ = 2 * c * (4 * κ * c) := by ring
            _ = _ := by rw [hcκ, mul_one]
        have h7 := h6.trans (Finset.single_le_sum (fun i _ => h4 i) (Finset.mem_univ i))
        have h8 : 0 ≤ κ * ((∏ i, ‖w - a i‖ ^ 2) *
          Real.exp (2 * potential κ (∏ i, (X - C (a i))) w)) := by positivity
        linarith
      · push Not at h5
        have h6 : ∏ i, (c + ‖w - a i‖ ^ 2) ≤ 2 ^ m * ∏ i, ‖w - a i‖ ^ 2 :=
          hprod (fun i => by positivity) fun i => by linarith [h5 i]
        have h7 := h3.trans (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le)
        rw [pow_succ, mul_left_comm] at h7
        have h8 := le_of_mul_le_mul_left h7 (by positivity)
        rw [mul_comm] at h8
        have h9 := mul_le_mul_of_nonneg_left h8 hκ.le
        have h10 : 0 ≤ ∑ i, 2 * c / (c + ‖w - a i‖ ^ 2) ^ 2 := Finset.sum_nonneg fun i _ => h4 i
        linarith
  have lower : ∃ B, 0 ≤ B ∧ ∀ (a : Fin m → ℂ) (z : ℂ),
      1 ≤ B * (Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖)) ^ 2 := by
    obtain ⟨c, hc, hcκ⟩ : ∃ c : ℝ, 0 < c ∧ κ * c = 4 * m + 1 :=
      ⟨(4 * m + 1) / κ, by positivity, by field_simp⟩
    refine ⟨2 * (c + 1) ^ m, by positivity, fun a z => ?_⟩
    obtain ⟨hs, hΔ⟩ := laplacian_potential_add hκ hc a
    have hT : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 := le_of_laplacian_pos hs.neg (half_pos hT)
      ((neg_zero (G := ℝ)) ▸ (tendsto_potential_add hκ hc a).neg) (fun w hw => ?_) z
    · have h2 : -Real.log 2 ≤
        2 * potential κ (∏ i, (X - C (a i))) z + ∑ i, Real.log (c + ‖z - a i‖ ^ 2) := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, hexp hc, Real.exp_neg, Real.exp_log two_pos] at h3
      have h4 : ∏ i, (c + ‖z - a i‖ ^ 2) ≤ (c + 1) ^ m * ∏ i, (1 + ‖z - a i‖) ^ 2 :=
        hprod (fun i => by positivity) fun i => by
          nlinarith [norm_nonneg (z - a i), mul_nonneg hc.le (norm_nonneg (z - a i)),
            mul_nonneg hc.le (sq_nonneg ‖z - a i‖)]
      rw [hsq]
      have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
      linarith
    · have h2 : 2 * potential κ (∏ i, (X - C (a i))) w + ∑ i, Real.log (c + ‖w - a i‖ ^ 2) ≤
        -Real.log 2 := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, hexp hc, Real.exp_neg, Real.exp_log two_pos] at h3
      refine lt_of_lt_of_eq (neg_pos.2 ?_) (congrFun laplacian_neg w).symm
      rw [hΔ]
      have h4 : ∏ i, ‖w - a i‖ ^ 2 ≤ ∏ i, (c + ‖w - a i‖ ^ 2) :=
        Finset.prod_le_prod (fun i _ => by positivity) fun i _ => le_add_of_nonneg_left hc.le
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos
        (2 * potential κ (∏ i, (X - C (a i))) w)).le
      have h6 : ∑ i, 2 * c / (c + ‖w - a i‖ ^ 2) ^ 2 ≤ m * (2 / c) := by
        refine (Finset.sum_le_card_nsmul _ _ (2 / c) fun i _ => ?_).trans_eq (by simp)
        rw [div_le_div_iff₀ (by positivity) hc]
        nlinarith [mul_nonneg hc.le (sq_nonneg ‖w - a i‖), sq_nonneg (‖w - a i‖ ^ 2)]
      have h7 : m * (2 / c) < κ / 2 := by
        rw [← mul_div_assoc, div_lt_div_iff₀ hc two_pos, hcκ]
        linarith
      have h8 := mul_le_mul_of_nonneg_left (h5.trans h3) hκ.le
      linarith
  obtain ⟨A, hA, hA'⟩ := upper
  obtain ⟨B, hB, hB'⟩ := lower
  refine ⟨(1 + A) * (1 + B), fun a z => ?_⟩
  have h1 := hA' a z
  have h2 := hB' a z
  have h3 : 0 ≤ Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖) := by
    positivity
  generalize Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖) = x at *
  have h4 : x ≤ 1 + A := by nlinarith [sq_nonneg (x - 1)]
  refine ⟨h2.trans ?_, h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))⟩
  nlinarith [mul_nonneg hB h3, mul_le_mul_of_nonneg_left h4 (mul_nonneg hB h3), mul_nonneg hA h3]

end SeibergWitten.PlaneVortex
